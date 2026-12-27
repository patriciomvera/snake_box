import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s37257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 891795196839772182) (lf 57349)) (node (lf 97318121808009) (lf 5829873768000938803216) (lf 97318121808009) (lf 97318121808009)) (node (lf 114362968260748) (lf 9371864818334892130348) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144046262788374734) (lf 1157559258209747018) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 24740957921293) (lf 95668451541008) (lf 891802890870865956) (lf 24740957921293)) (node (lf 11363716799950966136868) (lf 1116988375301029912) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970819895490) (lf 9372026953419035902006) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 13872528070710125068344) (lf 7453223270889304653832) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1812127763) (lf 954852741804097566) (lf 1108000964973576242) (lf 1812127763)) (node (lf 16778772667) (lf 9297933718055750565916) (lf 16778772667) (lf 16778772667)) (node (lf 16711885013) (lf 141296639623180) (lf 16711885013) (lf 16711885013)) (node (lf 140204310257855) (lf 9002749775282748817420) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 33537051025421) (lf 963877534855512118) (lf 1126015363751706706) (lf 33537051025421)) (node (lf 1663171) (lf 7896044219945569435678) (lf 1663171) (lf 1663171)) (node (lf 1056861) (lf 130852689133594) (lf 1056861) (lf 1056861)) (node (lf 3440927) (lf 1107963581577969678) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9592613182895642705925) (lf 3539297) (lf 9224480004834669281302) (lf 9592613182895642705925)) (node (lf 7315234853) (lf 9371864802941729341456) (lf 7315234853) (lf 7315234853)) (node (lf 114912858267791) (lf 981886985025830970) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 141304022384748) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552966797) (lf 756694357796782104) (lf 7453376408669798318116) (lf 112711552966797)) (node (lf 4228309015) (lf 9371765728147973521432) (lf 4228309015) (lf 4228309015)) (node (lf 48934106488855) (lf 9298140900131284402234) (lf 48934106488855) (lf 48934106488855)) (node (lf 1702428837122097210) (lf 909801896486141960) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 17044108140563) (lf 963862690173468712) (lf 1126008766681628740) (lf 17044108140563)) (node (lf 12685058221) (lf 9371783744745506291740) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 725162012908371982) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 7453376395475658784780) (lf 3219847) (lf 3219847))) (node (node (lf 34636696838159) (lf 1135009371618508858) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468220762757849094) (lf 9298086841542593069086) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925315) (lf 90170758889508) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 945833994321805326) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666164741) (lf 3342711) (lf 135247849472026) (lf 22541666164741)) (node (lf 1071961176731410574) (lf 7822131139562495524888) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125265038) (lf 1135026964542750810) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 8781280757807751200776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113810124955787) (lf 1134996726496591896) (lf 1071946878650515492) (lf 113810124955787)) (node (lf 8120639543) (lf 9371873814539030609944) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 9298276018015710412876) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 8781596009781667708936) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100066162573463) (lf 98967724777524) (lf 1108016358136594500) (lf 100066162573463)) (node (lf 17114325179) (lf 6346436652957855711262) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 88520752775190) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 7305586271203111387150) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 1135019267223158860) (lf 270361) (lf 270361)) (node (lf 13490512009) (lf 7896017203845363302440) (lf 13490512009) (lf 13490512009)) (node (lf 16644964552) (lf 141303216980018) (lf 16644964552) (lf 16644964552)) (node (lf 3350935) (lf 82470620053526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3441021) (lf 111057922768922) (lf 1006739467)) (node (lf 11879653521) (lf 8043537104443686584344) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 8855274924974350483510) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 675614714251886600) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072136) (lf 981891931620196380) (lf 137447141310514) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 7526983236581629083676) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 17247862817) (lf 1777753) (lf 1777753)) (node (lf 140754468896956) (lf 675616914483101708) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 119309428007063) (lf 900818892459933748) (lf 9076870049835984470086) (lf 119309428007063)) (node (lf 1564857) (lf 819750800296689694) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1157560354231730198) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 738668407570071566) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 1135024764781297750) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634058124478226456770) (lf 8043744278822639026216) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315497005) (lf 141303216980036) (lf 7315497005) (lf 7315497005)) (node (lf 3244363) (lf 909809593067388950) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3490135) (lf 9002920917566147346454) (lf 155655)) (node (lf 11879653513) (lf 6346391609265000529936) (lf 11879653513) (lf 11879653513)) (node (lf 61028331806735) (lf 9372026947921477763116) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696787118) (lf 141301337915474) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 42333143932933) (lf 900809545336029200) (lf 1071946878650040356) (lf 42333143932933)) (node (lf 16443220149) (lf 7379508360984463310872) (lf 16443220149) (lf 16443220149)) (node (lf 12544200349672429731908) (lf 7896107285733515526202) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130745) (lf 9002749773083725561864) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570256915) (lf 1080953531370700830) (lf 135247849947186) (lf 5570256915)) (node (lf 4094124061) (lf 6863008536317934354460) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 76974471397388) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099197104318) (lf 891789696731332620) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164998020239958042) (lf 1135007172595253302) (lf 9224480037820018114642) (lf 10478164998020239958042)) (node (lf 42336097181701) (lf 9297996769550045495326) (lf 42336097181701) (lf 42336097181701)) (node (lf 106390194915959185433296928) (lf 141303753916442) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 945833992576860174) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 909817289648668698) (lf 4764803079)) (node (lf 103915460010125) (lf 6862891440528599253016) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 918844286823923784) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 1157562559160598638) (lf 2007157) (lf 2007157))) (node (node (lf 918828892453707914) (lf 107214061895704) (lf 9002902910864219226148) (lf 918828892453707914)) (node (lf 135802102669463) (lf 8043618169236979400728) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 9371864833728054919240) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140411) (lf 1098953083654275080) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 30238650327059) (lf 95669055676460) (lf 1098989367538040900) (lf 30238650327059)) (node (lf 16980091053) (lf 9298077833243826683932) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 141296773840910) (lf 138003676356811) (lf 138003676356811)) (node (lf 3285391) (lf 9076689873965052117004) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550765582) (lf 963880282359513160) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263121064130) (lf 9150566932148176764958) (lf 113263121064130) (lf 113263121064130)) (node (lf 1597603) (lf 1125990077601628196) (lf 1597603) (lf 1597603)) (node (lf 3195187) (lf 1071934784022609934) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 115454224400410) (lf 40134926016521)) (node (lf 3288702993) (lf 9150296712871999160344) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 1144052855495180412) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863572) (lf 5534662808028219293704) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 927828394321764490) (lf 756694358065217564) (lf 9076870031144286797860) (lf 927828394321764490)) (node (lf 3825541145) (lf 9371909843336049639448) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 9298140914424935563348) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 9003083039456151584776) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 117659959279767) (lf 109964250431560) (lf 7748542346939895201862) (lf 117659959279767)) (node (lf 12819226783) (lf 6862945487022662680606) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 141297311055894) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 8781325797102559870990) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 1080977171206242382) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 8043600163634562908200) (lf 1663051) (lf 1663051)) (node (lf 136355549610152) (lf 135247849472033) (lf 136355549610152) (lf 136355549610152)) (node (lf 3473729) (lf 738672805616582678) (lf 3473729) (lf 3473729)))) (node (node (node (lf 122891) (lf 3359103) (lf 115455969345562) (lf 122891)) (node (lf 32439284441139) (lf 9371702677753190219800) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 7822320307239519846454) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 8781325793804024987656) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697059469) (lf 1144003926019784732) (lf 1071965570347876402) (lf 114908697059469)) (node (lf 4228341811) (lf 8043492070646436053020) (lf 4228341811) (lf 4228341811)) (node (lf 5973401625) (lf 725162012505718792) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634747966) (lf 76970377560076) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 50029859676187) (lf 963869287243235380) (lf 8781596046065551425610) (lf 50029859676187)) (node (lf 1548473) (lf 981880386882322462) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 10805084186) (lf 14967038159) (lf 14967038159)) (node (lf 3195163) (lf 7748371179367729233934) (lf 3195163) (lf 3195163))) (node (node (lf 98967322140834) (lf 1135026963804553306) (lf 98967322140834) (lf 98967322140834)) (node (lf 8634058124478159274122) (lf 1080959579624177708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 201219084517487) (lf 135247849619489) (lf 201219084517487) (lf 201219084517487)) (node (lf 3490125) (lf 1098960780235522070) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597579) (lf 3539291) (lf 9224317875248083648534) (lf 1597579)) (node (lf 19998916652) (lf 6715371526736136437776) (lf 19998916652) (lf 19998916652)) (node (lf 61028197523471) (lf 837769597926457398) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 1157560358258262098) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 86321394720907) (lf 963859940119330832) (lf 891802890871013412) (lf 86321394720907)) (node (lf 3825655859) (lf 7379517368183718068248) (lf 3825655859) (lf 3825655859)) (node (lf 134704738771155) (lf 8855355991966666555450) (lf 134704738771155) (lf 134704738771155)) (node (lf 16711884985) (lf 909801896485994504) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295670937) (lf 774711505823563816) (lf 1126034055449444402) (lf 14295670937)) (node (lf 8389107765) (lf 7527109337371195686940) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 891801246301208588) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 1125976880844259340) (lf 1056893) (lf 1056893))) (node (node (lf 103364831715468) (lf 918836589504331834) (lf 1126034055449444460) (lf 103364831715468)) (node (lf 5704884293) (lf 7896107270340352737310) (lf 5704884293) (lf 5704884293)) (node (lf 1826977) (lf 90168610930724) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 1107963581578117134) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3441009) (lf 1125990074983677978) (lf 188423)) (node (lf 103365905588364) (lf 6346391613663047041048) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491847) (lf 981894681607225416) (lf 131406606491847) (lf 131406606491847)) (node (lf 8121131093) (lf 5534653800828964536328) (lf 8121131093) (lf 8121131093))) (node (node (lf 9961376916589078724614) (lf 837759151089598488) (lf 909817291930681380) (lf 9961376916589078724614)) (node (lf 1107989974287310998) (lf 9371846792941266337816) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151126) (lf 8855365009061525962828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578791643) (lf 7748524298456525225992) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 1098993765584617540) (lf 47832447049751)) (node (lf 4228341791) (lf 9298113862040845713436) (lf 4228341791) (lf 4228341791)) (node (lf 137453853434066) (lf 891801246435426318) (lf 137453853434066) (lf 137453853434066)) (node (lf 3350935) (lf 1071933684510982156) (lf 3350935) (lf 3350935))) (node (node (lf 855771900802154638) (lf 1135017068199903304) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 44535120453701) (lf 9298239963929923944478) (lf 44535120453701) (lf 44535120453701)) (node (lf 892965) (lf 108862456250418) (lf 892965) (lf 892965)) (node (lf 3326259) (lf 9076870019049658892302) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 135247849619482) (lf 110512261177481)) (node (lf 7583703057) (lf 6641584554839210524696) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 7822320306140008218676) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 639585918440816648) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1187857) (lf 819744752848519196) (lf 9224480012531250675748) (lf 1187857)) (node (lf 12416639145) (lf 9372062965723380514840) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068439) (lf 9372081014206750490710) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792889672658419772) (lf 639588116256112652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330573028833030774806) (lf 117659422449750) (lf 9224281872839343685702) (lf 10330573028833030774806)) (node (lf 516153) (lf 8043537107742221467678) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 141297311383574) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 738668406630465550) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 963886879429279828) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486237360290619402) (lf 7600896320263237877800) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8389533805) (lf 108862456250436) (lf 8389533805) (lf 8389533805)) (node (lf 3211591) (lf 7748371183765775745046) (lf 3211591) (lf 3211591)))) (node (node (node (lf 614411) (lf 3473791) (lf 134148204101658) (lf 614411)) (node (lf 1378133375436873746) (lf 819750799894036504) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1728595) (lf 9298077847537477845046) (lf 1728595) (lf 1728595)) (node (lf 1144050661371822294) (lf 738665108095582216) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 97316510998665) (lf 810737553727979550) (lf 111057922768946) (lf 97316510998665)) (node (lf 67623924949019) (lf 9371657643955939688476) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 141296371531784) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889967) (lf 1107962482066145292) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50029859659787) (lf 1144013272338382900) (lf 1098989367538319434) (lf 50029859659787)) (node (lf 1515697) (lf 8043591150937750011934) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 108860308766746) (lf 14966972575) (lf 14966972575)) (node (lf 3375389) (lf 9076536752677232869390) (lf 3375389) (lf 3375389))) (node (node (lf 19730448424) (lf 1135039058432458864) (lf 19730448424) (lf 19730448424)) (node (lf 42336231399437) (lf 9371765739143089799212) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 1157536168196784198) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195219) (lf 909809593067536406) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 1125982378402873366) (lf 4630585349)) (node (lf 1417261) (lf 1080959577745129488) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 1144014372588208182) (lf 114912858300615) (lf 114912858300615)) (node (lf 16174948529) (lf 134151224066156) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552835723) (lf 1134996725959720976) (lf 1071946878650187812) (lf 112711552835723)) (node (lf 4228309043) (lf 7896026202248525037592) (lf 4228309043) (lf 4228309043)) (node (lf 134154915848402) (lf 8043735281518988918842) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827377979451) (lf 1098953083654127624) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14228553880) (lf 837761900606865448) (lf 108858899480644) (lf 14228553880)) (node (lf 12685107381) (lf 8043618171436002656284) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 1157559254048997388) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 76973062258700) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915351) (lf 981886984287633466) (lf 52228882915351) (lf 52228882915351)) (node (lf 47834058006599) (lf 8855355976573503766558) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 1157533966891794468) (lf 2105553) (lf 2105553)) (node (lf 3244331) (lf 9076689875064563744782) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 115454224252954) (lf 13745036271623)) (node (lf 131404458745999) (lf 6862900447727854010392) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 981897980142108750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 630578719186059272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113809185431691) (lf 954852741401444376) (lf 945846088949710884) (lf 113809185431691)) (node (lf 1515577) (lf 7896134288639582126104) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 8855419052257054507084) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372081034555501134042) (lf 9002920909869565952008) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 100615985504407) (lf 1080958479508570156) (lf 134148204101700) (lf 100615985504407)) (node (lf 8523341855) (lf 9298140883638609985564) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 141296774512654) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 675618011176157198) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843072142) (lf 963882481382768716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101460473106039095304) (lf 1116988376374771752) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081609) (lf 115459526115378) (lf 16712081609) (lf 16712081609)) (node (lf 3424567) (lf 82467935698966) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109962438246537) (lf 3342715) (lf 108858899480602) (lf 109962438246537)) (node (lf 16174686383) (lf 7527028270378879615000) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 9372026952319524274228) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 9076437670186895654920) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26939175854089) (lf 918823944650850332) (lf 7248314418) (lf 26939175854089)) (node (lf 12416622745) (lf 6641539521041959993372) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 9298276037806919712880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245757) (lf 8781289767206029213708) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416393367) (lf 138550143377532) (lf 9224317901636362715206) (lf 12416393367)) (node (lf 466993) (lf 7527046288075924013086) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 1157559254720086038) (lf 6376054815) (lf 6376054815)) (node (lf 3293463) (lf 78072573542414) (lf 3293463) (lf 3293463))) (node (node (lf 2751766533) (lf 1144030864524427348) (lf 2751766533) (lf 2751766533)) (node (lf 129207314784459) (lf 9150485872852442087464) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 115459526115396) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 9076536757075279380502) (lf 3424585) (lf 3424585)))) (node (node (node (lf 111060205011083) (lf 734172510832263184) (lf 1126030756914511898) (lf 111060205011083)) (node (lf 64324987412517) (lf 927837190951125016) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846519826) (lf 9371909859828724056118) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1144050111280234678) (lf 1107960283042889736) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7674566190327676371080) (lf 900809546275553310) (lf 1126010965704917042) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 8043537106642709839900) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 725157614727577612) (lf 14564384969) (lf 14564384969)) (node (lf 140204578824383) (lf 7305649320498383061004) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85232590831888008332066826) (lf 927841589735833654) (lf 9224471026222716846154) (lf 85232590831888008332066826)) (node (lf 2105521) (lf 9371765731446508404766) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 115459526115354) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 909805195020877838) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 1144050655733727352) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 8043699245025388494892) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507191861423) (lf 945866983227408458) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342675) (lf 1098960780235669526) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 9076689879462610255894) (lf 90117)) (node (lf 11879653541) (lf 6715317483540607893520) (lf 11879653541) (lf 11879653541)) (node (lf 114362968260748) (lf 8855419034664868462636) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144046262788374702) (lf 1107996569813041226) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 42333143965709) (lf 810737552788455440) (lf 909817289648783396) (lf 42333143965709)) (node (lf 12416622757) (lf 1135002773810544664) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970954113218) (lf 9372062982216054931510) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130805) (lf 7748371176069194350600) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422740499) (lf 963859941058854942) (lf 1126015363751493682) (lf 3422740499)) (node (lf 1548349) (lf 837765198671986716) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 738678858970333196) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 9076536751577721241612) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069837) (lf 981884785264377910) (lf 9003083080138081812562) (lf 51129237069837)) (node (lf 1728707) (lf 8043618172535514284062) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 141303216979994) (lf 1056857) (lf 1056857)) (node (lf 3473695) (lf 1125977980355887118) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 90163309215770) (lf 1006706695)) (node (lf 7315234829) (lf 9372026932528314974224) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967695) (lf 1080966176828162106) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846348531) (lf 1157559260625666158) (lf 16846348531) (lf 16846348531))) (node (node (lf 774704907479523466) (lf 878294296514854936) (lf 7748524313849688014884) (lf 774704907479523466)) (node (lf 65425170161687) (lf 7379535382582227583000) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426915254295) (lf 9371927876426256826426) (lf 65426915254295) (lf 65426915254295)) (node (lf 1702429936633724986) (lf 945830694041976840) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 30238650343447) (lf 981877088682983464) (lf 945866977925742660) (lf 30238650343447)) (node (lf 12685058205) (lf 8043681221830785957916) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 1157507577135939598) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 891789699281633292) (lf 3227907) (lf 3227907))) (node (node (lf 52228882882575) (lf 1144016570873266234) (lf 52228882882575) (lf 52228882882575)) (node (lf 118211393167559) (lf 8043735266125826129950) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925283) (lf 141298250907684) (lf 1925283) (lf 1925283)) (node (lf 3440941) (lf 9002956941965119864846) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134925950981) (lf 3375481) (lf 137447141163034) (lf 40134925950981)) (node (lf 130854635823246) (lf 7895918115857467949080) (lf 130854635823246) (lf 130854635823246)) (node (lf 8781650092016033906830) (lf 1135039059170656368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 9002641686692668473352) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198697611) (lf 1144003925751349272) (lf 1098968476817391652) (lf 113811198697611)) (node (lf 3825639465) (lf 7896161310237346398232) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 9372062994310682837068) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372076526007534436538) (lf 1098953083654602760) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 117658348617879) (lf 100067236405302) (lf 1108019656671526980) (lf 117658348617879)) (node (lf 12819292335) (lf 783718704742727710) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 141297310908438) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 7453160223793056235534) (lf 3211535) (lf 3211535))) (node (node (lf 270353) (lf 1144026466477916236) (lf 270353) (lf 270353)) (node (lf 14027399305) (lf 7379517376979811090472) (lf 14027399305) (lf 14027399305)) (node (lf 16644964520) (lf 134151224066098) (lf 16644964520) (lf 16644964520)) (node (lf 3375425) (lf 1071939182068449302) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1812045835) (lf 3473789) (lf 1098989367538040858) (lf 1812045835)) (node (lf 16174686377) (lf 8855193843688383250456) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 9150422830154240180278) (lf 14027432137) (lf 14027432137)) (node (lf 136905775538391) (lf 675614715459846152) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907429036952849055752) (lf 1080953531236483100) (lf 909835981346619442) (lf 82209907429036952849055752)) (node (lf 9150418326558640242840) (lf 7600770212876601507868) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 137449759055994) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 9076473701182937939980) (lf 2089087) (lf 2089087))) (node (node (lf 14563877001) (lf 918833290969448500) (lf 9224471024023693590598) (lf 14563877001)) (node (lf 1564849) (lf 837765198806204446) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 1125988427595989014) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 738668408778031118) (lf 3473689) (lf 3473689))) (node (node (lf 810742502202319010) (lf 1144031964036055126) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8043708269824413548682) (lf 9150548923247225389096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792233005) (lf 134148203773985) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260747) (lf 945838390623223830) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3539287) (lf 9076707893861119770646) (lf 155659)) (node (lf 12416524425) (lf 6862900443329807499280) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556295) (lf 9298276000423524368428) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1157555960211685458) (lf 1974385) (lf 1974385))) (node (node (lf 42334217674757) (lf 918823943845543952) (lf 1098968476816916516) (lf 42334217674757)) (node (lf 16443154597) (lf 7600869289869380583448) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 8043681238323460374586) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712114393) (lf 9076536749378697986056) (lf 16712114393) (lf 16712114393))) (node (node (lf 5570453523) (lf 1116982328389730334) (lf 137447141638194) (lf 5570453523)) (node (lf 8389107771) (lf 8043600157037493141532) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 141296639819788) (lf 1794139) (lf 1794139)) (node (lf 9445881518900173848766) (lf 76973062111244) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85837127663781805736280076) (lf 1144014371850010678) (lf 1099009158747635820) (lf 85837127663781805736280076)) (node (lf 5704851525) (lf 9371783745845017919518) (lf 5704851525) (lf 5704851525)) (node (lf 1827033) (lf 137449758998554) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 78072573886478) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 945846087204503578) (lf 1543626759)) (node (lf 846773498580074636) (lf 7379400274593406222360) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131406606491851) (lf 927851486078681160) (lf 131406606491851) (lf 131406606491851)) (node (lf 8389599349) (lf 1157560360539963508) (lf 8389599349) (lf 8389599349))) (node (node (lf 918828892453732493) (lf 810737553325326360) (lf 9076689887159191650340) (lf 918828892453732493)) (node (lf 135802505322647) (lf 7822320290746845429784) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 9150539933640156676168) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067163867) (lf 1107960283043233800) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 47830836371475) (lf 819749701120606252) (lf 1107996566926999620) (lf 47830836371475)) (node (lf 16980091037) (lf 9371864809538799108124) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 88520215904270) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 909804097791148044) (lf 3293443) (lf 3293443))) (node (node (lf 105014031999119) (lf 981894680869027912) (lf 105014031999119) (lf 105014031999119)) (node (lf 117661167575234) (lf 9298140884738121613342) (lf 117661167575234) (lf 117661167575234)) (node (lf 133056612024482) (lf 1157562554194542628) (lf 133056612024482) (lf 133056612024482)) (node (lf 3227955) (lf 1098956382189486094) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 7248314394) (lf 40134926082057)) (node (lf 7583703085) (lf 9297870665461944008728) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 7379517383576880857140) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863540) (lf 639585915622244360) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 927837190414786698) (lf 774708756574732316) (lf 9224443983734231646244) (lf 927837190414786698)) (node (lf 8120639529) (lf 9150666008041444212760) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 9371927890719907987540) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 9076897037348888281096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253401) (lf 112161864310860) (lf 909835983628353606) (lf 1253401)) (node (lf 17114325167) (lf 7379454321087469649950) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 891801246972297238) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 9002686725987477143566) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 1117005968225271886) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9150404808059149271080) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846282987) (lf 135250735710258) (lf 16846282987) (lf 16846282987)) (node (lf 3506497) (lf 738672806824542230) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033287691) (lf 3383707) (lf 1098993765584617498) (lf 5033287691)) (node (lf 1378133375436881971) (lf 783720903363362840) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 7896107283534492270646) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421719) (lf 9002686722688942260232) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 97316511015049) (lf 756694358199435294) (lf 1107994367903711282) (lf 97316511015049)) (node (lf 4228341787) (lf 8855148809891132719132) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 1157507576733286408) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 891789696731136012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738724379) (lf 981883685752750132) (lf 9002956974950468698186) (lf 50031738724379)) (node (lf 1548465) (lf 1080959578684653598) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 8657600538) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 738668411462385678) (lf 3277083) (lf 3277083))) (node (node (lf 98967590576290) (lf 1135026965952036954) (lf 98967590576290) (lf 98967590576290)) (node (lf 1679437) (lf 1135002775152721964) (lf 1679437) (lf 1679437)) (node (lf 201218144985166) (lf 141303753916484) (lf 201218144985166) (lf 201218144985166)) (node (lf 3359055) (lf 1107967979624480790) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13020446858) (lf 3318163) (lf 1071939182069121046) (lf 13020446858)) (node (lf 19998801930) (lf 6862963493724590800912) (lf 19998801930) (lf 19998801930)) (node (lf 100948774286038799349235726) (lf 927841590474031158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132188794928) (lf 1157562557281550418) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 95117487743115) (lf 981874338628845584) (lf 909817289648930852) (lf 95117487743115)) (node (lf 31339772796951) (lf 7527091320773662916632) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368595) (lf 9298077849736501100602) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812229816) (lf 945830694041829384) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295670941) (lf 95668787241000) (lf 1126035154961088562) (lf 14295670941)) (node (lf 4094009373) (lf 7600896313666168111132) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 945844441829752844) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056889) (lf 891789696731480076) (lf 1056889) (lf 1056889))) (node (node (lf 1302559) (lf 927843788759089210) (lf 1126035154961088620) (lf 1302559)) (node (lf 5167947781) (lf 8043681222930297585694) (lf 5167947781) (lf 5167947781)) (node (lf 1777873) (lf 141298250432548) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 1125977980356034574) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4563812378) (lf 4764917767)) (node (lf 103365704188044) (lf 783713206781853720) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609439662223) (lf 1117002670428586056) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528305913909) (lf 630578716367486984) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593089371192508422) (lf 878304192119652376) (lf 9002920925262728740900) (lf 9961593089371192508422)) (node (lf 135252279746710) (lf 7600977376260437671960) (lf 135252279746710) (lf 135252279746710)) (node (lf 103367511432038939215052822) (lf 9298086866831360507980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578660539) (lf 891787500258377736) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84022336846697872777953286) (lf 927836092177694764) (lf 1108000964973576260) (lf 84022336846697872777953286)) (node (lf 8523341883) (lf 9298122869240100470812) (lf 8523341883) (lf 8523341883)) (node (lf 137453853434058) (lf 1157533965415399438) (lf 137453853434058) (lf 137453853434058)) (node (lf 3416479) (lf 1107962482066817036) (lf 3416479) (lf 3416479))) (node (node (lf 999887088878010510) (lf 1144024267454660680) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 48933166964805) (lf 9372026940224896368670) (lf 48933166964805) (lf 48933166964805)) (node (lf 958533) (lf 141300532297778) (lf 958533) (lf 958533)) (node (lf 3391797) (lf 9224480000436622770190) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 137447141310490) (lf 110512261243017)) (node (lf 11879702701) (lf 6715371531134182948888) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 7896107282434980642868) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 7453124191697502322696) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 837759151358033948) (lf 108856349327410) (lf 9346855575561)) (node (lf 12416639129) (lf 6198817663272125448220) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 9298239996915272777818) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 639588117464072204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 119858445705306) (lf 945864780647383110) (lf 84628054252200188107210760)) (node (lf 516145) (lf 9150341752166807830558) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1071945232067444758) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 78069889187854) (lf 3522833) (lf 3522833))) (node (node (lf 24741763391493) (lf 981901277938794580) (lf 24741763391493) (lf 24741763391493)) (node (lf 120410416455883) (lf 8043618178033072422952) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194637) (lf 141300532297796) (lf 7584194637) (lf 7584194637)) (node (lf 3227975) (lf 738672809508896790) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597722763) (lf 3506559) (lf 135247849947162) (lf 9597722763)) (node (lf 1482805) (lf 837765198403551256) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 9371864823832450269238) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371822262) (lf 74770146344968) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 114908697043081) (lf 819744752982736926) (lf 1071967769371164722) (lf 114908697043081)) (node (lf 8254873627) (lf 783718704608509980) (lf 8254873627) (lf 8254873627)) (node (lf 5973286937) (lf 909815644542287880) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 1125976880844062732) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 50031738740763) (lf 837769597188259894) (lf 1107996566927278154) (lf 50031738740763)) (node (lf 1515681) (lf 6863008537417445982238) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 141300532297754) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 9224110705267177717774) (lf 3391773) (lf 3391773))) (node (node (lf 19730333702) (lf 1144046257687216240) (lf 19730333702) (lf 19730333702)) (node (lf 59929625469003) (lf 7527109346167288709164) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507192090799) (lf 141300532609094) (lf 132507192090799) (lf 132507192090799)) (node (lf 3227987) (lf 945838390623371286) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 2483134469) (lf 3473761) (lf 9076870023447705403414) (lf 2483134469)) (node (lf 3288703013) (lf 6863008529720864587792) (lf 3288703013) (lf 3288703013)) (node (lf 131405666967755) (lf 918836590242529338) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731607728) (lf 141303619682412) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 95118293082253) (lf 1144003925214478352) (lf 1098968476817063972) (lf 95118293082253)) (node (lf 3691405335) (lf 8043600154838469885976) (lf 3691405335) (lf 3691405335)) (node (lf 1761367) (lf 8043744288718243676218) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 1107960283043086344) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14228553884) (lf 900812295390167080) (lf 1071965570347876420) (lf 14228553884)) (node (lf 12685107373) (lf 8855274910680699322396) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1157560353560641548) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 1098955282677530636) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 981891933633462330) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834057990151) (lf 9298077834343338311710) (lf 47834057990151) (lf 47834057990151)) (node (lf 1712289) (lf 909817289648668705) (lf 1712289) (lf 1712289)) (node (lf 3260715) (lf 7748542316153569624078) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13745036271621) (lf 3211639) (lf 7248166938) (lf 13745036271621)) (node (lf 104465417232526) (lf 7379409281792660979736) (lf 104465417232526) (lf 104465417232526)) (node (lf 8191291231262545068174) (lf 1080977171944439886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852433461) (lf 7305541231908302716936) (lf 7852433461) (lf 7852433461))) (node (node (lf 96217938927759) (lf 963859940656201752) (lf 9002956954059747770404) (lf 96217938927759)) (node (lf 3825655861) (lf 8043708241229526974488) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 9298140910026889052236) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372081034555501134010) (lf 9076707886164538376200) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 118208171548823) (lf 1116987276527599660) (lf 135247849947204) (lf 118208171548823)) (node (lf 12819325111) (lf 9371927859933582409756) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1157555955648282638) (lf 8389369947) (lf 8389369947)) (node (lf 3522821) (lf 6051207674188580175886) (lf 3522821) (lf 3522821))) (node (node (lf 1318945) (lf 981896879892283468) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 6715425583125804515368) (lf 14027399367) (lf 14027399367)) (node (lf 16712081577) (lf 141301337702450) (lf 16712081577) (lf 16712081577)) (node (lf 3522871) (lf 891795194289274902) (lf 3522871) (lf 3522871)))) (node (node (node (lf 109962438312073) (lf 3375485) (lf 1098987168514752538) (lf 109962438312073)) (node (lf 11879686313) (lf 7600815246673852039192) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 7379535399074901999670) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 9224011622776840503304) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44531361898505) (lf 927831143905607708) (lf 130849266237490) (lf 44531361898505)) (node (lf 16711622837) (lf 6715326497336932417564) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 9372063014101892137072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975676) (lf 9002650696090946486284) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14563877015) (lf 139649655005310) (lf 1071965570348187718) (lf 14563877015)) (node (lf 401441) (lf 8043555122140730982430) (lf 401441) (lf 401441)) (node (lf 8523604047) (lf 1107967979624341526) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 1098956382188814350) (lf 3326231) (lf 3326231))) (node (node (lf 3557138469) (lf 981902377450422358) (lf 3557138469) (lf 3557138469)) (node (lf 120410282221707) (lf 9298059825442386935848) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 141301337702468) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 9224110709665224228886) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1155085) (lf 734173610343907344) (lf 1126034055449444378) (lf 1155085)) (node (lf 11363464596172608782372) (lf 954858788715397144) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 120410953392339) (lf 9150566945342316298294) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 1125974681820807176) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850316) (lf 900827138461597726) (lf 115455969345586) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 6862963500321660567580) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 725162012774154252) (lf 16711885015) (lf 16711885015)) (node (lf 140204578693311) (lf 7453223273088327909388) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 85232590957988797898440714) (lf 927848737836482614) (lf 9224480033421971603530) (lf 85232590957988797898440714)) (node (lf 2105505) (lf 7379535385880762466334) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 141301337702426) (lf 778321) (lf 778321)) (node (lf 3522845) (lf 945833992576712718) (lf 3522845) (lf 3522845))) (node (node (lf 3288670245) (lf 1144052854756982908) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114897932) (lf 8855355984270085161004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485263) (lf 141300801044554) (lf 140203773485263) (lf 140203773485263)) (node (lf 3375445) (lf 1107967979624628246) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 7748542320551616135190) (lf 155653)) (node (lf 12416524453) (lf 6862891436130552741904) (lf 12416524453) (lf 12416524453)) (node (lf 13960323212) (lf 9298140892434703007788) (lf 13960323212) (lf 13960323212)) (node (lf 1080995317913600174) (lf 1157560357721391178) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 42334217707533) (lf 819744752043212816) (lf 945846087204618276) (lf 42334217707533)) (node (lf 16443187381) (lf 1144009973065302040) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 9372080996614564446262) (lf 1744981) (lf 1744981)) (node (lf 136905775554777) (lf 738665112927502344) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570224147) (lf 981874339568369694) (lf 130849266565170) (lf 5570224147)) (node (lf 4094124085) (lf 981880386748104732) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1157515273583230988) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099734106302) (lf 9224110704167666089996) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10478020867438799962124) (lf 1080963977066709046) (lf 9076870056433054236754) (lf 10478020867438799962124)) (node (lf 46734412161093) (lf 8855274911780210950174) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 134151224066074) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 891790796243107854) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3244399) (lf 90164517175322) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 9372080975723843518480) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439695047) (lf 1135009372356706362) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577880275) (lf 1157560360137310318) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095555379338) (lf 774708756306296856) (lf 891802893421166628) (lf 918820095555379338)) (node (lf 7986405399) (lf 7600896311467144855576) (lf 7986405399) (lf 7986405399)) (node (lf 65426781003847) (lf 9298239979323086733370) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140459) (lf 74774039003144) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 47830836387863) (lf 1080956280485314600) (lf 111057922768964) (lf 47830836387863)) (node (lf 16980091061) (lf 7822338307344378200092) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 88520215707662) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 8781541968785162420236) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798358) (lf 918844286085726280) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 963883583378350274) (lf 8043744273325080887326) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990851) (lf 1157555957124677668) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 9076743918260092289038) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 108856349327386) (lf 22541666230281)) (node (lf 1450033) (lf 8043492068447412797464) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1144046258425413744) (lf 1712209) (lf 1712209)) (node (lf 136905641074869) (lf 9076428662987640897544) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113811198828687) (lf 734173611149213724) (lf 1107975676206350372) (lf 113811198828687)) (node (lf 3825639449) (lf 8043744270026546003992) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 9372081008709192351820) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 1107960283043561480) (lf 2072701) (lf 2072701))) (node (node (lf 117659959230615) (lf 102266259660858) (lf 1126034055449444420) (lf 117659959230615)) (node (lf 12819292319) (lf 6641584558137745408030) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 88520752922646) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 7748308128972945932302) (lf 3244303) (lf 3244303))) (node (node (lf 1319071) (lf 963883580894396494) (lf 1319071) (lf 1319071)) (node (lf 14564270217) (lf 7600878305864728363048) (lf 14564270217) (lf 14564270217)) (node (lf 16107765928) (lf 134149076582450) (lf 16107765928) (lf 16107765928)) (node (lf 3408193) (lf 1107967979624284182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106507) (lf 3506557) (lf 1107996566926999578) (lf 106507)) (node (lf 16174686353) (lf 9150341748868272947224) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9297996782744185028662) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 7305586267904576503816) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 79724190736521) (lf 1116982328255512604) (lf 945864778902454322) (lf 79724190736521)) (node (lf 1531963) (lf 7822131141761518780444) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 725156514947497992) (lf 5973401673) (lf 5973401673)) (node (lf 69827243729007) (lf 738667307118837772) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7969822190145161576584) (lf 927840490224205876) (lf 9224480031222948347974) (lf 7969822190145161576584)) (node (lf 1564833) (lf 900815593589506078) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 10804936730) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 7305649321597894688782) (lf 3490073) (lf 3490073))) (node (node (lf 810742502202319010) (lf 1144031966183538774) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8634004080183119200394) (lf 9372026945722454507560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 134151224066116) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 82470620250134) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1161938600137375748) (lf 3359067) (lf 9224281846451064619030) (lf 1161938600137375748)) (node (lf 828759099802157192) (lf 7526983229984559317008) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 43435743043599) (lf 9372080991117006307372) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242032) (lf 1098993768604794962) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 42334217805837) (lf 927831143100301328) (lf 1107975676205875236) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 7896017195049270280216) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308436063486623812) (lf 9150485882748046737466) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712114361) (lf 9224110701968642834440) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147990681) (lf 1134996726899245086) (lf 1108016358136594482) (lf 12147990681)) (node (lf 4094074925) (lf 9371765730346996776988) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 88520081833996) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 1098955282677383180) (lf 2105473) (lf 2105473))) (node (node (lf 10478164998020239958028) (lf 1144021519950659638) (lf 1108016358136594540) (lf 10478164998020239958028)) (node (lf 46734143692805) (lf 7527172388865490616350) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827025) (lf 141304022384666) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 1071934784022282254) (lf 3260711) (lf 3260711)))) (node (node (node (lf 122887) (lf 3375473) (lf 90167201529882) (lf 122887)) (node (lf 103365905588388) (lf 8043483061248158040088) (lf 103365905588388) (lf 103365905588388)) (node (lf 122609439694991) (lf 954873083842953288) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867093) (lf 1126035157578367094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 878300893584719896) (lf 9224263839749136498724) (lf 1171471)) (node (lf 104465954168982) (lf 9150485864056349065240) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426780905495) (lf 9150548940839411433544) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067032763) (lf 1125974681821151240) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47832446984211) (lf 837764099630121004) (lf 1126010965704917060) (lf 47832446984211)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 88520216051726) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3318163) (lf 9002920912068589207564) (lf 3318163) (lf 3318163))) (node (node (lf 122606218043535) (lf 1080973872671359048) (lf 122606218043535) (lf 122606218043535)) (node (lf 117661570228418) (lf 9371927861033094037534) (lf 117661570228418) (lf 117661570228418)) (node (lf 958573) (lf 10805084210) (lf 958573) (lf 958573)) (node (lf 3277107) (lf 1107963581578444814) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 130849266237466) (lf 92919001391241)) (node (lf 3288670225) (lf 9371657641756916432920) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 9371765743541136310324) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 6051171642093026263048) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 927837191354318991) (lf 95668451639324) (lf 9076897052742051069988) (lf 927837191354318991)) (node (lf 8120639513) (lf 9372026936926361485336) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 9372026969911710318676) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329366077) (lf 9224470989938833129480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945346057) (lf 113261375938638) (lf 9002920943954426413126) (lf 48929945346057)) (node (lf 17114325151) (lf 7527028273677414498334) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 909815645481811990) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 9076473702282449567758) (lf 3440913) (lf 3440913))) (node (node (lf 1351843) (lf 1135020366734786638) (lf 1351843) (lf 1351843)) (node (lf 1486230763086635018) (lf 9371765736944066543656) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040943819) (lf 141303753916466) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 7305649325995941199894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 221195) (lf 3408255) (lf 1108000964973576218) (lf 221195)) (node (lf 1378131176279400466) (lf 7527046284777389129752) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16174948497) (lf 8043681236124437119030) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 9076473698983914684424) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 114908697059465) (lf 774708756708950046) (lf 1126008766681628722) (lf 114908697059465)) (node (lf 3959840795) (lf 9150296715071022415900) (lf 3959840795) (lf 3959840795)) (node (lf 8120901717) (lf 88519813054472) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186097745982) (lf 76973061914636) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 32437673615379) (lf 1080962877555081268) (lf 9076743951245441122378) (lf 32437673615379)) (node (lf 1548449) (lf 1135002774213197854) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 17247535130) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 8781388847497343172622) (lf 3293467) (lf 3293467))) (node (node (lf 3691323399) (lf 1144034163059310682) (lf 3691323399) (lf 3691323399)) (node (lf 59928820162635) (lf 1144009974407479340) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386740367253582) (lf 137449758998596) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3457359) (lf 1125982378402398230) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 872488965) (lf 3375457) (lf 1098960780235997206) (lf 872488965)) (node (lf 163831125213194) (lf 7527046280379342618640) (lf 163831125213194) (lf 163831125213194)) (node (lf 100949364644900102929465358) (lf 963870387493060662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194321) (lf 130852689133676) (lf 16175194321) (lf 16175194321))) (node (node (lf 95118293049483) (lf 1080953530431176720) (lf 945846087204765732) (lf 95118293049483)) (node (lf 3825655831) (lf 7600878297068635340824) (lf 3825655831) (lf 3825655831)) (node (lf 16443416787) (lf 8043708259921224646714) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 74774038855688) (lf 2056315) (lf 2056315))) (node (node (lf 12080873624) (lf 810740302842593320) (lf 909835981346619460) (lf 12080873624)) (node (lf 8389107757) (lf 7822257242551085383708) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 1157540562351046668) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056881) (lf 909804095509397516) (lf 1056881) (lf 1056881))) (node (node (lf 17044242358287) (lf 954865386523361338) (lf 17044242358287) (lf 17044242358287)) (node (lf 5704818693) (lf 9150485867354883948574) (lf 5704818693) (lf 5704818693)) (node (lf 2105561) (lf 90170758561828) (lf 2105561) (lf 2105561)) (node (lf 3457321) (lf 7453376396575170412558) (lf 3457321) (lf 3457321)))) (node (node (node (lf 581639) (lf 3482023) (lf 108856349179930) (lf 581639)) (node (lf 846773498580074636) (lf 6641539518842936737816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532684431) (lf 927853685101936716) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566549) (lf 6051162634893771505672) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593097067773902854) (lf 900809545872900120) (lf 9076707901557701165092) (lf 9961593097067773902854)) (node (lf 1107989974287310998) (lf 9371864807339775852568) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038389123694614) (lf 9298113888429124780108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 138005018534075) (lf 8781541966586139164680) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84023517438318590189256710) (lf 963864889196724268) (lf 1126015363751493700) (lf 84023517438318590189256710)) (node (lf 4228309023) (lf 8855419025868775440412) (lf 4228309023) (lf 4228309023)) (node (lf 137453652033738) (lf 1157536164438687758) (lf 137453652033738) (lf 137453652033738)) (node (lf 3449251) (lf 9076870017950147264524) (lf 3449251) (lf 3449251))) (node (node (lf 999903581619609750) (lf 927853684363739212) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 40136939708425) (lf 810743601713020968) (lf 40136939708425) (lf 40136939708425)) (node (lf 958501) (lf 111061479538738) (lf 958501) (lf 958501)) (node (lf 3424565) (lf 738672804676976662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92369178460297) (lf 3277179) (lf 909835981346619418) (lf 92369178460297)) (node (lf 11879702697) (lf 6862945483724127797272) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 8043681235024925491252) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 639585921125171208) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175854093) (lf 878304192388087836) (lf 111055641018418) (lf 26939175854093)) (node (lf 16711622839) (lf 6346391615862070296604) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 9372026973210245202010) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 7305550241306580729868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330573028833030774792) (lf 131953073610864) (lf 9002956972751445442630) (lf 10330573028833030774792)) (node (lf 516129) (lf 6862963501421172195358) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 1157555956185153558) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 909805195020681230) (lf 3211543) (lf 3211543))) (node (node (lf 3020234789) (lf 1117009266760155220) (lf 3020234789) (lf 3020234789)) (node (lf 129206509478091) (lf 7822320299542938452008) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194605) (lf 111061479538756) (lf 7584194605) (lf 7584194605)) (node (lf 3293511) (lf 8781388851895389683734) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 3539327) (lf 137447141638170) (lf 13624254603)) (node (lf 33538661834789) (lf 900815593186852888) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522263958689046546) (lf 9371873831031705026614) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1117028513516011702) (lf 74771354304520) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 114910844559497) (lf 837759151492251678) (lf 1098989367538040882) (lf 114910844559497)) (node (lf 94905178124558541550665754) (lf 6862945485923151052828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 141296371859464) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 738667308058443788) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50031738707987) (lf 900819991971561526) (lf 1126010965705195594) (lf 50031738707987)) (node (lf 2105529) (lf 7527091324072197799966) (lf 2105529) (lf 2105529)) (node (lf 9371950412022486253726) (lf 111061479538714) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440925) (lf 78069889384462) (lf 3440925) (lf 3440925))) (node (node (lf 161631833489414) (lf 1144046259834699888) (lf 161631833489414) (lf 161631833489414)) (node (lf 59928551710733) (lf 8043618180232095678508) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735759) (lf 1157555959406379078) (lf 140203907735759) (lf 140203907735759)) (node (lf 3277139) (lf 82470620397590) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 4630618117) (lf 3490145) (lf 9224443976037650251798) (lf 4630618117)) (node (lf 4094009381) (lf 9371765723749927010320) (lf 4094009381) (lf 4094009381)) (node (lf 114912858300559) (lf 927843789497286714) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 141303753916524) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479126669) (lf 734173610880778264) (lf 1107975676206022692) (lf 112710479126669)) (node (lf 7986405427) (lf 9150404799263056248856) (lf 7986405427) (lf 7986405427)) (node (lf 48934106587207) (lf 8855419042361449857082) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243499579) (lf 1125974681821003784) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 116560313417880) (lf 918826693899681832) (lf 1098987168514752580) (lf 116560313417880)) (node (lf 12685107357) (lf 9150422815860589019164) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 1125988426924900364) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 1107962482066489356) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915343) (lf 1080966176089964602) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468216364308684806) (lf 9371864810638310735902) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1153043564894748832) (lf 909817293339967524) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3309867) (lf 909805197302775822) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 130849266090010) (lf 22541129293829)) (node (lf 130854635831471) (lf 7526983234382605828120) (lf 130854635831471) (lf 130854635831471)) (node (lf 8781587041621250719886) (lf 1135020367472984142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104664576213) (lf 7453115184498247565320) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113810124972175) (lf 981874339165716504) (lf 9076743930354720194596) (lf 113810124972175)) (node (lf 3825655849) (lf 9150512885654113337368) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 9150666036628746534988) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034555501002938) (lf 9224281838754483224584) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 118209782161559) (lf 1135001675037114412) (lf 137447141638212) (lf 118209782161559)) (node (lf 12819325103) (lf 9372026939125384740892) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 1157559254183215118) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 675618012786769934) (lf 3547567) (lf 3547567))) (node (node (lf 270367) (lf 1080976071694614604) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 7379508369780556333096) (lf 114912455614601) (lf 114912455614601)) (node (lf 16174882985) (lf 17247862834) (lf 16174882985) (lf 16174882985)) (node (lf 3359035) (lf 909809593067192342) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652559497) (lf 3391869) (lf 1107994367903711258) (lf 900812294652559497)) (node (lf 11879686289) (lf 7822176175558769311768) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 7896044233139708969014) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923154006) (lf 675614712641273864) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 44533509398537) (lf 963859940924637212) (lf 134148203774002) (lf 44533509398537)) (node (lf 12416524441) (lf 6862900449926877265948) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 9372081028500401651824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975676) (lf 9076437672385918910476) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101715094462601) (lf 819754099167117364) (lf 1098987168515063878) (lf 101715094462601)) (node (lf 96718788214909369626001440) (lf 8855211861385427648542) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 1107974029086474262) (lf 6375989279) (lf 6375989279)) (node (lf 3375385) (lf 1107963581577773070) (lf 3375385) (lf 3375385))) (node (node (lf 3020201989) (lf 1080981569252753494) (lf 3020201989) (lf 3020201989)) (node (lf 129207314800843) (lf 9150512894450206359592) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501005) (lf 10805411908) (lf 8389501005) (lf 8389501005)) (node (lf 3539273) (lf 82467935895574) (lf 3539273) (lf 3539273)))) (node (node (node (lf 24740152582155) (lf 756694357259911184) (lf 1126035154961088538) (lf 24740152582155)) (node (lf 93091568025198314593337380) (lf 963865987970154520) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380739748034) (lf 9298140897932261146678) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 113643749955258445950812216) (lf 738665109035188232) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252850312) (lf 918823944785068062) (lf 1071972167417741362) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 7527046286976412385308) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 1157507577001721868) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388959) (lf 738667311950757900) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 954863187500105782) (lf 1098993765584830546) (lf 85232590957989897410068490)) (node (lf 9445588753034933305504) (lf 7527109338470707314718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778273) (lf 10805411866) (lf 778273) (lf 778273)) (node (lf 3359007) (lf 78072573739022) (lf 3359007) (lf 3359007))) (node (node (lf 2751766537) (lf 1144052856904466556) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082829) (lf 9150503889449974857772) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411798191) (lf 1071967772794011722) (lf 131407411798191) (lf 131407411798191)) (node (lf 3391829) (lf 1125982378402545686) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 909809595349286934) (lf 90119)) (node (lf 11342749833) (lf 8043483056850111528976) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 9150666019036560490540) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 1157562556744679498) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 24740957888517) (lf 837759150552727568) (lf 90167201644580) (lf 24740957888517)) (node (lf 12685058213) (lf 6715425574329711493144) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158341) (lf 7822320309438543102010) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130777) (lf 8781388844198808289288) (lf 16712130777) (lf 16712130777))) (node (node (lf 3422773267) (lf 981891931754414110) (lf 134148204101682) (lf 3422773267)) (node (lf 4094124077) (lf 8043591149838238384156) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 88520081686540) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 76970377756684) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164982626875817996) (lf 1116992774085738550) (lf 9224471030620763357266) (lf 10478164982626875817996)) (node (lf 5167980613) (lf 9150422816960100646942) (lf 5167980613) (lf 5167980613)) (node (lf 663585) (lf 141303619682330) (lf 663585) (lf 663585)) (node (lf 3522847) (lf 909805195021025294) (lf 3522847) (lf 3522847)))) (node (node (node (lf 73735) (lf 3285391) (lf 891802890870751258) (lf 73735)) (node (lf 97318390243469) (lf 5829873772398985314328) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717255) (lf 1144016571611463738) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 1126030759531855982) (lf 16846315731) (lf 16846315731))) (node (node (lf 918828891648401546) (lf 95668451606552) (lf 8781541981979301953572) (lf 918828891648401546)) (node (lf 93696104730989123407855638) (lf 7896044216647034552344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 9372026955618059157562) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140443) (lf 1071931485487398920) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 47832447000599) (lf 1144006675268616232) (lf 1071967769371164740) (lf 47832447000599)) (node (lf 12684992669) (lf 8855355975473992138780) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 78073982828558) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 9002902897670079692812) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798350) (lf 918844288233209928) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350274) (lf 8855419026968287068190) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990819) (lf 1125990074983677985) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 9224317870850037137422) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 111055641018394) (lf 40133852274697)) (node (lf 3288703017) (lf 8855148807692109463576) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1135043457217167480) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 9224002615577585745928) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206245908618) (lf 878288799225069596) (lf 1125990074984267812) (lf 783713206245908618)) (node (lf 8120639541) (lf 9150548914451132366872) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 9372026966613175435342) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 1125974681821478920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 963870386419859607) (lf 109962841055304) (lf 1126035154961088580) (lf 963870386419859607)) (node (lf 17114325175) (lf 6715371534432717832222) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 82472029683734) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 675618016679084046) (lf 3293455) (lf 3293455))) (node (node (lf 1319069) (lf 981897979403911246) (lf 1319069) (lf 1319069)) (node (lf 972891882211819656) (lf 7822239234749645635624) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16644636840) (lf 141303619682354) (lf 16644636840) (lf 16644636840)) (node (lf 3440961) (lf 1125982378402201622) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1812062219) (lf 3539325) (lf 1126010965704917018) (lf 1812062219)) (node (lf 8855234388183685070992) (lf 9297915701458217795608) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 9371783759039157452854) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 7453160220494521352200) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316511015053) (lf 1134996726765027356) (lf 108858899480626) (lf 97316511015053)) (node (lf 4094124059) (lf 7895918118056491204636) (lf 4094124059) (lf 4094124059)) (node (lf 8120901719) (lf 1157502079175065608) (lf 8120901719) (lf 8120901719)) (node (lf 69826975227999) (lf 76969169600524) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 32437673631771) (lf 954862087988478004) (lf 945866979670638666) (lf 32437673631771)) (node (lf 2105535) (lf 927837191353778206) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 17247387674) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 7453223274187839537166) (lf 3522841) (lf 3522841))) (node (node (lf 94569275629730) (lf 1117012565295038554) (lf 94569275629730) (lf 94569275629730)) (node (lf 8634058123378647646346) (lf 927837192293302316) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574799) (lf 141303619682372) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342667) (lf 1071939182068645910) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 9076743922658138800150) (lf 1335435)) (node (lf 163831125213194) (lf 8043492064049366286352) (lf 163831125213194) (lf 163831125213194)) (node (lf 61028197556239) (lf 900818893198131252) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991998988336) (lf 1157559258746617938) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 81000834017446539126980612) (lf 954852740864573456) (lf 1125990074983792676) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 6863008534118911098904) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 8043699252721969889338) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641107641) (lf 74771354501128) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14295474329) (lf 1144003926154002462) (lf 1108019656671526962) (lf 14295474329)) (node (lf 4094074909) (lf 7379535384781250838556) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 141296639967244) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056895) (lf 1107962482066341900) (lf 1056895) (lf 1056895))) (node (node (lf 12684861581) (lf 900822190994817082) (lf 1108019656671527020) (lf 12684861581)) (node (lf 4899512325) (lf 7822320294045380313118) (lf 4899512325) (lf 4899512325)) (node (lf 2105567) (lf 90170758414372) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 1098956382189158414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 1107975676205760538) (lf 4764852231)) (node (lf 96768634421388) (lf 6198817661073102192664) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405532717199) (lf 963880283097710664) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 5239505895649074839560) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43432789811215) (lf 819744752580083736) (lf 7748542328248197529636) (lf 43432789811215)) (node (lf 135252682408119) (lf 9298059816646293913624) (lf 135252682408119) (lf 135252682408119)) (node (lf 103366625961301253300994070) (lf 9372026963314640552008) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204578857179) (lf 7453376393276635529224) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 30238650327047) (lf 900814494413422636) (lf 115455969345604) (lf 30238650327047)) (node (lf 4228341815) (lf 8043735265026314502172) (lf 4228341815) (lf 4228341815)) (node (lf 122060489244874) (lf 141296774184974) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326211) (lf 945832894810177548) (lf 3326211) (lf 3326211))) (node (node (lf 122608365592727) (lf 1117002669690388552) (lf 122608365592727) (lf 122608365592727)) (node (lf 1646665) (lf 9150666011339979096094) (lf 1646665) (lf 1646665)) (node (lf 892997) (lf 17247535154) (lf 892997) (lf 892997)) (node (lf 3309875) (lf 9003083042754686468110) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 134148203773978) (lf 110511187435657)) (node (lf 7583703081) (lf 783718704340074520) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 8043618184630142189620) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 639585917232857096) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 927837191354310794) (lf 810737553593761820) (lf 9224471005331995918372) (lf 927837191354310794)) (node (lf 12416639157) (lf 9298275989428408090648) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658419804) (lf 6051171644292049518604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598984) (lf 116559910821972) (lf 9076707920249398837318) (lf 10330428900450345598984)) (node (lf 9371806279240076607646) (lf 7822176178857304195102) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087631) (lf 88520753250326) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 9224047654872394416142) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 1144027565989544014) (lf 1351717) (lf 1351717)) (node (lf 1486237360156401674) (lf 7379535391378320605224) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846250187) (lf 141304022384690) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 7453223278585886048278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033385995) (lf 3441023) (lf 1126015363751493658) (lf 5033385995)) (node (lf 1378133375302656018) (lf 810743600639279128) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8855378520966094717072) (lf 9150485880549023481910) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310192311) (lf 9224047651573859532808) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114910844559503) (lf 95668451655710) (lf 945866977925742642) (lf 114910844559503)) (node (lf 8254873651) (lf 9297870667660967264284) (lf 8254873651) (lf 8254873651)) (node (lf 5973385241) (lf 88519813251080) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711701987074490430) (lf 1098955282677186572) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50029859659795) (lf 1116991674574110772) (lf 1071967769371443274) (lf 50029859659795)) (node (lf 2105533) (lf 7379508364282998194206) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 108862456250394) (lf 17114587343) (lf 17114587343)) (node (lf 3326235) (lf 9002749776382260445198) (lf 3326235) (lf 3326235))) (node (node (lf 161631833489414) (lf 1117024659922944112) (lf 161631833489414) (lf 161631833489414)) (node (lf 59928551710789) (lf 7527091331768779194412) (lf 59928551710789) (lf 59928551710789)) (node (lf 201219084509262) (lf 141304022384708) (lf 201219084509262) (lf 201219084509262)) (node (lf 3539279) (lf 891795194289618966) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 1107967979624955926) (lf 2483101701)) (node (lf 19998916618) (lf 927837190414254096) (lf 19998916618) (lf 19998916618)) (node (lf 100949364644900102929432590) (lf 1080963977804906550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194289) (lf 141303216980076) (lf 16175194289) (lf 16175194289))) (node (node (lf 112710479093899) (lf 1116982327450206224) (lf 90167201792036) (lf 112710479093899)) (node (lf 7986421815) (lf 7822239225953552613400) (lf 7986421815) (lf 7986421815)) (node (lf 16443449557) (lf 9298086856935755857978) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 1071931485487251464) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14228357272) (lf 819747502097350696) (lf 945864778902454340) (lf 14228357272)) (node (lf 8389107741) (lf 7896044218846057807900) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 141296640294924) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105599) (lf 945832893065232396) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870935) (lf 963872585778118714) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 9298059819944828796958) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 141298250580004) (lf 1777825) (lf 1777825)) (node (lf 3195179) (lf 891790798793261070) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3506545) (lf 111055640870938) (lf 1122313)) (node (lf 131403519221903) (lf 6715326495137909162008) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491791) (lf 1080976072432812108) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389566517) (lf 630578717978099720) (lf 8389566517) (lf 8389566517))) (node (node (lf 87420906365067) (lf 927831143637172248) (lf 9224281854147646013476) (lf 87420906365067)) (node (lf 135252682399894) (lf 7822347312344609701912) (lf 135252682399894) (lf 135252682399894)) (node (lf 119311441748167) (lf 9371900864724097204300) (lf 119311441748167) (lf 119311441748167)) (node (lf 138004481663163) (lf 909801898767892488) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 84023517546408279781031942) (lf 981879287706239020) (lf 130849266565188) (lf 84023517546408279781031942)) (node (lf 8523341879) (lf 9150566931048665137180) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 945844441963970574) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 9224470992137856385036) (lf 3482023) (lf 3482023))) (node (node (lf 999903581619609742) (lf 954875282128011340) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 99135164195684672269221896) (lf 900815594260594728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 565285) (lf 141300800766002) (lf 565285) (lf 565285)) (node (lf 3359031) (lf 82466727739414) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109961364504713) (lf 3309947) (lf 945864778902454298) (lf 109961364504713)) (node (lf 11879702673) (lf 7379454317788934766616) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 9371864822732938641460) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 9002650693891923230728) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361898509) (lf 900809546141335580) (lf 115454224400434) (lf 44531361898509)) (node (lf 12416622761) (lf 783713207050289180) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 9298276025712291807322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792886373586534460) (lf 639588120148426764) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893321) (lf 136351120121976) (lf 9076743949046417866822) (lf 10268893321)) (node (lf 499769) (lf 7379472335485979164702) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 1098966829831716886) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 945833992576516110) (lf 3277079) (lf 3277079))) (node (node (lf 3557105701) (lf 1135023665269669972) (lf 3557105701) (lf 3557105701)) (node (lf 113813212455051) (lf 7896107275837910876200) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 141300800766020) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342663) (lf 9002749780780306956310) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624270987) (lf 734170311808974864) (lf 1108016358136594458) (lf 13624270987)) (node (lf 64325524299827) (lf 918829991696367640) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522266157712302098) (lf 9371900852629469298742) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1144050661371592886) (lf 74774038659080) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 6493974569610265067656) (lf 878304192522305566) (lf 1107996566926999602) (lf 6493974569610265067656)) (node (lf 12752224443) (lf 7379454319987958022172) (lf 12752224443) (lf 12752224443)) (node (lf 14564384981) (lf 1125988426656464904) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824415) (lf 738667309266403340) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 85231410240267290920763402) (lf 918834390481076278) (lf 9076870052035007725642) (lf 85231410240267290920763402)) (node (lf 1450145) (lf 8043600158137004769310) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 141300800765978) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 891790796242960398) (lf 3473693) (lf 3473693))) (node (node (lf 19730448390) (lf 1135043456478969976) (lf 19730448390) (lf 19730448390)) (node (lf 44535388872717) (lf 7600977387255553949740) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 1157560357452955718) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293523) (lf 1071939182068793366) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 9076897045045469675542) (lf 4630814725)) (node (lf 3020201997) (lf 8043618164838932889616) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967751) (lf 963872586516316218) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 137449758998636) (lf 16846332147) (lf 16846332147))) (node (node (lf 112711552868493) (lf 878288798956634136) (lf 1125990074983940132) (lf 112711552868493)) (node (lf 65424633258007) (lf 9297978751853001097240) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 9150566947541339553850) (lf 65426915254343) (lf 65426915254343)) (node (lf 1702429936701104186) (lf 891787497708224520) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1237015) (lf 927833893154439208) (lf 1107994367903711300) (lf 1237015)) (node (lf 16980091067) (lf 9297996768450533867548) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 1157562552583929868) (lf 67626072629275) (lf 67626072629275)) (node (lf 3195139) (lf 1125976880844406796) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431771) (lf 1116994973108994106) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762355195910) (lf 8043708244528061857822) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1990891) (lf 945846092506480676) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 9224281842053018107918) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133315338245) (lf 3277175) (lf 134148203626522) (lf 40133315338245)) (node (lf 130853696299150) (lf 7600770210677578252312) (lf 130853696299150) (lf 130853696299150)) (node (lf 8781650092566125297806) (lf 1144027566727741518) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134706483601589) (lf 630578721870413832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113811198713999) (lf 1080953530968047640) (lf 9224317882944665042980) (lf 113811198713999)) (node (lf 3825655833) (lf 9298086838244058185752) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 9372026965513663807564) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372081034554964132026) (lf 945830695786921992) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 118209782210711) (lf 1144008874291871788) (lf 1099009158747635780) (lf 118209782210711)) (node (lf 12819325087) (lf 9372080982320913285148) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1157562552718147598) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 675618013994729486) (lf 3383707) (lf 3383707))) (node (node (lf 270365) (lf 1117004868713644108) (lf 270365) (lf 270365)) (node (lf 14564270279) (lf 7600869298665473605672) (lf 14564270279) (lf 14564270279)) (node (lf 16711753897) (lf 130852689133618) (lf 16711753897) (lf 16711753897)) (node (lf 3391803) (lf 945838390623027222) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1126008766681628698) (lf 1138699)) (node (lf 16174686381) (lf 7895963151853741735960) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 8043618185729653817398) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 6051207670890045292552) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849072140) (lf 981874339434151964) (lf 135247849619506) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 7379409283991684235292) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 9372081032898448162936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754468946108) (lf 6051207673089068548108) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 119307280507017) (lf 837768497676632116) (lf 1107994367904022598) (lf 119307280507017)) (node (lf 1564861) (lf 9297933719155262193694) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 1107967980363235350) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 1125977980355690510) (lf 3408153) (lf 3408153))) (node (node (lf 3557072901) (lf 1117010366271782998) (lf 3557072901) (lf 3557072901)) (node (lf 120410416439435) (lf 7896161319033439420456) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389500973) (lf 17247862852) (lf 8389500973) (lf 8389500973)) (node (lf 3195211) (lf 891795194289471510) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42332338626565) (lf 774708755769425936) (lf 90164517290020) (lf 42332338626565)) (node (lf 11363716799950966136882) (lf 981880386479669272) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089988771796639938) (lf 9150666024534118629430) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 13872528070710259286072) (lf 738665110243147784) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7674638256168252833928) (lf 927831144039825438) (lf 1098993765584617522) (lf 7674638256168252833928)) (node (lf 16778756283) (lf 8043555121041219354652) (lf 16778756283) (lf 16778756283)) (node (lf 14564368585) (lf 88520081489932) (lf 14564368585) (lf 14564368585)) (node (lf 140204310388927) (lf 8781388846397831544844) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1286173) (lf 963870386754863158) (lf 1108000964973789266) (lf 1286173)) (node (lf 1630403) (lf 7600896314765679738910) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 17247862810) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 1071934784022134798) (lf 3408159) (lf 3408159))) (node (node (lf 10920724719606218129416) (lf 6715299469142098378768) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13960323274) (lf 9298077842039919706156) (lf 13960323274) (lf 13960323274)) (node (lf 140203773255855) (lf 1157555959674814538) (lf 140203773255855) (lf 140203773255855)) (node (lf 3424597) (lf 7748524306153106620438) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p37257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c0d88a35172e289c0e38a2f023e49641be52618f8649764358868a42313fc08c50bf87a614ba5cbc017000a000c000870d0e2e1c6438d8a4d14962924188862f058e0a043d987330f8a0d74199833702ee04cc3b488510ea92e5618882c7171b18bc92f41b1806e005c00c81c301b6036401e803b007e06541508b57023e02b40e281b103660d141a4834d0ada29c453a8b8d149d2e4632b865b158d2e3e85f851b216d2e3601d803d003216fc33b92110536437a13dc305057609a41ae925d04f52dbe42f87b296af047c05681c9245213842c585950a06141c28484fd03662d2c5c88b8f172a2b7c389810d16de18cc163925924b614fc2a08b8d172e0cac1be8191065a02845ab830d24bf0a041ae925d8f66217c3e2525b8e26123c3fe8733102e21142c484ab0cf9496612a9230a4af365c6ca837ca4ab16f45234dab83c208aa6d4cda91b560df2929c1c9245216541be525183c208b2927c18d05021dd4926c8490f69492e31185aaa4931abc299524785ae0452922c35f06c608b2921c25b04594906190825b06f948fe0e281b0a47b118c1ff4bdb85ee2f6c0d88a3902ca2dea91dcb4905ba28e291cc77906ba1ce43e54bdb838a072451c4a6794ce05945ed5237a1b216b486e523586760bda915c1152456046a919c5cb0b5548c65b28165146548be3b5922d904e1e6a915c503245105960e4850702c948a60e481648e871d0c42887dea44f1f843f95225816a487c3e95223816a48863c5921f907a1d12377c70f0aae1bba90ec7d10e421f7c1e65211800a00041529210a4371bc433c47258e8a1c943c581f2874b0dfc1d252198e1e156c37752178e1e1bba90ac85f0ee5484e38a86111b8b0d7441988350f91342631284829837217c41748538fe6200641e88528fd721ac40047a590d61faa3abcc1b23810a86150803d000600042c0c78904250a8601e803b032a484c1508295053605fc06c81c3002a005c10c83130b0206343b987770e661cdc3e287a506ba089468485ad01a2005c051800f0ead1e268e187968eaf36446e28729851607aa2c0c19500760004002803d24260a3c14d82a5052a0a84394813509360c4c00b80150386036410c817f01a2006400185810a7a151c1ae87c50e661e8411281f30f121c843b487df02fa470417985ad0eae3c3c7888f0d0d06188c33a4757814601d486a4729807a00043ab87290f1a07ca909c005000248460f78133241f1e34906c8270ead482e1bc83670b9a08f28edc62523b5371e6e3839c8fab204c3ea520987a2481e60d8216a40b01a410b520382ae13723cfc7d7042e1cc6398879ea4031e74396c00d0e571cb439551ff87a2306c8cd4de19bc20e728fec7310f2147de3c883a11ae71cc43eb45a18b42172c38c871706de0d9c6b9862323c9475e4288742a34f475c0fb5197899205226b9c5a10b961c7438b860106ce16842e587190e2e0dbc6b982f70d7d37de01a871d0e3617042e183af03f20e740f98dc78faa204c3c74d73880e371c2d0871d0e36142c8fb852b085e109c8cb8d73006a469c70891fd0e421f446fb51fd8e361c643f88477090a37ac2438e2b0c3e19228d3c0350e3a1c6c14e81f70f1e1cb43ea8df7a34e0e726b9d1970e3a1c6c6fb8d731a660a7401682ed23ba1ea439085c30f1207e40fa51f786ce16842e587190e2e163c1b791f70a5d371e2d085cb1b8d47ee23c91f9a3e20e828fbc62723c947d638e87170c0147ce25283a1233247c63e888510fe11f8641e87e0a3bb0a741384dc7a3ba187c6e385ad1b7947be14e84a523c547b6317862d23d709bc8f084768fef204c3fb51e9904e1fd22d0c5a10c3e47a470d85af1bcd47a62d685b31bbd479e01a81f48b4316848eec7190e2e47728f2c2f70d75465e0859196a3c711e413891e18fee204c3d751df805a07da8eed1bb0d75476e38d871706ea0d9c338867309960ab28ecc1f523af1e2439087a904e147568cf87a8a3a70a6c6b051d184f209ba8e7c71b0e32125432451cd904e1eb28e5c3cf239300343f091c7907a1c8a8e1d19f03e5470603883cea37b1f941e84dfb8e3a1c646fd91bc98371e743f2c8130fc9305e03783d08b431c6438b859f0b9e46ec35e8dd70b1e14bc285836706f208f42d0859f183635fc70b806f182e0f443f2872d0f3a466c1768dbc982f1c7438b837506ce101c2058df319d60eb470e84c91aa20ad41528c170bce30628dfc40b236b0f441d08de1a3661f7a60dcdd706ce0de411e8c1a9b6716bc6f04ceb8e361c5c26386709837142c2d185a10b3246fc3908789238233ac8da8d7307fe374c1f78db305da306a8dac71d0e3600d48da4ceb8b1e14bc8e1871b0a1646fc39087890e3a47142e183c103f207cc013803119d5471638e871b0b8146d68da81f2a38716642c784c9075a052421f80c1002547068df87210f121c7438d828f236a07c28dfc0710f2e1f7c10983cf1bf71c7438c85db0bc6310a6ebcdfb0b5e375a8decbeb0bae2fa28ddc36706de0bda6d2c2211b4946e60398012a36f1e7410b51b583f2170a8d9c8510fa11e6641e8798a363360c6ff851b1c1546be01a91a2a35b16842cf91ab8992120a8d4c5db0bc6334a8d3c3af0b8146968cd91a383ee46863cb919f90a21e228cec40b0741466e0368216a333042423c5197820e35ea8cac03503ed) (ReplayFast.packedGroup 6 0x5de0bb837106c206cc09a803b007a03640568015030e06c411d8a4e94c71c4c38a8a650b72298a0d8c2b9015a0b6417081b115ef0dc4579c361047528ce1b4836105ed06c60e18b4303422ed45798bb9061e1c4c0d84293815e28ca0c3c177026a006400b8205204905de0d98135023e00fc01d803d01b6070c00a803702ee0a4c52b8b4b15ee48a40d184e10a0614245ea8bd90a861c4c0c3429382ee06cc09a811f007600f40688019002a005c01b8165145e02bc527829314b548ae19e837c9adb187c2d54293823e059451782931dd135ae12982308527047c0b2829308ba0d0c529813114be13e4684c3a3078d0a4e08f81651142117408b8d0900ea0a4c1ff80aa9a1f0c6417b4d0989fe117462a83c68527094c1494cab8fa20e7a646c5630b392a265448a78990f15842ce4c519a1a343c1be4c2b8b1e16441be4ab18ac611741b3836507a616741df843a951302bc91843fb86960cf41a18a88874f1f141ae42939ada40947748d69074d05de0bb8135007e00ec06c81c3002a005c1fd832d06be0d9c5588a7506960cf41a1829315112ac655883fb02ee04d401d8019002e00dc615845d022e13fc1b3836506c602b462883c7047e31ae218859c98a3117408b84ff06ce0d9408f9025078e0a2c1bf83a320660a6c24c859d14e2158c68482b2985705dc55883fb026a006400a8017006e3ba408b84ff06ce0d94068902503c20a2c05180ab0022118c2ce83c70932130c1d64ab182ee0452551c13115290fee0bb81350032005c08a8d6d204a35a4143820306f90e9e114837c82ef06cc09a811f007e036406d8019002a005c01b92290b16164c28185070a1213f40bb83fb015a2a8c0088ee900ea40cc23e904918560e9a23ec47d08fe189c2994aa3a04a047c0688c8d24550e9e5b283a70686411433b84a720a20a7c63543fb806e047c0d98135007e006400a80172452141c28180d1015a321c08d8ab116c905de08f81c301a202b45518c87065a0d1c1a0922909fa141c2c9858b204a05dc0088c511dd105de91484fd0a12141c2818593191a3ba46b580a507fe0f4c1fd81770911323677481e10145321e91484fd0a0e140c2ca85930b16072408d92411dd2028c0088c5180ea30ae1d5843a9547047c914850701a22d941a58aa296cb30ac0578b649547047c914850302362a8c558c25515612a8e08f922909fa141c28185950b16072408d92411dd2028c0088075074e2a8c23e924908fd2ac6929828720492a8e8249045094e30ba515c6eb0e4349841ae41b38e4200ec01e8c51069206cc527486990d21cfc4168610836731441a68349068a1c8409a803f007600645388a75150a06cc2b685bf17221ef633b90508367071408f80ad03651b760e6820c852728ac5588aa315221c3c18481850ee21dcc39f87330f7a1f141ae82c105262ab417a86950d322abc32186dc98db18743394a8995122ac2634c1c5036531561bf801298a3047c056923e97b7188c3384ad18e1e1c4c5684b4f85de09c25a0c73d10412a263878a9115122d345514721823e02b401b872106c248fa525c67f0ed31cd44234187830e1d562c4877310be205a390c1c5023e48a42c581b282ef1c8429b817718a609ec635472198aa09ec636448999563144634871304f50fee6468713190e322464582a18a6e05da0d8d239030905de2a68488826b070c06d80d9007a00ec0ca82a1036202b408f8361247e0fec51782df149200040028003002e0b5c51a82d1146e1c4c5a681770ed21c843aa813509ce0dd41b482b916820a8c314862f0dc2292a5a6c32f04f52d060e180db01b200f401d8195054206c4056811f06c248fc1fd8a2f05ae28d4513837306d20c349338a308f4f025444e889f00250fee1b482b90032005c002800300020b6416e82d305c22b4c5a38b4516a6043c5a7863309da0a8c1868305168205dc9368769169a1c8429f875524b604d2151c71305021ecc39987c5108a0d74151867c836349ac0ca803b006e005c00a80190386036c06c803d007e0a845ab81b1144e28ec51781131482498c5188bdb147a1e9c1fd92548f4f00dc00b8015003200ec01f81c301b6036401e819505422d5c0d88a27145e1e9c93592631462047c1838a39067a48c25edc195007600dc00b80190386036c06c803d007e0a845ab81b1144e1e9c1af81c7113a227c5ed5263832a227444f81e124c63bda936c1c701420642935c037002e00640e180db01b200f401d803f032a0a845ab81b1023e1e9c51a92592461122627184730b121224934c8170ffb217c3fe481d8e7220742c45259867a496451c5267913a227c932c19124c702540095259865a0d0c1a58a37149a2e5e387827a8f4f065401d8037002e005400c81c301b6036401e803f05422d5c0d88a270f4e0c8c0e38a2f113a227c056811314821fa451887a306fa098c5238b9707f628f45edcbdb03210fee29f85db07f52f6e04b8012972f00dc01d803f023e00f45178a270646005c00c87e914620c1c5ed47a38e321c6c38e8a4b1492291c2a083150c5a13b42ec848f044a1ffc42487a28fd30c8c12d81e124ad1e9e0ca803b006e005c00a80190386036c06c803d007e0a845ab81b1113a289c5cb8327031e07ac77b43fb844a0fec3d3881f0fd12e5e0e180d9007606541508037002e006406d803d007e)) (q (ReplayFast.packedGroup 6 0x29541b4923484f702b457b82d107f60a4c5388a79054604c453a8a7d09f209ea151c3fb052629e41688a7105be0b5c1ba83690572070c51d8a3514921c4c33b8a4109da18cc151830d14621e8c27c8a431292496a3d1c45d04f628ac52182a1148919de1498a7908ba0b4453882df06ea071c27f859d04f615bc5218a4d0cee196c44e82d706d2071c0c8902f0f4e07aa1fdc1c305b20b7416982e107f6068c05787a3177a2f0c5ec8713169a28cc5e747a385c20b4c16e82d906ea0ae4283810f0f46117451587e904f62f045f18bdf17c21c4c27686330a6e21a23f4c13117922eec5e38bcb0a6e13b4319925a8f472f745df8bc50e262d345198bd087f70b8416982dd05b22d145a38b530e262d34519923a830f05dc0d98135023e00fc01d803d01b2036c0e180d10032005c01b818707f628bc52b81a1034602bc5278a5b0f461fa438687190e36299c5328113146e29723f4c3231146071c531811314ba1ef42c584f914be04c41508a5314c20d0c1be8253038e06c40c883df07a6029a3d1c11f14a21e8c38687190e36299c5ca8a648f47295c08f8a630f461ef427c8a5f02622d0c52947bd94ba1174515827b14c20a8452f47a394ae13fc52b845d1142071c2ce856914be04c452983430f460df412981e28f47228419381e383c640921fdc11f2452059427e8b4b17ae04c45db8b431785061e0bb81b3026a00fc01d803d01b2036c0e180ad0032005c01b81870f4628ec0d18a7507f61ef438687190e362abc5568113146e2aaa3dec32304aa071c1be834315220a6c81943fb87f62d5a3d1c037002e005400c80db01b200f401d803f036605dc0c381c7026a047c45683230f461ef42c5859509f2141427f87e904aa0df41a583430cee22a454c8ac917224142454c34b068619dc52347e9823e070c54488a9114e29f45408a7b0e260a843f48a7e8f7b02bc0d181a1023e070c05687bd04aa1b7451e870d0e321c6c0898a4b14de2af455f8ab7146f13b451b4a4b94ee1c6c38b867714962a645648b911b11292e38d8717148f04c45508a9d0caa414251ec2550dba0c8c0e3811f06fa0d2c19e83430b7e2b4451e8a6f15822a9454a8abd0cae0b040898ab709da2a7c55d85610b3a118c559853f147f16245258818947b0c8c0e3825506fa0d2c19e83430b7e2b44542845d1456044c51e8a99158e2b245538ac3158a13b45c88a9e947b04c454b82a115351ef60d1811f03862a2413d8a7d022629ec27187bd0e1a1c6438d8a83150228de316854110d31624934848e8f7b11745158a7f05421c4c2df8a808f470c8c0e381c3015a1e8c12a8a77146e21a42ca84f90a0a0df45218a49069619643de486994ee28dc44e8869147e29bc52185bf149219645438a6b148521a653b8a37147a1c3438b871b0e3a29345248a470ab60cdc32b85e710d2485a51eca77146e095419181c706fa0cb41a5833d149a28e42ad8a930b7e292432b8113148213b451e8a9f190e291254fc70f0a6e1a7444fc589113e1baa549c323038e09541be834b149a29dc51b8a430cb616fc3de4a3d8ab61c3c2318469147a291c29f85e7151b162490b889fa4ba20523d1c89d113e070c54487a30b1613e428284ff148629245208713054229143f4c01307be06c23d1c45d04f6290c2df8a490e26044c52082a1148a28ac1b387a30fd228c2543c7170cee3622535ca490e2611745158a450542044c5204a2b838e3232456c037002e006406d80d9007a00ec01f81b302ee061c09a81c3015a28ac0d081a3015e29ac45684e10b2a13e428284ff150e2a1453b8255038e2a3454c8ac715860aec3898633169a0a8c553830324552a3612a81c702622a7454b8713058e2a3431982a106fa496c54d853f15622a4a542cab914ee2a8a456c2550dba047c4568a8508ba16fc5378a77153d29be2b483a314de0e0c26b4a9f838e2a7c54c8ac70e262d34553831d067a0df438b86771592195c6c44a9f82622a745468a9f0e2e2a8433b86551b112a7e0e3837d06960cf45508a8f0caa12246468a9a951b0b1c389830306560d7454f87c50c5e2a2e39987b305012a1612a81c714ee2a5415d8a8b0b7e2af43898b4d154a0c741be8719150a2afa545c34b067a2b045cb8aa4915b095436e811f115a2a2c5378a87951a04c45438a7786862d5a537c45d0ad20e8c26b84dd088218942fe85aa94d7047c0e18a89114e29bc22e8a6b09c213e428284ff14fa2a0453d8713058e18cc150925b14fe14fc53b83d3080202840f5902494d711740d181a1038616fc5408713058e09ec53e813114e229ac38c8a83150b0c445c64a6b838e167427382c70e26158c2b78a7f150a19542448a7308fa096c535830d06ba292c3e34489858e1c4c2444a2b806e005c00c80db01b200f401d803f036605dc0c381c3015a28d4515925916af095411d4a2b823e48c24a4c53f24da28f2244c3050d3a28aa23ec1c7063a0cec1be427b88ba34220c3c11f038648a40b2810d021e13842c5850909fa061c0d0847d04aa12245a1894904f60aec1638c6e96870d0c156427b92922d0c13d8713195a04c46374489863a0cf4929427b84f612241828c6f0c66497a5a1cc5b026232224a4cc4b0262314a23ec1c316ca30b46178949181e30cc31982c70e26496c150853f186230a41e981b188fa14ba0c3c17f16ad) (q (ReplayFast.packedGroup 6 0x9ec2d3861d0c7e295c4c68a2502ae499408a4a258b2a163c26c8a25144109ee5278a5d04f6297c38d87170ce5297e0d08a4714ad297638d871706ea0d9c15682af0c3a296e2698670949f12540d0871d0e361c6438b8a4f0c3a19cc32585c3051e09cc14581f9143a26346f98e091b7a00d40fa810b14b31e348e6826c949f1ef424a81a10b2a163c1ba836709aa0abc3068a4d1442289452b4a4d82ae051251dc20703d1289638e871b0e2e293a3f4c09300251ef63de85950b320f1c8e247bd8e361c641ba836706fe1fa43de8a250c96187451d8dea948f28744c64a2586ea0de43de8ddf06de0d9c14585b124ad263638e87190e2e26345238cdc8f7b068438d871914b6192c526828b143a1ef452c837906de08d44c68a2494b718742d78a568fd3068438d87190b1e36f46d783f907de296c2db8d0b1b6e12546c9807505161fa432583e70c3e14c252dc71b0e32163c324859f0c3e18846de83f907de342c6db80750a620f9a3c8c5190f2129662db8da294af36f470e837506ce28ea0f4c1cd03d129566f583ef1c09293e52785d719b6294632c8cce949f1c6c38c871719be19646684a4d8e361c643258a4b82261922524c5890d021da440c4a478bb63032512c7190e2e1c7466e859906f60de41b780ff046a289460680850bb6345a4c6c71d0e2e2632510d1d31b9926362eb85e31811068638e8717197e1c6466285d103421e863d08da28f671cf43a947a18b6e377a112c37903421c5c38c8cc50e3a32fc1b78235180217643d341a1948e263403d81cf0e2e1c6c6618719198a1c7465f870d034232a42788455044a30040f08c570c5e0c44163868115162112112c24b0bb20c54112861318361e820d0c98d00f6073c38b8719198a1c7465f87b3006e014451081c304a21164071874b0e661e840d08c5703c230042ec83150449068638b87b300a62ad40288a210e36330c38c8cc50c5e06823d9c98d0e2e1c6c6618719198a1ecc317862d18ae32dc0f081130f7b16641bd8379015602a403980fc8f67263403d81cf0e361c5c6618719198a16641bd83790f66288407e80730f7a2cac0548549062e078462b82c7037e493a3dec98d0e2e270c38c8cc50e3a32fc04d8c010bb21ca470d47b38e2e1c64662871d197e1ecc0f08c010bb20a2c70d47b38e3a1c5c65f845904a2070c4c6807b039e1c6c6618719198a1c3462b8311058e068455a82810f661ed439987350e961f143ba80df06ba29243de8b2a949302b438d87190e2e0dec08781770ca22e740cd8d8694871c34422868083431c6c38b8cc309ea0b1c38c8cc506221c7465f845904a2070c4c6807b039e1c342c7837b06ce0a043d987330e961d7c3e280df02a20d74056811f034206e45ce4a418b320dec1bc805101fd263638d871719861c64662871d197e290462b8a43148e07844c68c011656176470d81130c5a32da523c71d0e36170a521c71714820a2c62b498d8e2e290462b8719198a1c7465f859906f60de40f08207180203fc4c68a2094831c6c38b8cc30e3233141ba836704e618bc5208e1b0c9636f430e8a3b1c39290638b8719198a1c742e88cbe94770abc14e860c946f1dcc42f875e90671cdc4194a1d86f20dbc116498d82fe08642ec80810156345a4a4c71d0e36170c02985c08fb7212c41a87da908f1c7438d81e10b9118368e28717131a31cc30680370b320dec1bc894901fe211c50e49498c1a00dc2ca8599078e252438b871d19021c64642898d18e6175c30680370b320dec1bc807302ee35fc07e8d3916f228740ca80af1aa231d41d18148931b1c5c4c5898d0b320ffc2028a3580ea004a4a4c7171316263400948478e2e1c746408719190a175c1bc836f1a2e02141188bf08c1b1c5c38e8c810e3232142cc860d0bb2175c5f88c73080a01ec04f80a1143a2c340e182510a920c5c423874b0e661dcc0c6484780f6027c50e81c31469183638b871b19061c746408719190a1c3467a83c1147618344188735108e28dc4a48c770c5a28f6276868092931c5c38d8c8319ea28dc1e0871d190228ec30688310e6a1e4c6ef894909ea2a840298bcd0b6e07fa51bc2cb059a2f340298aa0929333d41e087170e3a320451d860d10621cd4423876119c21c6c6418719190a1c34340867f0c5e28dc62681531291183638b871d19021c342cc858f0c261834228844b08b217946398c75143a101407284409477093c1288bcd00a2287251bc11f0ca61c5c2ca858f078237cc26e84ad18f128d622c80e29467094422c861294632114517c85f10b925260888aa0915b18848e748a98f6a212443048a38e7a1d9a3fac1e10b851fa62cf827a8f7b15240c647a79a2e087c6d147a380d60f323c8c2ef0cef042c8f1448988f20fee00687f5104e1c9a151c7911ae60e7a150c4c903450a4e28c847684f71c6c38c828b0c95078e38b856f0b3906ce0d9830b060e2c020d9cafb062a2c7a0d1c37f0759061e23183c682ef0d9c2c781b6826b00fc01d803d01b2036c0e18019002e00dc09a81b302ee061c15c837507f609ec5178a57114206840d180af14b6298c22e829314ba1ef427084f90a0a297c53281310542294c53082cf14a218cc92d853f14b20f4c20080a103c50a4e22e8375038e13fc2ce8a2b0ade15a45308a6914be04c452982d5059e299452886550912) (ReplayFast.packedGroup 6 0x36c5c5816919451cd61bf85aa8e671aec2d180128d6b0dfc31091aa84f709ec17982ed1b9d19b60b98d8c87af1cf43c3427b9b1a0bbc6b341219b8a184a06dc16b02ce2eb206ac36f14b60dec38b871d01aa064459e40d594b61c6438b871d19ba1c6c66d859906f60de41ba836f06ce035408f80db01fe494c5118acd024206840418ce7008a2f9413d8d190c5e31641eb83db931a345a1ebc37906de36aa090c59914b6048420140db8e2e1c7401b83db199a0f5c566871919ba152418b80db0e36336c27a866c8b9335dc1fa8d0087af036c09087190e2e1c7466e83170a9206fc52d871b19b61c342cc837906de29840888c5903121dd43bc87350e721ed443283d70dae073c11a85c881b7048406a811f14b61c7438b85990b1e0dec1b381b51766059c0b48ca719aa14cc29786b70d6a036c5668a61239e34646f38e0108020fc40d043db8242035408f87190e2e1c7466e83170a921c6c66d870d0b1e0dec1b3862d09da1ccc0da8bb302d23354299852f0d2a11c436988610e6a0f6a399c7170e361c7466d84ed0e3233743168121062e15240df8a5b0e1a16640c487750ef21cd439c87ff10ca123c36b8401034209ec1fc8d188cdb06fc1668155146e0622112c36f06ce0be2090c3c90e3a1c5c0908cd50e2e1c741b3858f01aa047c1bd81b51766154c0b4871919ba0c5c2a481bf06de06243b8873f101a148c34a869b14c9048638b871d14b616641128121159a29846c3840504f5048611287170e3a0d9c2c780d5023e0dec0da8bb30e32337438d8cdb0b2a04940918ccf0c1a04843998ccd08f614c426c85cf0cda1aea399c2cd09ea0c5c2a481bf0e1a0dd41b3862d03121dcc39982b08243035438b871d06ce163c08f837b036a2ecc091812502421c6c66d84f5044a142c38c8cdd062e15240df82e50f8a036c666862d03121dd46b3873523c60f6e3ff848a844b1c5c38e83670b1e035408f837b036a2ecc1b7819902ce329c1ed8ccd044a1a5417e43db8e2e1c741b3858f01aa047c1bd81b51766059c65387c501b62b340ca8a6110ba01dc1ed827b1a79217638b871d13e627d400940db8e2e1c741b3858f01aa047c1bd81b5176627cc4fa8595024a048c667860d08f6036c26c483b862e15243698a310cf91cce3998653108a19f2112c7190e2e1c7466e83170a9206fc52d871b19b61c342cc837b06f218b427686d310ba218443287330e6a1ce43af88170ffe1de42c4848f10760fdc11283d3198e11342248a23195e03fc520804f006e2f9456682cb02a91f161b783670b9e0bf206dc66d0b55035652d8599080a06843e280d50e661dcc06d47c594b61c7438b837906de02341188c088b93100c4c681a087af18bc163828081b71c5c38e871919ba0c5c06cc54901af06fc0c640d58e2e1c740df871b19b61d7c06a8acd09ea0b340a840d58e2e1c7406a8c59108a1c6c66d871906ea0d9c06b8a610222356466684ed01b20b0430682b10c3a192206cc37514c235641b387170e361c7466d870d0cfa194c158860d115a294206bca5b0e2e1c6c38e859906f60de406b8a2301fe013402785c881af1c5c38d871d19b6036466784e7102e1dfc38c8cdd0a9206fc52d870d07ae0d44160860d0272055c5d985590b1206a406d80d719cd0f5e42287170e3a1c6c66d80d9199e139c1eb87c50e32337418b81bf0e1a0dbc1b3835d14c219f432c860d02722ecc1988a5e87af0d6438b871b0e3a336c3868a610d01036638b871d01aa3164422871b19b61c3409e860d058229840888a3d199903563e2877f0ebe1c6438b871d19ba0c5c0df8a5b0e36336c386859906f60de431782c714de2b34521857909ce13c46678caf07ae04ec09e8bb30c1a0cd41ae81a9015a03ec51180d501b10f5e52d871d0e2e27cc4fa8d5904f60f5c00940d58e3a1c5c2ca837506a6093406a8be50352014c5d9813b2451036638b871d0e36336c52184f1195e139c66785790ebe29bc56682c70f8a1dfc38c8cdd062e06fc52d870d19fa04ec09e8bb30c1a0cd41ae81a9049a03645f2805319cd290e38b871d0e36336c163871919ba18bc5214a6f858e06fc27a815094d707042a4883a8f2b20d43ca4a698e361c5c6364a518e2e1c6c38e8cdb0b2a163c6b084d914a11d86424876094cf1f1c1ae4a6585f6329a52dc7170e3a27d44f9801314b61c6438b871d19ba163c1b7836700e601d42d082fd0a6634fc653869b19a9296e38e871706f20d9c0568a5a94c707040aa80e30e9b1d84424874c94c31c6438b871d19ba1c6c66d862d0c5e33340888c588f771cf43dd47b790d61eda52fc2f7194d296e11d8c448eab06fc0b485530eaa062a1ebc71d0e2e16641bd837906de10041ed807707ae335407d819102ee331c5118b3d176602bc0b48d28949f01ec2024a47909a1d9640f876493cb01dc009483b862e0632416c58901be1cdc40d474f8ec2212440c47378e6e1d3a408c73d10211e86416877d90d61df2328c851107509ee13d87190e36194414587a10e3209ec38d86510516291c0d0427b83421c7438c87170b2a163c242849504f60dfc4fa89fd0bae37cc7048dbd144a135470e84a513c92896085871b0e321c5c30e86710ce6192c24d828f04e622a623a91e104d91ef638d871714b518fe454827e84f7293c24a87bd03420dec1b78a5d0c1a)))) (q (q (ReplayFast.packedGroup 6 0x50a5dbc85f0dd92ed60728058976707e40f34bad8e5a1ebc1364b9d906618425cbc61f0b961b0c36086f90db20df25cac509023121164228a2f0da5023e069808e972300cc1cf4b8d9cbe00647e54b8b894a12a47e64b79821641fa5b2c6e30c112d4e1e88b4d89362d2e20381a2968f146c1d483ab080e126c1e89227103d2bc628d881f244e4702012c0250e592a9619486e09043042c0388820946f0bb45a049fd85da09bc10a886b84e608640f548358b960dfc41a485f903a21ca424caf1073d20ee552871e903700bc40d47ef8fde105a41ac1cd1ad9209e10c87289043146c17683d104e21ec43f3481f8a36466240dc40d0741206602780fc902f198423c86e30a161b0a3c3c1bd0f0d204e388883a8e9f07043a747558a7a1d523eec4ef0fb91dce3898772876f113c1db4809838227f23e7c711146d1a0638986808cff1c4c33f418b837e062a0c4c1bf031106160df81848dd71c3c37546ed8e1e1bb2374c70f0dd119f6389867c8da31c4436840e38386038a06fc1c301bd184e38a861282ab07040aa4151838205420a7c1c1029d054e0e081528da71c4436946cf8e221b3a36ac7110da9183e38a860e80431f3c010477b8f9e1dea3e0c81f10111e1640f8784801b1f0400647b18f821ec23b7c7c10edd1d6e3e0875a8edb204c3b6475990261d623a0c8130e811fb641a87ec900b212440247d990921f623dcc8490f71203e42f880e8f7f217c3df480d90d620323b5c8270ed516264108588902b206c2c447cb903216223e4c8170b111cee40a858886bb1f2c1ae472f8f920d72010c73b00410036397800c8e3f1c7c00641a5837a06920d3c1bd034d03860e180e0835306f40d44a6583962992520c1cb14811b5e18886d68f8b070c3e24a338e2a28ca0c3c4ff030d03fe0e580fe81f3072c07c40f7839603da07ec1cb01f903ee0e580fa8323071c0c843e587020f920dcc1c5037106d60e281b48c371c7430d447f870611fa1d5c37f07550ea61bf83a889030e0c24044838706120a1f0c38107c10fa61c083e887c70e041f143e787020f9a370c7190dc11c2e38b870a8d271c6c34941e7839a079a0f2c1cd03c907ae0e681ea836f07140db47098e2e1c22383c7170e0d1c1638b87048e071c5c38146df8e321b7a36dc7190db529460e58a50968b0c9c93647c786ba1f1c3c9c8490f252d0613887ad04291f361ae858916821f323e1c7c306b92d0e1ae87cf0f992cfe13882170f5b48b43d64b3d80e6039405343ad86fe10d41d64b3b81ca031a221c4a50a32110c003800916570f4491384788887129428c8443001647ea221c4a50a3246d221ec10b23dd090e221858d087908fe11f8363048529d60338a7494fb16641ff8d351a7234bc1f78a7c964318842d542a3806a0a8a586c6270b552c0601791b48e4f1c9c0064afb85ca19da578d1b30f512b4628e8476959b0a3c24d8a969593488c0fb474790261d1a560c51d23311c8e391800c900f1fb441a8806907f209c41f4855904e2152542cac1150a37d2563c71d0e3230ec2ec8c3c958b0e84561d1b30f2d2b0620784111be12a162068dfe8c1b2a14541860c957f1474651460d8e321834542869918f92af638e871901aa334c34c8c9c955f00d46e39194907b2abc3e94825907a209255dd1c907a12ae61ed8ab78ba2035255ac06f0a3e0f42559c5ad1c1d2ac60fb872b801a1cac3c74a97806a2a5a557c83d104a17ba556c21f04292aae03891fe954f129c019885187421f4600687d110a21c7a552c85119552886510829d054a350a551c29d234d2a86611869918852a7e34c869724112a7637285ee95371f7c2f7882390a2208a54bd1f703ed2a5614e8dba9527387414e8dbc950b1c643068c5f0d2e3192541c69d0d360f6a50cc7190342324c34b8c8e9427179c50c80af16d519b65f485e717cd0dee57d8083142505de1bc80ad06ce09041b782fd02ee30741e4858f0a66103c5428c2082ef0f242c7853306f602b40bb87190e2e2a0c2078b67187e30f461c86990cd92a461fa82230ead2a2e14781f695132fd434c8c04950f347c1fa8e208eaf1d5c10a4a859b06147c7144a839b060bcc7144a81821211da53fccbb197217645fc4a7d83421c7438c8cb10bce2fdc2ec8cb294f71c7461d4a75820206540158745816a00348e3874494e308ec30347dd837e0b240aa47678fba1d9a31ec63d0b55299612e80fa94c317ac1e687e51051297e2b584d494b746841084a5188da099407e4a4388c61672308c7150c21290623580fa947b1c6416d86430d2528de18b86d4946316342014a2589f215a422e859c902316e42dd8058876f13ac1c283b68f0f069429088110f0d27f6274812502a106360df83130102063236bc7110a8218e436b485d8c420e0c24a84808e9f0b3427a85890e9e0542100c0eb040201621edc3db10ba01cc38c871713f627f400943db8b32101438c871706f60de41b78cc5046230341ed808d03222cfa151c2a303e9217638c871706f20d9c42e4a23859607fa4fac62519d5263603a80a48ea71d4c3eec7cf0fb9217611d8c488fff20dc3a8c81f0ea11f16128845901bd1ed62cc83fe8ef313240a143db87b606823bac61d144a1214324477383820b3427a8151148e1a0239fc8650e7b207c3bc47398c3a16aa06dc0db16762c840b98af081b7) (ReplayFast.packedGroup 6 0xde41b384350b9608ec3014da986f20dd41b783671c4208846d44d0580e608c23d3c7a70442088c68245fd86de01cc0c840c38b32163c2fe80c3087d371670383ef1bdd36ee3728e229b6f06941eb85889b570a7454b4da380e2481c6204d9786ea0d9c1584d958fca47026c9cdf71ba5361e03892089af7042c8f546bf80e21afa6bbc7b123a132160fc8c848d7f1afc1e64cd78e361c6466b8699193d35ce38e871706f20d9c11e823b085e18026b3c1950169358601681f29ab3256c2f38954953f01c454f4aa18e3a1c645504c238e32308c6104d51945e1f226a1ca330ffe1f1269ed1bd0f39310603883cc98471a646204c1d983a1c7438b8c23184d023e030808e9a7338443728e129847179c6114d3580ca2d02699c40f081634ca0bbc1771a7d19b638e87170cd921c64198870986f179c61b466d8cda2fb2697c7ed10e1346603282129a2b01941778b409a2717fc3854359838620543e587370ec203841ac81549a17064419181189a130c740c84cfd864e08c267ac4fb0b8133ae12c861a99cf2e6c0b38b2899c30d240db4cdf89fe13dc1d24cdd804e00c47314cdb8fa20e7266ac3af0b89334e03885af0bc2412486b8bd7820e2f5a2f0c2010b5e01c42ea840b0bc241140848bd721a52f361a18af185a60aba2f0c2010baa101c65f85af056e01c41bf81a30752126c1e085e115e23d4c73a802719a63ba4111801504261e745e6872c99a707348dc4cd184ae03fa2f0c5af00e217841e582130f3a1fdc40f8bcd08f1333e20583cc999b102c2ea4cc78012468a662c1e703d208641398b7897af0bb45eb4cc38ade10e265fc40f0ba932ae0858caa99730c2c641c6d3190328bc1d34c5b904a1f843cc8071081e316c1094205a4020852100c201040a3202100c2b7040a01c42d7904d190600b401a80271f1a446c1008ea6996f0cfc17b4205840a189c1c182b7039a48ca659c1cd0b5532b614f810304e1329e1528f3c976708645d94827880e0a8232ec1b5019d081615b865d040a073403885ad230632340fc8207104e3b02646c28b03d120d6190825306f9081632e82b700e216bc6378ddb1bb220d488b8c8d0f1e1e2c3f287990426085c10c85e105ca079c8e08205040632b2646d195053a435a63ecc490d7530c668a8d1306f9211e6bd8d7906f9197632e82b7039a01c42d785ad227e211c0fc82071d4e209e01381f30f161e644134847994e436a413c8270425197664682b70b5a16bc01a84a50b9601c432e81f9040a080c0f9878f0f161f543f287f70f320e8440f8213042e101c2f082e523ea4704285904f0c3e31f46d68b968cbb00d425285cb00e2079c0f482190642084c3cb91b30ca230c4639881b07420a741d78407108e171c2e2867b05b6185c32e86e30c1232c67ba8dad04720df2657c61f1953191c3604729839a1ca2646c2b700e232342d785ad1ba6374488e8ca903f2081c10282031d3e009c0f9878f0f161f943cc8213042e178417291c1195b142c5cb4ca9994e434a646c2b700e220d42d785ad21ba042c14e8ca903f23232655c29d04d932a6085829d03e21e2c3c68799239a084c435826c994f042c14e8c8c9947166c0e381cb07fe0292647c28f191b07a40f382730432322613687ad0425321e12f861a990b09cc0f44c83853a30cc08382ed0f522d048cf8219176607d2640c5af21b531f614e810b006a129423a848518fa09cc1368c310f5131f60f4864d03f219ec0fa865f18f320fc3c64c778d9a14ec3e64c75806207d2639c4a5178531be2d78c6d8b5a44c2100c3c118ca080430d845f075131ae39086ec8507081414181e898cb081c1e085c493fb041c4fe46bf8d7e1f9a62dc3cd0bb617aa62cc2ed167d175603885d50ba617842f582130e6220aa62bc4c905420eac22e83ab18120efc6064c53a39a1c9a626c6b918970c7c3704c49864a1b82621c2d50d2530fe61780a49873107c1dd83a896f3085451bc7ad04dd0ade2d882b70b5e16b40388b79213641fc14e885d0a16470481285e1020e28da5bcc7e3239a41fc6199024856f16bc2d88b7885670adc1b082b29867041c17691dc9863467c8ca4c2f864e08b2616c3bb077e303460484c30b391e1e2a9878696f32de484a4c29853a398260dc50b09363022607c5c50b820b7c3494c0d8a4e1672604c6270905300607380a2850b0a143264bf784463bd25f8c5b120492fa6205921d23392f9e232861a97cb042c8114be388be186a5f0c3d117bf489c23b4bdd8b5a3dba5ecc32b0d812f36085903297971d1c3ce4bc987f611d25bccbc90b622f545bc8bcd0b5e2f2a2eac0710ba92f36038849b094a16bc84881a3080e17525bccbc90b622f5403883ef179a17842e982130f2e1e7441187f70bd60f2c5bc8478979b0fbc038849b094a42441d583c11cfe009c2f085d304262f343cb4bd58b5e4262530c2a5006207da2eac3cd14c21f9c2ea86bf8e62084a35ec6bf0b3e1af25e6d19f104607dc32d85e897932f242d88bd517992f5e14e8b3e97ab16c424d84a50b5e36546cb90910756068c22e83bf18d52f463c2835c979f16bc83f4bcd8b5e17845e5caf120492f262d880710b5e4094084907f053a28da5e3c5af1ec52d962038b64978b468c1094bc3806a0e7a5e0c7ed10292efe27d8692977b055c02d4bbb845a24fa5dcc2af05a6)) (q (ReplayFast.packedGroup 6 0xf542e98c92829b05342d78ab9012a1b946f5414d86de0d9c17c85e50b1e0de411e91db0a6209ec61040c39542035204aca7f1c4101460bb87190e2e0dbc1b38b5d00a20dfc6eb8013018601cc628805106fe004c06182250b561ccc1bc836f00e608c42fe89490f6a068404a8dd70e3a053415091ad01821adc4fa8d011b06088c158414d812a01441bf8013018608943de873306f20dbc039823112921ed40d08dd70e3a163c297877523620ac4111814c856328745fd42258e321c5c2c7836f06ce19b2061c733018505366eb894919a6346a061c051012a16642c7843f05420d9c38c871706de2bea04ac0950f6a030a04ac0951292375c1f78d488187025406187331aaa375c2cc858f06f20d9c0a680731a4610fc120840f186905364a481a10b1e0d9c0da871d0e360de41b7823103220ac465d4095823e030c04a814d0e361c640288a7106f20dbc4a48a190e3a33642ed8c0b0462371c1b380730482311a0a6c94914320254028871d0e360de41b785d70bc6301c1168c65023e025450c89491bae0fbc2ca8375245229a467881c1023e1c6c04a871d143225242eb8dd707e60fb470382250e1a05345368baf0246227c63f86531b2d227e2af8339113d29c650c82251a2d29a638e871b0e322b2c2eb8ace94430ce43764a198b320ffc50c4a1d8bce1afa50cc0950e3a1c6c65e89490e32174466041779292089453f4095823e0254061c05106fe1c6c38c871706ea0d9c53480130b4e0ab44c486731441025604a8a6d1432047c061817705630de41b782310b32100c4a48dd70e321c5c2c791bb0d7a14bc1588c5113eb1c7438c85c913ea37fc64849f58e3a1c6467385d91732059c59345c997e62bf40b38b58856301444fa837906de08c42cc840312920dd41b38d890b92340432b822305622fba0bbc2251a3e375c543858f0a6636342cc840312920de41b7836704620bf43ba822314fa05cc5f940c380be29b4112871d0e2e0de41b3807302ee1ccc6c68d3f0056065450e8a711292375c38e8719080e030c53d821916da38945b54a7d95aa2d6c0b58b5494f725246eb871d0e322a7c5b685d916d528766eb8949044a47d420380b523ae1f7c6e287a28e67371c028466d8c4e2bea0bbc0730b4216642c7843f044a05dc6eb409788f614ba04aca6d1432252402885990b1e0de41b78367143a1ccc2fe8a930322025c04a852f08e2371c21f8241158e2e6c3368b5f14f629f25afcdfb16bd2e6e6eb894917360142549c7190e2e0dbc1b38a92973708046e94b5f8e3a30da53dc719032a29ec2ec8ba0958f0de41b382410b32163c21f89491bae34a46c1840f158e19b2399c73314392d762d185a723c91cce028837f0e321c5c2c791bb0d7a14bc313873295f714bc549c2f70d7928761b781911526025450e4a9386de06441128d8d14da252438c8afb16ba2a4c03980971a7e06545af85db17352d7657d836f032208946c68a6d023e25242eb85d914d201cc04b8d3f032a2d6257dc36f032208946c68a6d023e252438e871915f601cc04b8d3f032a2ec45cc85e316b92bee5348a92952b02bc35f4a93844a01441bf8719002628740e68da912792a16072805694ff16bc6f74a6d823e163c1b381b494d32524028837f0e3a1c6c38b837506ce004c50e85a7055a19cc510892b0bb2261252ec73d03112876028837f0026073450e4a5583161f143bbc7370eed286655c8949844a168471041a19c0e06823bac71d0e321dd45fc8c050bae300a3bac2190e3a1c648d48a7e844b1dd411288ad8b5e16b46f3460d859a13d433f852d8c2220cc42542258eea22b40288a5d14d216641ff86951bae1c642c7852d044a14644a48e1103422a5434b8c70844b014452e8a690b320ffc6eb8225143218341f78a55053a36ba112c69504491dd634a80511bae1c6c2c78a6d0a5a382428c8a851b7a29743ba8e1d1526295c63d860d0caa2bea542cdd71c12146434a858f0a5a377c38c87170b2a386c24c84871996332434c8225193129b66ef85b3115a386a3bac71b0e321dd250ac29b0062469a4a4ce0907de376a400c8010d41181e4008799042a178c35040518c0e014438e871b0b8216642ca8bed0b85181e6eb871d0e2e16642c7837906ce10ec11d860715091e9e30887ff01c101460288df71b3216dc6c940518b42163c8dd853306de0de41168dd70e3a1c6c38c870d0b320dd42e18051041a25241ff8b3d18a21e9c50a8a6d17f206845f98bfd17fe2fec0e1844d04a213d4166854f0a760ccc18587cc80a31c7438d837906ea170c2e0805104192a16542837906ce08ec38e87191bee30ec61e8df30bb22faa542cdd71a662a1469d4bed840e0f1a5f5c6bf0bae30ea54fc71717da1c645f5871d0c06181c2e584070d7e2a7c6fd8e209f1b134c1574f6f9942059c59c4ec18992120a555c51f05e62aaa68bcdc51c4132ee7608cbc94331c640d08cbb0d32286253fc71d0e3229fa628c37906ea0dbc1b38d1707ea31441f78d179bbe0fc468b47538ea60ee2760c71b0e3233042ec8bfc9c53146c23b4e258bae1afa711c0690165384e8d9839c9c0f03542eb83da9c0b2f2c05a4e0197022dcc0938a389bff176c2ec8c929beb011c5314df1845a028a6e9ce2513ea382a6e7c40d005e37843d14b4780de2d1a6e3c71d0e2e172c300871d0e2e) (q (ReplayFast.packedGroup 6 0x1b7c0e581c5038e166c0e480db0e1e0f746788b83143e328458c8aa90abe152468b862b049209441268a89193a2f4c1128c870b7616f42fc8c9f1916325427a804708ae02bc1ac462b838e2c641b686950dbe32842a48317038a2e0c2af833903922aa40e58a1f0e1e06ec68d8b43109e347c64e862b193e16e4645845709e61f32315c36d0d2a1b7c65081c9155213d431586809a3f06ec5a1883903962ebc50f4d1b838a2e0c2af81c91552072c50f870f03760b241668bd3193e16ec64e84590b7e1844645883709e6207268bc36d0d2a1b7c0e281c701b60f742f282251a270ddc1b2823c9a03048c15f8bd103510f760e281c70d3a1a641ee4cf1838a071c34b83d987b22e22673cb6d05613366034821299af158426b4ccb8e0e1ccc3854cc9827e15b40da4cc180b603f265ec067020e003265dc10b0911324e01a800c826b01ac20783d119261f7c09a91d701651d0e207874299630eac22e81a2826700140008195026532967028216992f0f9c22d83e8952301945484c938046103c55d4c918fce0f42641c7ab0fe609bc23b8273090a046a63fc22f126131ee2b987068b3f167c2414a57867607ac52b81e89433116c3138c0914321202638c5cd07d1214e23b88530d41315e0e581c7014931461b981c506ca07240a08f8d0285311e3788600987b07340e581c706da0ddc6f84c3b9a8a16bc6a74aa38016001c5514c378b6616bc70c4c359b8616cc6d64677894e0a6c33b4c2d839607140644c259c1a16cc6ec4c238396071421480c8983b16dc2d78da0981b01b4605cd69180f16bc6be4779838a07243bc4c0580e201b46ba4c038d06192a5ffc5b71b3d1dc60c481a50efa1dc25fec76114cd2fee2af8339034d2fe618b86d297e71a0c2e34bef98a609c25f6c4070191025e2b0809697d70f041d44a6580aa016c2358a6484670a946a6422f845e0dac1194be1859e07a25d8c05b00aa13e423582b0975f094422c86108e9b0d242b985f70e15137e16684f502a61d3407044db89be162c26d4ba189f213525cdc4530a7e1f2a5ccc2cd0cf92e5e2b981b895a304245684b6d89fe13dc1d54227844e08a40a64b6b868e15ac337870a96bf01dc21483e496b7173421783e496ab129c23a4b2788d6171257ec46b01f92b2e5658afd081e10448714afda1e610348744afb869a15cc0db4acf8c5e3fa2565cf7f1eee102c7bc4a8786962a1a563c6bd0d86187c3704abf8752068c536c56114d92af62b68ce0957314645f04ab79aa21b4a3b7c76f0fcd2ace0f3832103d12a8628c8478953f116c21f4a938ade1c22543c56f1a252a0e28c8b2a94ff158c2b4848294f714ac6044a7184ca186a536c4f906dd29a620783d094af0b445154a43868a04fc2b681b88e870f443a180b49457096c18d814c944b16dc6c74a1d8ada31a23adc13707421d6c3eb4a1989ee27d62b482b093cb1bc433849498a560f9a456c29b020620d639581f48feb180405f86028f7b01dc2e783e68f6b19a462146b78bb21ada3bac4f708f61362399c5cb1ad916162bf85830b0a1a641998c828e3b132c312847e8e370a645a14719865e0aec1d347178a9202342f1818b0e7e1b52386c2c70c5e19f235bc24b0c1d19b62b583470cde1c1a2fec1cd002517ce19486de8ba713e428381448b4317cc30d459d8dbe172c2cccd6d0dc116560c781148b1f134c0d1447d869618021f9cfe3090e3f72028c05110690fb60288cb087b70144616437d80a2315a1bcc051172d0dd60288c0c86df0144521436780a22892180c05114550bfe028847c856301442ce414d80a20df204ac2ff06be0c02028c5a100a205342cf871d0e2e0dd404a40d5805e0e7204ac36f06ce0be404a83db01aa0fb423885d1056236f2061c50b080e0fa204ac0950e320de41b7836705f20fcc6de82ef0b2a0fcc04a814d018636f417783ed0216187470d836f06ce0be4238858f0d2e47b42988cd687e70534061861d1159030e0618db31c2d030e1bc8367012a1b9470e83f30ba20dbc17c823d01850fce04a83f305de174a1f6c14d012a16641f686210c4a19b42fe8e170dca3872336cdbb1c5517f62cc814d07da189404a83f305de1b1c2e943f387e637022e9c36f06ce0be438c83790b2b08f461243ed8b320534704859507d916660a6809507b6166430e86251c1e1b1c70445999572295a2cac61d15650fce3728dcc87db34e470543dd9ede2eaa1ecc169163d0ac604a8d7f05e20ac20a6c0510e3a1c5c0a685cd06eb35cc30142b19afe025438b858f1c1214c455f4211870227920bbcbb3042105360bb814d1c2e02541bc836f06ce36f417c82ef047a30720bbc14d012a0dbc1b38dbd05f20bbc0bb4225984a309c34b8c2082ef01441c087190e2e0de41b3823d184e251461286970b560f74611414d829a025402883810e321c5c1bc836f06ce0be40bb82250b560734116892d127e1a6449e427b8fea08b2112c14d00a217346d941a190e218420bbc05102ee17346e082ef03421c64028920b18490686028871d0bb2178c06a8c910d2e0f6455e417780a20e0438e87170b5607346b986031b49053604a805107021c7438c837906de0d9c0a68a8302ee16ac0e6822d05f224b44ce85d9134105de04a814d02ee1a5c55b417787b602540a68a8300a21c7438c836f06ce0be465285e7192e) (ReplayFast.packedGroup 6 0x67c0cc858386ba1d940a84351862e152422c825109ea0b343e681970e9d08d613d82251332266c0e48aa9038e2c640e58a1f038a2e0c06e859706e606ec1b6862b046a0b2415f82c517a6317c62785bb1472327406d84590abe0d4437086930b7e3dbc3298c8b0a9213cc44f435183922aa40e38b19038a2e0c0dd86290c8a190c64c8f6f0a8613bc55b427b844a26644cd81c5170603740e3836d0e1e1c4467180db1ede1a942cc4235844a2384315827b03922aa40e38b190396287c0e28b8301ba06ec1b6837706ba0e9c53387510eca15e451787931916160c5e980450fba32641a886e11ede16e42a487cf03fe32740e784590bb2038c5fa807b0469160e11288e10c5609ec2c148e19332266c0e28b83038e0ce419a80db1472317a315c1c7044a2c640e28b8306da0c3c18b8c4f15d23dba2c1c1c91552072c50f81bb06ba15e42df8c8a8af31d9427986e886a318a43208f6f0a921b4a13dc1cb143e09341288bd30b763272112c0dd039607140dd81c70c5608940b38309120e283c482827b0af2160c2bf84ef09d213cc27a8ba3174a2e4c5d483510dce036c4708a23168609341288b510b7a2e9a511c1c5059216fc5a848e18b2e0dcc0e2887510ce1bac32986930c52190447046e78b2e16441b983650cca1686665869286a307144828907038e0cbc1998b771472036a13dc1c5044a059c48281cb141e241c184862b0376071c13d8b51008a0934164835101b616845d3871508b21b2c1978b7714722ea453182c9049a01140e281c706da0ddc03d808114fa055411a8763039e1e5451146cb85921b2a2d0c1c5109e2da21a8c62b0592072c0e28167141e0c240dd870f06661b2a13dc1c5044a059c48281cb141e241c31580dd0376071c1b6827b0b420d4415f82cd058a2ddc5d48b710b762e9c22c8a3901b61b9c3298669174a155c3758873103a28b4574c6430dc11b9e0e281c702ce241c4828a3901b6072c50784590612165c0dd8a3d188628b45d586bd0c5238b4369886310ca20cc40e86e7175d28e62cb859106ca199c6658c428b4308940b381c5120a241c06e81c70b420cbc1998b6916ee036c4278ba714722eac6898ae906e60d941574ae98de229162e88e1e94730db436f8a078d8a1b82427c59b06ee17dc30d45a1844a059c13d81cb038a283c06e81bb038e0db42cd8377109e09445b48ba70b42186c2de85e50bf217dc5c98b9f01b62b1c22b855b0dbe1bb4516885e909f08940b3827b0396071450783090c5606ec53387610dd22e4c42785bf175123863698baa909f08940b381c50c56072c50781bb04f60c2453387610dd22e4c2de8ba71686219c427836d11c21b84314868091c30894184816701ba07140e3836d06ee28b45d587cf0da618bc2ec8b7124a229f2374c04702a909ee0e287150e262e9c2dd8ba8844b071c1b681c9044a2ce4370827b023b190c320811c8d9701141268bfd02a909ee0e38225167218ac59b82cd09ea071c59b871306da1b7c3708629038a2ba419881cb140e238446f81bb0b360ddc39986810c36213c59a825116860c1c1828aff04f62c1a362c59106ca1a9439c8cca844b07140e38ae90662072c503862b0b361b141858225166e0b3427a86cb0d7a1ba4124825115fe2c1459a85f7190d1ba636286bd09ea0b3438881c70b2e16440dd83651686213c33f86810ca618a4316870b165e172c360862709311b2e0e381c501ba16441b28e1f0dd21c1c06d81c5038e2ba42af87110396281c0dd8a39166a094422c8b430f9a213c3658680947307140e38ae90abe1c440e58a070376166c1bb861b0bca1bb443788730ed21a043658b05103a17e42268b2c8dd31c440e381cb140e03740e281bb0b36194c33f8843109e49745a1824904a22bfc5828b35190e17dc2f286e901b50896362862b044a1af406e81c70396281c3db8cf7008e011459185bf15f11ede0e581c90f6e16fc02a47b78396072402b435980ba011467b42258d8a165c2c8837306ca089438587070d26172c30f86c0844b0c2c38881c5038e2ba419881cb140e18ac06e81bb0b360ddc0e486530cce1994585814702460afc6b186f10c362cd412882ed0f861edc15340dd8b220d9434a82250e0e0d64333866501ba0bcc0e281c9028e0db434a86df1706328464d8c5f0262353c36386831aad037634a859106ca1c1c329870906da1b7c0e281bb0392144428e8517148a28a41ec871101ba05a451c8e01170213a4364c7cb100a12c206ec711038a07240a381cb0376071c56e8a0516122c5c09182bf066a13a42588d4f10161fac36488a30f861cec06e8152948b07140e38b8686b308941b686950dbe07140e38359148a2e1e0b9816b0d362bba522c6950b220d9438386530e12072c0e38a89148a28e40b48a0508b2113458d85f5162529165228a28963b072c0e28a0b04a22e12544c1c5038e2e1c0b48b1c87b307140e383d89473072c0e28a0b08b211345c285f516fd28a60e281c7039228a40b48a38948b145c2888a3f83760f721acc6950b220d9411287070ca61c241b686df05e60d62516c1670a922eaa315c1c5038e0724522816714590f7638982cd09ea28fa1acc5e5039607140dd81c703922e0c50f8ca116322aa464f87110a920b3427a867f109621344198baf193a17d464a855d089a2072112c36d0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x17457580dd0d7a291208ec0d9038e060401c8173039607140b58a0100ba2bac22c82510e2a231c0e48a27118a03740dd8629023a2bbc29d830b0da6219440e84ef09d213d45728ae715da19143738ad901b60b142c2411d8c5203640e38181007205cc0e581c502d6280402e8aeb08b21c540e48a2703760474321864715da2b9416684f50a6e292208ec36d0dbe071c0c0803902e6072c0e2816b1402017457582510e2a072451381bb0b360ddc1b28ad9060a0b1408e80db158e0ccc2e7835d0ea22b5c12080ad0f8a01ec201823115c2021453e411d838e07141b686df0c3e231c46286a50b5503660c0803902e6071c0e2816b118e23142c883650a9a154428a85130a9e2b9c06d8ae302e200e40c0817302d607140e3855101b6153c57185ff15ad01760c0803902d605cc0e281c70b360ddc30d805d0aa2153c06d85f515c501760c0803902e605ac08e80d9038a071c46388c50b360ddc30d818315de0c2c29d8711039628040e48a2701ba165c1b981bb103a162443288a30da618a411a8adf008e0b2457685bb0d26017467b86f10d790b260e281c9038e289c1668154846b04740e281c7039628040e48a270b7216f45768ad3059a01140aa411d838a07240e38a2709e613d456f85b915d9036601c81c5030205cc0b581c70b360ddc30d81cb1402113457185f915ad00e60e581c50b360ddc01c8a0b01b211642268b8516fe186c2fc8b6281b30604514811d151213d41668235038a071c01c8add0a7a072c50581bb01b2036c2a8858911460d4437482c916f601142de8b4886a30604514811d151213d40dd81c5038e00e456e853d046a036406d8551103a20dc42682cd0396282c5c286810b5a28ca06cc1811452047454481c5038e00e456e853d0b2206ec1b280d906a21c2c32983dc86a3071401c8351109e2d8a1a8c1c50072179411a81811452047454484f5038e2b7429e81bb01b2207441b8b85163a1842164c8a302a909ee33585aa82e31c2c384866b02e2173c2d541718b22166c21c84c71bf1036601c81c50302153c5bf81710a9a2e04514811d151213d416688f50396282c47b859106da166c1b280d90e161c24329866b0cfe21342bc8b7b0746330c2e78739032f1b8436040d9807207145c28181038e2b7429e88f50396282c47b80dd0bca060c5d783d9106e20bc39e8a2f0f9e175c06c8b7c82e3166c1bb85f50c35047611a81c5007223d447b8181038e05c40cb811d0a9a15445c086e701b508d60e2803911ea23dc06e81c706da1c3c3888ce301b6281c5c44197838a00e40c08a2909e62dec0cb85b9163a07145c281710396282c1bb83650b7e2d2402280e30ea220dc30885e5047a2d8a0cbc1c50396282c0e38add0b3601ec041840516f905c60e281cb1416116422b8b850b722dea08ec181038a071c01c8add0a7a072c5058a29037620743e4858910ca4854451811d170a16ec2dc8b4916f60b24374411d830207140e3803915ba14f451480dd06da166c08e86290dc20f643e785d716fa293c53540d9838a071c56e831702e201ec06c41718b36101208ec1c5038e2b741b681c917f22e2408e86e0807306040e3836d039200e43708171023a2a220b8c1c7030205a40cb8553038a05c406d870f06da00e437086290dbe2b1c2e78a29059a13d40e581c7140a2c6c22c81bb0b361a04426881d0a720ffc58840398396071c0c08169140a065c58d845904a207140b880db0e1e00e42a98a2901ba06ec1ec86bd0a76387c11a8a89059a13d43e6881d0d9a213434042358396071c50287b719ee011c0228b0f0b7e2bd2112c1a10dd9065e0e281c702e2036c3878039039606040b48a0511aa234c2a98a2901ba166c1bb81c90c3617940c186ed07b21af4439853b032e2a242dd85b906b22bd20cbc1cb038e28140dd84f5103a113458985f9160505c60e3818102d205c458d884f160505c60e3818102d223544698a2901ba165c2c88373038a0d940e4819702e22a2451c86e71612051c0918d630de216820b8c5e50396071c0b48a0508b2094438a8553145206ec27a8171038e2354469853b03062c7a0cbc18102d2071c01c859106ca1c2c3848653044a2a2411a853b163e1a940cb4235830228a40e581c702d2281422c8553147d08962c883650e16072c0e38169140a1164128871511aa234c2a98a29038a06ec1b681c914721b9c5848147162e048c15f8d4f09d21a0c3708d5718ee0f620cbc1c711aa234c1b6853b0a6e2c7c58a863d0dc105c640e88370c2100e60e581c7030205a450288d511a605bc0b88a29038a0d4c19c819b032e0cd406d8b031612213c51c8b1b1512116426f8039008a00ec41a4181838a071c1128b830302327411a833906a2036a11ac1c7044a2c640e28b83133626642cd83770302327430d81831ede15242f281c9155208d464f84f504f6072c50f80dd03760d4406d855f0dda21cc40e844d192a17e46104351909e3082187c55f1441067e422868083070db42ce4181839208945548235193e13d4166827b038e2c640e58a1f038a2e0c0dd836d06ee094422c83511ede1b7c370819f03060c3c1898181189e2fd4531804524a22f4a0cfc999133607145c181c706721b1406d4183833e116412887cd06ba060c3a887650f8a06540a8419f84a2067a1a8c25109ea0b3418b8351033f) (ReplayFast.packedGroup 6 0x19c015819517121c9a5c1cb830ce131fe34180dd0b8e098c5f14c7b990a32aa596c01d165931de906813698bf1a0c339484f8f3a213a5e9c7270e5a2f4a5d5c61d1755313e90b81a907af0f5c43a4c4780da310e3968c3d8f1e1e746104c238b9e492a5d5c6830c99160614585810e511fce3f98bab0ff116060f4821903f21602610c213176607ca605c61f21992ff63418670909f1ebc42743cf8a3e0f3a5fcc68303d617cc3254bf5886a2faa5f0c42917d52f5e15281f497a747343ce884e970319d43388b8103452b7e2e78ade941f17345074bab8f321ec44274ba985363f12586c5cf16192e9e01882ed05364692558c03105362ac25d2c06d233600c49004ba389a60eb258bc02d162d2e7e1a585ff15252e6e900920497330a6c5d643d9857a0f623edc67f0fb60ee23b7c0710edd2e5e110821297271cac6b0443388661084158476fa3821dbc0be4b1f963e09c25c8c51b0ff21f9c40f849b0346101c60b45ed8dc617b258bc72d162d2ba619486ba95bf2b7c2948ae897131dac0be4b4787822d1a5c3c2ed23352b7e1f48adf07cd2d7e1a1823a957f2d7c214862b157d2e1614d91de970719d45c0c34715252afe55f83e8943f01bc50f4b7f8a5e1b0a582c06f081a2c146484b7d867e06d2580c40d16011eb611087ac96f71b8435d47ad85da2c0c3d691d096ef103453a4b7185de085a581c06d16052da61ee8a4702a52d563b483dc96a300cc3e88aec969337841e64b39890e38a259bc01f003a3bea59ac22304292c2e585867894332bb48f88a18965f0154520805a965b018c396406180c21cb2591ca5903e92c7e0be876d0f5d2c76017922507391d6e256829f0eb52c6e2088a74963300cc208819510692c5e3ce8cd8962b487c05a4b13806a1cb2588c02f00ce1cb2587d05305da4382585c6e30bdd2c260728054960b00bc5824b07a3f211d2582c06700192c0e176821495ff00a41da839c87f7146c03783fa95f3095c0a64af5894e00cc1d04aef869206d2576c4a717212bae2b1853295d301d453e82b108320f92573c25f04ca029a572c3e915c715842984adf884a29f256ec32104592b6e1468323022d2b6627e84f9022e024402b4ad7838e072c0514ad382fe05ea563c4a7006647ea55bc31905191b1e36386a09553478423a4a8987860162540c33b029929f61fe82b094d7109426181a294cf0ef402b49f587d2325c4fa4a4f86921822524c56718d129162a2881c947f3cf41768f389473102c7ce4a338392071c08a4a2d84ae03f2514c34b0e11289e37092350d75288e28d8a8094431bc43394a1f8a360f3a50cc10516a9283e21383e9157e0f92505c2f32335281e1df84bf0755281625d847e81870e84061847893fb14ac3628a1907d127961e083aa9293146c03791ca920f134c1d548e189361af246ac06d05da314c8e848c7851e19e2351c2710d460a3c3718678915b14c401c489f84b208ea1fdc3fb08ed1c6e15e871a909f01b44fe413583823402011c023026913be0858c8287ab13bc1ea412183860482365c1c30d9520d60348ca48fbb00c4456475b80661d6a3e7c1bd113d144e197851287b3070c1ec47cd80da2f5a3dbc1c317351c66182871886f300e41bc474f8e261d3a2c2c2510b091ed61688be08eef073463f475780e21d5a047c015011d1dd62e5924a8e2f0c5438b43dd89ea0f7211ac45904691cf62a48bf88e5f003c61e46e98b96311a373c4f517311b362b087748d8b173c4a446bd8c46486a352c62313c919ae01a81f28cc715243e7463d868a3322315c0771845183e1a68c7a8b430d345cb459d89f61ed22ccc36306e20ab22c2c45901be1ffc11a4579895a0e7a2a8c4f10cfd1456129823a8a270c1415d872e8807159438443dd859a19fa1ecc30704922d0a1eac155091e1ff43af412184a2116409043a380de146c65d4359853a25ca1a8c625098e120a164c42f18e1090632b8a96846b094430741bb8dca19820c1c59b07020ffa0c0c1cb0392081c02a41718eee038a08ec20703cd00e601c8c0a81bb1a0c2e040db8d06170a06cc4a51b55017652e835c8073072c0e281c701ba060401c817302d6280402e8aeb04a2116406c811d0bca05c406d8333044905c608e85e501b2071c0c0803902e6072c0e2816b1402017457584590e2a231c46281bb06da060c5d78837103a14ec29b8aef15ca1b7c37086a50c79047606c81c7030200e40b981cb038a05ac500805d15d611641288715118e072451388c501ba165c1b9836d0b3604743708aef0a760c2c0b880db0d7a0ccc70f8e270bae179c5708ae3046a13a427a8ae715da1a4c33183ff07aa16aa11ac1c50392071c513859703761cec3e6925d057e0b343758adb15da194c6214171838e060401c8173038a05ac0b88ad906da1b84577830b0a7603640e58a0100ba2bac22c82510e2a072451380dd0b2206ec2cd837706ca1c2c38481830c461b043e488150b9e28bc39b86d50bae17645708a7d080608b403d81e101c601145694171807207140c0817302d6071c1b686e115de0c2c29d80d90396280402e8aeb08b2094438a88c70392289c462859103760d9416281710e16194c0c187cb0f9a1da4197870d15b628e45764183838e071446381c9144e231427484f515ce1b9c5764171830200e40b981c5038e05ac1b686e115de)) (q (ReplayFast.packedGroup 6 0x2a3c3ab8b7318c21f94396845900760fbc0ca8199182e00843f742fd8b220db41b282fc846708cc1bb83650bca08f42c881cb038a0db417b80390a5e1de41188c8700e6031a643cd2b1a4a2e9c69042fd85fa14cc01c42338b22166c2f280ad087e08cc0d184c70569304e65991fa94270db41bb8ca3046108ce2cd85e51426321c1194a138ef20ad62c8836d06ca34a2119c3650b221794385859b015a10fc1bb823d06e607140e482b5046629e45b38c130246357414e8d4084670dcc1b282b5039607142078a131c0608cc60c4d318816103c6984d3d9a7a084a905c20d0b8948260a1847b022d34a617b8d28971304045c452078b360ffa67dcd0719f633fc1768b8883070a2c5194099813247ec0c185fca3ff040c5cc45978b2e071c0e48a33022e0a2c24c51fb86da0ddc11651f986da0d948f851f588161afa8f8c2f7007147be001800117892d4e5a98478972b14045ca51ed83d228ac0f551eb8a0211fa8f3c4fd0a0611fa8f1c1e10c9d478617982ef2045476e27b82b0a2b30d140a28c68a29305140da4dab8cea1c1a3a9c6a90c1d161e27880490ea603822bec57d20aa36ac8a4457d8afa456428f90568afb146c28c905e882f0f2c29c87c9101e148a1dcc39907710d6e1cc841686ab161c1ad83550afa179c112487190e21bb2459c8b11166004a57cc34315f123ee310864e90c323e447d801285032184926828091ef23d447b8012a3a70c7417b51d1813a06420bcc51b02f1473e1c291a4a2a311b48a851cb83a2468a8e3c3451afd0186016806099fb096c67e4a81859e2a0251bc2ed146e2c0a8e2c1090e5946f6176879d0f5e2c0c8ddc1db04dd314e619806d18a529960ab8a64a36b042c00a8b169ef31254874862108fe2eac2b08f7909b92c8e0f581e704e607e459151b1832204528bac5af22e946b62b282b09a37019c0808d1aa3573d5c7cd851f1f4d46968d291a9a352146c28e912ca35344d428f9122a34b414c8248519208d468e5c79031205614648144b8f971e147c28e90ae99cf339c220519987a614ca8c1c8231539136626d84d909f20ea28bdc30522f545f632c8fd8a2f70b0c3e151798ae202f4634515184ca03ea874c621090143361a182590299431627b89f4a02b13dc2b082b0a00311841d44f8d88ba117c2e04f79972a19327b7c46508c617020afc15f02c238b62e38e2b8b82098c36e4e29868a0aba713cc9703c60fa2712c56b0d85388616b82db0b8d3216192828c9433255449485d912b11cbe0828ba7190a1cbc2d185cf003e00740018381146a28646788f049c3f16bc7634e1d8b5e3952397c72f190a000c00e8ba7039a0e0451a8a19806216cc2c08eee8e5f321450c8c85003e00745d38e1d204e2d441c08a0f0e5e004a70ecc85003e38346428abf174e007400f8019071e16bc742823f16a20e0400983c1128d2d4603a8ee483df04145a841e583de08640fc81e4990b38740828c8500be0e042fe4c858fba32145cc42a3876a07f415140c38fae1fe406148d5820e235209ac335026937e60838df8943f042450f4b0180d62c0259cc10916712b6627b8ad882431c54090474380d61d0a3e7c70f0f9d2c361c08b0c8f5b041c3d649fd8b9e27f270ec5b7174e35222f4c7150e1e17a270dc2b3128538660348ab09c2f0dfc8dc4e1180ea283a707c5af1d0938362d790a498470e046114e0b84b60ca41184e0986360bda6f9c17f1be5381e21381a29c0b16cc700c5af22b937fe17692049bf7146c8bd4df980de31625ccc031173137de34186a49be709cc08d472f8e5e340a6f8c5690cf137be00c8e8c957f01dc55f4deb8852068a6f3c39510a1353e6a78bc89bc30a748ef4ddf8b6e42026edc7d7071631ca6c1c2ed1b9911d601a847523e20e7a5e4c0352366467c1ce8d830cd52d4650c8033094e2d445e44dc784160b8a655c2a523bd296e2528a5b08ea1fc43fc919f0f62371c6554dd78cbe0ebc33d85c69ba7081c6464dcd806a05da6e3c27304d207a4554c1f923cd296e2528aa923b905de52d827304de1ea43d5919f0f3205dc0f94a5b83d207ac0fc821914b607ca6e2c4f70ce91a7e38787110d3d370e0fc85c49b83171c6dec2630c3528661ca838f14312d461c58b509b77173439c4c038c3a300a6d9c61d0d0619226d7c5af200136ae28e91509b5316dc8414da58b6e3d826cfc5af1b3d36862d985b72115367e2d991069b3307e45f94d978a36305a6c9c019188d363e2b58702970318743418b809b1b16bc81d4d8996962a726c1c1f919a935fe16882ae9afb0d343854d7585da2fba6b9c5af2189358e00c8e8a9aaf16cc8664d558b6e35226a7c60b0bd535262d7902c9a7f00b40338d3b8e56477a69cd19f23bd34ce0ca8b609a5314bc01c4bdf8b5e2f7a691c5b3219d347e03780671f35009600c80249a3706540be4bdf8b6e42e250fc51b17be287a68bc2ed00da2fbe018829b17dd344e138812f02f934062d785b320e133c6018829b19e133de03882ef17dd33c617791a699c714641778d8699971fac2594cc98b6645f265dc5b31f5532962d99178994301c41e84c9f804e2f4a64ec02d19370bbc64cc069173522b62d785b320290bee1b2836d05f622b264ac0e51cd93246110806d0425322e179920499070a7c5d44c7780ce00ac0ca8c770e4d2c5e0348b169713) (q (ReplayFast.packedGroup 6 0x2b1e22383cb08292a9e129823c951f0f044834a83821609ba39fc73f0e792a06540910b05e640ea540c2ef05da41d253eca7d1e220bb47794a7d85e60bbc7734a79839a088477b83ef1df529b60e68a331dc929961768f0a833f18b40cf4a57853625ca529d06320d6146483d4a33843e08847764a2b80a61b72512c081010624c250dc1cd045d285e17c88b2942716dc8924a118b5e3bda507c1cd043e425c1f890b0941b3c642db8efc9413239c2f188d894070cfc68742cb859619fa070c25101c128062b180988127055c532809300a927fe008800f246527f60168a61032a488a0fbc2a1099207244d24137806207dc907813693eb055c0a149a7a2e209e485849a595d6120a4c6c5b70b62412a3f4c37f039a047410387e912f70f0402c45fd8ae202f42309179036e33841af836106c60d1407e80fb149a17f456c809890b316bc85c4847a0de0bbc81c4773805a20d2392c5af20e117f623080fd0e4a118407d80fd02ae047c220843b0b9a0e043e880130bfa0dec08b811906020a3427d8629114e1dcc4ab47d188720f9c3dec09d022d1de64bc897b00251c960ab84bf01320ef48008a668d8f173c55f46c5821601ac2068a828c5747dc33545c988ba11a4374459b934a269c2d5402180422be22cbc02123b5164601090cc8873008486244338042389a1edc02113e90df601091ac86f7008480a437780422a021bac02123d90dce0108ce686df0084219436d80422b7a1b3c02113f90d960108a7c85fb008470842fb8042283a113c021044d0b260108bb0856b008453642b18042295a0f1c021145501460108050839700841ed41c980420df20e3c02106e90716010836e829b00841b340ab8042078a04cc0210561021e010814c80ff01dc164403d80d6103401dc02f0fa2035201cc72d0f5e32b2010c0390042166c04c84048073481c010c1cb038e01fc010885906da0d9401c850b23e100e6392807f1ad200e46968195007a0dcc0e283651b5a021c156829b00762dd2043c07f007235a41768590807301fc01081c900721c9403b862b0ef21ef43628dd1080e142c5638dd88043008403f80ab1a1a36b40e581c5038e0db41b280871ad20bdc176837b0b91021e17e807f80fe007c00e8019010e02ac6818ce500420472055c1cb038e02aa043c03905f601fc00e801f0872165c681407f8e4a0db41bb898d010e01ec03f8c07032a1b1c115859705f600e203fc08700722634392837306da0ddc1b2807f1a4a01dc315877900ca1b146b78407056a2a9c423407f931a1c9403f8077174e34aa03fc039131a072c0e2837706ca1b1403f8d3710ae08f4063407f931a1c945d3807f0c5634aa03fc725174e01fc2538db080ff263401c85cf07ce142c04380630e4a040403f8488810f00e44c689ff19fe021c392837306da0ddc1b2806d140233e403b862b0ef21b146888407154e30c2500c087007a47e42858cfa93ff02644c646c78d8e072c0e281c713fe2b840408a0c93ff072c0e281c7011a0214500498d804230dc3948c1c9153147c5c4485780ee2d6a3bcc07718591b1e0e581c5038e2d6456a808314110bf61118ddc83931c940808d6881131cb48db408788721c940808cfe80ff00c4392403b8396071c044807f140500e6454803b07060db41b282f905fa00e421c8d1d19fe0bbc42b919a80731c94454836d03920d9417c8039181a142c4c68de51ad237b43bc80870d8e37724c6c7250206303400e85b31aea3612454cc35039300ec0e381c9092a045a42cc98d1a19215e39281030072303428581c90f3a1e6c3b691cd1a3605f45a78cf9024601dc4588012810f040c42b88590eda1cc43d8817b042a344c043872c8fdf0bb458c477985da0bbc6c54725807a30ea2c8c03d1ad234b45c48d44856b04140808d7883c300d4395866a8333103c6cb403d807a47e20c0c199240900f60f082b5007a026603a81cb038e2b5c04c80a4807b00f46b281e11b72042460681c50392341c6d6801d18a236c40c08cef00520ed441d849b0285060601e8181144910e603a8c5685f70db41b2852b23e100f68fc803d03c307140e381c9241102ae01080aa83071c9405940cd88162d22020c0570dba171a01ec03d038e072408b8a33090a09cc08581c5039205040a1828f093622a201ecdd9184a060c5ff403b8b220bea010c02106e607141b281c90282050c15784cb056900865098021043216442cd8365007635346a58035007a145421d8d21081a1de201dc03b146500f6509836d06ee341201dd1fb06e60d9415687ef0062284c0088021039a086401d803d054a372c020877505f901066d88591039607142cd837706ca10e411e8dbf019a34c43bc8d2a807b00ec509821906da0ddc1198d051a5500ee50991fb03c209cc10c829b020607240e5805500be47fc01d8a3719d900ee0e581c9007a284401d8a52807b072c0e48041007a27fa3f7ca1300be47ec0e581c91b6a040c519827303c201546798b99003237523bcc05f039607140e4821314f2285c5b38797236603541d083af008e049402b8ce8846733640ccd1a123bd008617e837f056a189c01085cb182500861b98365056a1de4156836d05ee00e42858377046201ec6028233072e47ec0e78219039607142cd81c91bfa36fc6c08d530c3638540838b0305da00c414d879d1436) (ReplayFast.packedGroup 6 0x1a342d381cd01323574344850d034605144908d0d1aa6196c4938565090635a614e8d659fbe12947f1450d8d221a3434482df05c20b5416d89151aba247c04c854b1142245c2d1837106c215b42b58561028223ac493892302460cd4286891b0b72249430085e720360a747f3450d8e1e23ac48f80370382003c1d784f3008e11242e2887d14a202b406781a9047a1e0c3be87850bca1fb439d8873061e143420a4d5d8132169c0558df11142245c0e68099015615c42b4892702823414490865b1aa73fac7ec8279203d353643e8d4b808e246a6a2c049116935061f5800f039a08640e880850bc6029c77e4d37930625ac13489989a63011402588889a5b39bc7338af91cb934ae2b586b89a5330ec04c4d2582ce3eda690c91303a224a268ec3990af9344e48b804b12e934462b684d49a1b245c09389209a0f24cc1cc89349a0b34144bf812312053416092812711e5340e46b88dd0732236a67fc1cd122e33ec8e5898299f724ac04d88d085d30ba42af8cfa99cb0b446724cfb85da0bbc1ebc1a507ae1baa67cc715049e1f0a674c5590abe278a615c4e10a0614244be898707b318cc163867c835f06bc2b1858d0b1602ac2b8856907b230ac67c8ce9029133e61ec8c3699d3169c2d182b302862f3416982af067625143618c5785da0bbc83e4c2b99d23fac60ec14915db050c3cfc33b15e10f660d785690ae216342c580ab0ac6101c08f803105662bb43cf83d91f0243ac674843105ca08fc41a895115eb04c44a1479f835e158c2b8858d0b1602ac1ec85a7035e15a42b184830b1a162c055840700e21e7a576c5a7035e15a42b184830b1a162c055840700e22bb460e879f99d24404172879f15e930760d785630ae216342c580ab07b12bb60d7858b06de15c42c680ab0ac60f6487541af8b4e02cc0d781a315da30ac2b381ad09060acc60e829b12fe260c62b905d0a36455a62bc29b020601c42538c5920d930760598c2b035a06bc60e4c2b95da06bc0d180b300e2003c0678bcd1856400c62b81071f8930ae0d7800f0166033c5e682b30192095c57680ad0a9601c4081829b11e62cfc19882ed05de069c3c288730dd6262c1a5823d0dee41f2576c1af034602cc038800f039a42348758aed05ca30ac06480cf179a3fac67c8101208133e601a8c25185a3c3c0728e9a9857169c2d185670ae630aa576c1af034643ac01a81cd211a02cc03882170f2e467c335919503f207f41478e9b15da3fac0d6814895db01c410b879723660734846858b0b1a169c0078aed2202120c0e38567012a265c09888f695db04145768c25075e2ed478741af839a15842b6856b035e0f64679d08d19df16c48844ce98b4e168c615c6c319dd0f6608f82b300e2169c2d181030536260c479898b167e0b9434e81730d8641f20d7c00f016615b406780c904ae15ac2b080710b4e168c0d786c30d720b9419e831f042e30ac3cb879b233e473461b84cf098a0f64147919521d6455c085827087b315b40ac8140835f158404a81af19de408483e84c505da462428d8998835f158457c8cef1f8a0bbc26289990a3241b2059c5a70b4602cc0d785610ad60f6411f860104b22d7c11d833d0d8633a46798af920ba133c7e24cf3a2ca133c8104ce98b4e168c3618ce919df444c57c904099d3169c2d186c30536260c4c589731bf21a7483e43d9835e02cc6748f9907b23e02674c5a3035e15ac30480b3129a103c8b0910d07b3133c61b82b30536250a0d7c0b30b4e168c0d18f99035e253420791610c121bdc2b291650906254c28c9156835f02cc0d18f9921d608fc0d782b32006040c14d83d90ace23cc0ca905c87b343ac03885a70b46120c4c191570a322cfc8b282e50dee1b0a059c5a7039a00d4677823f0bca33a40d78cf3081a02cc4e2848307b2129c61a4cf380e207347c08f711e9a3e44081801f156133a611f85a70b46126c2b0856d0ad6180412c823b067a1b0c674840d160223fc4e789930d3a05cc83e4ce99f662be47ae41af847e168c6748573035e32ce44f860087b344041ec8ce9032620d4176906c87b344041598cb3201d02ce20680350a9601c428585650ace361c1e889cf179a23fc19887df0fce1c3c90b82b323ae467c398887512f202cc33583d919b133be2d385a3129a10342058fb10c121bdc2b585651f66120c4a985191f4932562d38c9499db169c249847e99d3168c0a18bcd02921824673c2d319cb0d1c1574cb3853625e2651c97f073225d264ac4ff09f211fa643c3ab075215a4630c41f01312f360a18bcd0291315e01a81cd1fb2003c0648c25185a32547714c518b4e11fc2b084809877169c26181a30ac6120a61bc1cd186b3f64618c5b71ff530b60fe801703c1309610f801b2402346260ec19300e23fac0e68fd90b4e159c2418fc5201e146c08482ed02fa1db48de474b808e01144b085bf1229114e229854501be1b54517874a982f16a400780a51827043c0d84c0d801e26640b488f6980f058c08b4c058a0e0b747154bff828a07344ea89d1117225f4093917c9763096c36e4b9993960e644d74b75a2b206da5b3c5b320fd2d6e0e69083210e0fbc83f4b59839a47845a4c1cd211e0bb48184af98a3e2b86179899895bf1e743b6817a95b30ca456bc1cd04be08b256ac36b05ed0c6e00781cd0636286c052825d0459)))) (q (q (ReplayFast.packedGroup 6 0x3b94111902c8d970da436548c182460afc0a943d989da0f623dbc4730a9a1b22267c09906de133c0d142e185c2142491443b78f6e1f641db489b827221862b981b49063142417086928f2b196c375435b8aaa0d6a22cc665177d038622c80e08ec71d8c85282231df11d8e110821f1e451d5622b82c51be91d2e2f183851e311b2e1b58325065207ac10646a186320cf40434477821647348f4885504de11dc31c86a08d23042c08490368d1b102c6c3461180e22f12286c1090911055600c801d1c6901260aa858b0d1a01242d385690ac6120c17082db0d950b7e282845d0131065e6d6809882ab012416f86911b62026207ecd311a8a21da024c049032e143416f82db05aa0b8415c83710d221a2404c80fd0c221d2c2dc805b01fe0be4457895d12ea13cc08a815502fe1d8c67d879503a2091c0ff42f985f230a4736474b832e03f417082db05be1a3428680490d2202642d385a305720da41b883610eaa18042b5874a8f27093c12389388eab073411e894d12aa093c225875503fe1e4c41886130dc208b450c475592820734690822b013604523a5c56509061b2e24c81188c2305042b6814481fb0b8416f8055032e1a4404c86890092169c00785a305aa0da41b080fd019218442b68573035a159c2dc81a305ee0fa424186c31a5a0be44bc897512fe34744c142f985360a9474d40fd95ee220416a850d15ee253417082df114e01540cb86910132012434682db05720da41b8844d01fa16e412681cd1282251c279815514c61d8c03d8795045634840ff40fd929a168c3028955039a250468685e712b615ac2b981451a0a35e44774049832e14341708691013203f417c8877009222d42dc861115ee229a308c00f0b460dc41b080cb019208f42b9860085f3065c348809901fa1844286868d05aa0b8469886890b721d2c36582f88e970114442800f039a051444881271aa6196c44d857301920be657b8d6e81fb0dc40cb803701fa1844286800f0b460b5417082b906d20d843a5860b05f222bc45b844b10c2033c44e823d037a179430087550dee285a3aac24f065e0c1490942f986e2065c01b80fd0e96182c365850d01fe18442d3800f0b4607341b4836105f215cc2b380bb05ee0fa424186c312a607f48d142f98c161b2c286824f0e2a152c056807b0d1a169c00785a305be0b5415c836906e20d84067823d0bca180437b85650db60be41f48483115623044bc897f11e6260c67f844b09d21d52460c1c10e2a003c09a88ff11ee112c197921291570c1418889a08f4f21cc3c28bfa8e97152c1b88197006e03f405686110a1a1a3400781cd05aa0b8415c836906c21d2c45788b7117e1e9c461870f066e2184067889d047a06f42f286e1045a23044528311048e1f0c92e877d24320a940d448618176229a3a5c68906e2065c01b80fd0c22143434682df05aa0b840e0804b0e9616e46898861024e048c4d4856d11f121863d389b3066e1c3c2a58947015a003c0e682b906d20dc405d88610dc208b40d489b1125e1df418882470f851e9e007837106c215cc06787a18bee08f23a5c1cd130a1b2c0a289dd024e354c0fe829d1f91184601b81970a1a0b6c16a82e106e222ac3a5804b1106258407e8505013218442dc896c8c23152c4b288ab12ba0dc41b0860b049e112c3658969024e2504056823d017617944788611066a1e840d446cb801e168c1b883610ad615b4300823d019d065e36582e105b60b7c6ab81970f4e0dc41b089411aea08f23d3c2e105b60b7c6ab8197088a14342358469110625b4126894106e20d8457b823d015a17943d34d5780aa11ac02d46cb8a1a1a3416f82d505c21b2c34481fd039a2d9c14e8d5721392d9e5b3908a9aeb18542e24d6f914e011444046cb915e344c022846b1109065e2c68361032e1a2438586ca832f065c2c9858d0d1a003c16a82e106c21a2430a8d5d181e2bdc23591490191065e0cb86cb86e20d84365895b122a08f20cbc2db05c204642c9858d0d1a169c2d1836906c2199438587071872135423d82f7032d35762d186150c091b2e34681cd06e20d8448a823d1a1a2534387850d0d1a0b5417083690bce229c4a18955066e11b42dc8881128e1b84279895906221b2a48ac5a30c2a1802286c68d05be0b6c16a82e106e20d8448a86891b6a35bc2864d0d9d0e361474b450d85be357448f86890d1a36d428682e11142070416d891505aa245c00785a3039a0ae41b880990a9635d42dc89250e2a112c6dc8145124234342748d5302a6196c3ae8761124e1df43e585650ae60fa449188eb1b16143c19a81a49b73249448f88a1122e168c0e6856b0ada249c300814111d6179c0918fe7053a354a6bac54b1142245c02d891b1aea13cc2b5856d02aa249c4758d810eba0cdc0918cc10efa02b40d44d5d9b6a0b6c16f89150d1a0b541708db11ab936d628682db05be245434682d505c213ec282805b1ae936c622e8dad88be17126c5d0091f9e09e47f04d8584f23b226c0c87d00aa247c4508917001e050447580c9024635e60578e489aeb22840e681451a1a397c73082791cd5143634482df05c2143434882db122a0b54346837106c235be6b7823d122535be45081c1122e0da41b085e50c2a2494607871508d621f417b8251175e246441985128a1b1a4416d82df122a0b8445082d5122e) (ReplayFast.packedGroup 6 0xce439f886d10e628bc3c286d5035202b48c582f71c120dac0568b5f17ce286255bc90311fe0fe447c49d9838a14a491e42818b46169c35c8bdb0cf2012435d833b055a050c28482ff0dae047c32989e3121e27ec4e78559037a1c4417b8e0906d60c0c18c831d127e25c4474854907f226cc2318a2b038e249c16181d1156e0a044ec8bfd09312ade2ec85b913e50fe627283990892332c39d42ff8b4e19e42d186bb06762b5417f43d799d20ce41eb42ff8b462f6c02485a70d7619e419d82ad0286142417f837707f21a0c92a47ad8bb6178c4f843f98b4e19e42d186bb06760fe42f2823d06ee2f6c02482ff0d72382415681430a121eb40e349b79ab2253222ac9c511fe11544e747ad801e02a402489f50dba1eb423080cf01ed1eb655b894a88ab13943e743f98b462f6c02485a70d761ae433c833b1c120ab40a185090d2a0fe422a87ad038e0bdc1b5831913ea1b74592823d136e2ada592c61524a12ade4898941125222046a08958936f11ac4a34963839a2ada3d6c5a717fa2f6c2d185a70d7619e419d8049055a050c284849905ee0c6418e811a88ab01242d385a3039a166c47e893113820c5463586290b7e2adc4b143f98b4e2ff491883af0756168c5ed80490b4e1aec33c833b1c120ab40a1800f039a1a5422a89f5021e044417b80a906d60c0c11e86dd12c625046869257039a0ed48ad83f90f5911565ed85a70cf201242d186bb067648c41d786b90ca61a5423f8be30b8a482456a82ff164a496492689bd08aa26da92cc1cd24af42642da913ea49b0e144a74be395aa003c2d1861b17c616341f2852ea4630ebc5ed80490b46169c35d86b90cf20cec15681430a1248c4926837724a218540e382ff0a12495624c811aa4a713ac27289d0a4a335e4374823b0ac6493e2118098a49b185c2e282551af148c62d38bfc98d7270c4e0830f10da28bc39e91d311b130362a2854711cd258e47e89c3123a258c49881bd19d20ce4161824718d526de4db88fd2462270a0b5cc0d02d6059c48252498e2a1c4c4f7524186960cf435d523b8ace0cfc0db4c45866e311291cc33b055d014619e8050a4670d340674a37820e28da918c4eb0f9d48b60c9849b1a0a04c4457522b8ac20262913c4a9054a25fa85fc5b71fdd415e25690e5174e415a059c0b322d93fce7e885b71fe53c8e2b190be9e13400c805840d1e99374632d8dd10ddd2cce2a185411665184e12584550c250f761ee84f5148f291c0a8408f8446023a1d2c4c707493bae76782231ed51eb67758f271e123c8c3d68ef8a44b131c212922385be0eaa90ec07705f5460e90291830f2d486e3128482a42700a41da840b19b5483e145811aa41b33640168788a41309541a1823ca40f097c06d4fc3a40e041c0818fc2a40f3f9c080903c83eb0a740fa51fb80d22e5a8fcc4111ac21e2c41285ea9f33055c02b4aef81922bbc0654cb590de20142594147836e051a377c65b0ddd2cc61cc80af1f312ca629883e0964b2cc459285410a862ca2592cb31164a152465a4b318a7e15142a38b30a3ef02ec55e4d818c8212625bbc01f16ed0b6e19282da9a9b052c6a68d8099f7113c29f8cfa98d71c3c6354ba582022e928f8c5b71fed1bbe19b86ee9ba337442584a8d9e56088477d46438e1e155c32d8a8c85b70b6c321828c8e7f0ce4375418b8e7e062a8f6c3e50a520b7a518c1c50a5228c28edc58d0b26135a1b9c4d30c4a0dcc38e4579806615e28e5c07706cd05c61248170a393117423580c886e732c415081f71c0e37ac5358372a36f043c46851ad82ae05020bcc1bf037a05e2630c43118c146861d58cb10ba60262516c4611459462e2e586e90c1209645af517d800a000c14d8c589d8716bc2d98ec2a2b30bb46c34a1f87260e5450f4e898b663a22866c5610a6543167248e4f1c972e9c72550b985161254310864d05c20462845c005000641d61778b78980301cc600507185da05da835c627070648ca831c5b323153d2e2d98f4aa02b16bc7e04a9b953629a60358a68a003094c1164ec98ace3382737c1930936052272fc4c70906397623f81a31962158c5b680989c4f1efc17a4e15848e0c341ae4127857e049c0a84e1182d20622701c33d03c52bf60278afc86db01d41b6437786320dda36bc56308b60262140c63905021b5a6fec07506cd37162808dc490d721ac5414df186be0dac11d4a35881a0352347c38114690a1630f868f092e0a126f6c62508fe12e404c4a05892628126f2c41115872b0c06a4a2d817e28b2579c25515e608326eec2cf055e37661af828c9bab098407b4dd1900a21ba119c21904652aa61478aa89b970f0c02b4adb95b604626dfc6050e0e18026dcc36b06e20a326dacd0b022d10e621c84809b6303b40644d8b834632c40554d858212018c00a872695fb095c57e4861869a21824b2c55712c91e562ab8794831b04e40dc4171831a02040b84d798de2172c3014cb98e220cc465c43df8322029c1ef8073087d0596027816486b711241ad4d5785ba08320c5c549062e062a6a2c3350aba06a2383c34b0e0d1ffe5d787ff01c134862b885690285347662080712391344e310849508fd33fe0df85491aa2198a67dc4eb070a21a2614c32b23a12f16343809894c70bbc8904a3386d6186a50bc331034d259632a86ea92c3190434948c39466)) (q (ReplayFast.packedGroup 6 0x21cc92e87690f0a25cc174922d02220ce438781bd05da2fec056827905ba2bdc0c342798222257428181cd12c2261c27382c7205e09e433e476f87ee035c0c286950566047c5e6876f05da25123b7c3d712b50fde0c28c1d05ca04b406b8ce9030a1a54159898b12fe1cfc4398785041e04ac1fb86cb97f6150e0348b3e87ef04b406b8185056625fc09583d980da2cfa107cce90566262c39f88730f0a0ce40d480ad03f6250a096c0d7037a06140e6828f066a052410789e30262357c7ec829107b2150c49f821b07ee08746a9835d12e21d9409643f7839a3f64110821b1abe1a5431483f713f60c5464086d08a87382419e895a87ef07347ec831f05ee405c1b1822117750f6624789a2841f33a42d385a3039a1a5439f886f0ed20a6c7ec820f05220ba435d89970b6a407c320899f09ce19f2107c2e519d21cfc439878510de1d8443a870f066a06f40e68fd907ae06a4148806d020e02b4016812d03f6250413a8b4304363fec107801f240107ee19e8df105ed04b618c811105ee0cf44a88809114d035e0c286951206243c1ec82b311e60cdc3ca886f0ec2035c44e84e9024d035e0c2890f01ae24041ec8543025a240c34a82b311e60cdc3ca88750cb61c3c08888f105360acc47982bb039a356c7ec82751686086c0fd88ef11da23ac16e8e02825b0b944818695056623cc19b879510e6196c38785571b923fac0968d05113a140c2bf90eb094e12841fb8a7b1812071c82090f70a161ab4222876f148a24322bfccb1034602640d7842521ed150e4818695121e06141ec82b311e60cdc3ca88750cb6035c480870f0b4e003c2d181cd0d7623dc2a18d05113a04444788305057609a46e4908d1686091410d81fb11da23ac56c8d57009a2424128887a8af732c450081a28a87003c47b8feb091f0bb47e243d9830a15ea06bc90f120606142d385a3090a11fc1ec80d70d86241423983f715da0aca1fbc903029223cc32d91010536403a1ecc90f120606142d385a30d2a1aec48683d9009248e40a488f3066e196c3ca886d10de28bc3b083f70c5218e44b188f087ef48e4479890d09c612142d383f70c9e1cf4462810d024e22721ecc90d090a240c2d38649121618b432a83d907ee1e7c0a443f7a21e0acc80f829b11e50f660a1889d0566341480f40d79206138c487870f0aae061400786950d5a23dc199857f121619544b2886d10de21cc90a87fd0ed21d841ec88f101ae050c44e82b31a0a0b340a840d7864a073416c810d051a231431481bf0612150c40e80d7091e111403d83f7080a23f22bfc90f12060614365865b0afe23ca365c1cd05b623c400786ad11ee169c242847f12060614365814911e609a47f591011a0a129c44e90eb0dd7279417046cb830a15fe159857b979a23ba17fc10f02850a0620d841d047d06160c28bdb050201242d386790b460bfc1af831f055a1b0c0a185630a120b7c04c845f0b8a055c3654577a4a626a21aac5630d850bfe5ed81890501061614085a70cf2168c0c286c3063e48d20c2cbdb0502169c33c86530d2a1ab40c2832d06c60d0c477804919d20bfc36e80370b7e256c39f886f0fb225344a8894709ca11241dc42ff99d2073416d895b037a1c3c39f925d030f25044898577049e091c4aa8ad91251061614086ad039a2f6c16d80490b4e19e43298695055a047c0c28187037a33a417f83550e1e0ce439f887324ba1e140d480ad231608fc46689410656021c1228577928a45ec4894355934625c4474892706620c1419582c306aa16444ad4355837a1ba44f98cf90efa06a4056823f12b50bfe0c3828117b6012434a82ff11d20cac043825512b50bfe67485a70cf20124156811f0ca60ce439f88730f0a06a40568a77119a099619581898d061b820c3c1cd17b60a0416d80490ca6003c34a88f71206243c46288ff11e20ccc2ab832b0dd6021c92e818711d609544774187848a1c3c199917b03860d5443d8265121106162d3867917b601241568143023e0a0435681cd05b6194c007869502fe06fc17f81850e1e15ec2ab81870aee23dc19986eb24ba062408d45778ca61a5419c873f02ce21cc3c281a9128a02b48c5823e831304442df85b911e223ac484824f22f5061e34a8653023e15ec2ab82ff0346003c1eb88f706120ccc375886d242a27d40c485470a8623f40c38900830b194c14086ad0b4e19e45ed8049055a047c34a82ff028614240c2890e88ab15fc3b841858d5a268c0b383310612169c33c8bdb00920ab408f89e30ab206943bf9215030a270c2a38770830b1ab44d18309146201ec0c242ff85fe278c48789a3139e26cc2ac833102ce0e6427281a5096620143c042ff88aa15ec17f898f0aee23e22bdc903132e15de0b383d685ff003c27282ff11ee23fc1998399196a1baa17fc4e507ae1cfc0b3886f132620141cc84b285032f6c02485a70cf2194c2d186950d761ae419d82ad023e050c28482ff0dae0a048e989d908aa15dc2bd89b113c224344e684e5073232d439f4577918a237422a8d0311ae1cfc2728cb488ab15dc22a457b8502168c2d386b917b619e402486bb06760ab40a1850905fe1b5c32986950a92276450c84558af6155c2ad8455135128665ed85a30b4e1aec35c86790676012415681430a120bfc36b89d90a920c5c0df82810e1e047c3298695156e) (q (ReplayFast.packedGroup 6 0x13c4c589a304d225c2027c12d030a038c15983a7061a168c2d386c30142073435d82db00fa035c67481bd0d2a1c3c19c865b12e625741768e1b030e18a4320847f12fa2e5408c82e102360bd437685e5047e013c056824504aa069c48b877d22f50bd6271886d10e61ff43c281a5095212b424685b72145013e007823f05ea4724027830101910bd6007897519f625dc36b8be7019201342e2418780922e5434940e380fa04b406b8ce9030a169c2d181cd023e2f340a4814305a648e415786bb065a0d7c1b1822d05ea256c0c382db01c6257a0c3c95b04e62514071c70f037a0bb40d287830efa1cdc419818712521b74515804d0b7600dc4a3888112aa184c12484570446038a17ac9570caa256a03ec12d030a01f417a84a5060a2f340a4814305a648e4157836307b212844fa81cd210a083474983f703fa249a250c18501ae04b403e82f5060a05240e6814305a60abc2d39239179a0d8c1ec847f13ea043c10684a120460fdc4d1816711d112861fb89a311d2249c0b381fd1ce50fde32a895687b3168c2d386bb094a0734284896108fe43ec2d89084860b129425685a705663f8c1d3847f061a14040248d130d250bd603e812d01ae06142d382f505660c141d581a3074e0c3405082df0dd6120c212922d1fca3f842f08fe2874f195432c898a861b27e432d8986860b0acc2d38fdf03f612a4916898b21ca195423f898702223de441842f5830a169c2d181cd179a05240a182d324720abc361835f06c619f484090e7045a0884494407d825a061403e827f13c6169c2d181cd056625fc32b81fb13be0eac05080490a0a1ae44b089e505b648a408c41fb854a3f7a050c3ab0a0a15ea03ec0d713c604b40c2807d14f607ec050827f979a2542050c9e306721c3c67481bd0b4e168c34a82b312fe195c4ef80490d2618a417a88bb24520d544e880a112d228f408686b913c22ccc46e85290e7a02644328445078615dc40e40a18c52169c0e682730576193c08d86d9014209fc5b783a7048a08b449a8249048e224402689208143003c2d181cd060a0c344cb89350d5a08bc05083e686ab18a43208645021e27844b488dd05760c4431f873c85eb048c0e6816483f7056c159897f0cae277c280850913a222ec09183f30d163fa203ec9e3025a035c0c2807d03f6056e0ad814283f70734159897f0cae277c28488bb024605967ee85b71f9101f6096818500fa25445e682b312fe329c03e8951030a2f342d385a302ca3f84580850b03f61b0a0b2c18512a22f34159897f054a04b203ec12d01ae06142d3800f0b4601f40b282f5179a05240a180cf018e0b4c230923906aa026217ac1cd056625fc09482799fc20adc7f2420f8a1646fa03ec0ad01ae278c19c812d19d206142d385a3039a1a540368bfb0efe1e0c3c287bf0e6e21cc37685e512a22f34159897f0cae277c03e823d067a49044cb82db05ea0c144b4407d84ae094c12c8891126a277403e87c482cb05940968185001e083c13c80cf080e00d44284279825a06145e682b312fe00d415287231fca1e645cb420f801e073401a871f10a2467c20380cf179a29847e44165825a06142d385a3041e02640b289c50ac61ae4361831f04f2254214ac2d712c509e619e82f682cb0614096820f0132278c06b800f0b46101c06780c90aea2f340e382b312fe195c4ef804904f205942dc88bb0fea277409185e71fcd09e61ff89a913720e247ee922721ad083e4f1800f0b4647244d4812f080e0324233846d13721fd44ee83890bce436a097c00f239226a400089c50742116c23087d71372031c8fe8389179a29847ee412d81ae33a40c281cd0d2a04b4846820f02923fac6828279025e04a409882951176278c39f886f0ed20f642bf90eb07ee01b40ca8f810f3e43dc0d780990fb2128442847d9801e168c203840b019244343e7c46d0c011e7e00785a30d96214420383e907ca0324294846701311b2e0e6908d0943007c86f43f7830a04b482043d989c2142433f89de84f304b40c29041030a035c096820f02923fac13c8ce90d2a262c39f886f0ed225fc91685a7032a3e041ec88d102d2260c356867d131243ac2a484a709421f3c880844523ce071a1ecc00f063a04340c882f712ba0d8419e8c2b167648a213cc97f245a169c2d186c312e619f487584a7220211fc8208167236d083e0c2812d01ae169c2d182b3179a050c16992390d864104036894502da050c33e90eb039a423461689f51d3504b606b8185025a09e460e82e519d21a54159820f1316040c39f88730f0a1b2c34a820f02060b941ec4279830a0a3c0a4829b186d04b62d3812d08fe035c6748185039a1a541fb8279051e05245d4876f1fb20bb4036899713462654271873f10de201425980350112007c7fd4771835e402a3b7c13105da265a1fbc107021641b213cc18504f20fdc8b981cd0b6242d21fbc185025a168c2d386c304f216a41fb467d8756141c2bd43f7835e06c21ebc5b7226509e60c283d704f20734817801f20a10f5e06b81850d2a09e41fb8e1907ae19f47e243f78b46169c3618185025a11fc836850b01ae33a434a8f5d0d8e41741fb8a170f0a21cc39f898b056619f65e6895a87ef268c33b83d684f30bb44b982b3179a2512096c0d719d206142d385a30d2a04b41fb86bb0ede262c4bf873f10de) (ReplayFast.packedGroup 6 0x3c0e68c371aca0a744c182bb01562a1c2b78cc30bea10ec27f83c50b86031c08c82d704c20832180d00f053a3f8a15dc1cd0576026427f82f592fa11cc7f942bb8df61bdc4a18297801e0a5a13fc04f025a09ac02e815b0292169c00785a304fe362c04c80ab0aca1bec37b848308661dc46b2829d12860a5e11e823f04ae032213fc049039a14043458ada84d7169c3798bc50ce906160d480af114e2a1c45b4169981232540e3415ba45a341444e412d809e04b402482d1059e0b4c0a182b30de6026490885c6825f23bc09288a6825b013c1a382ad055e050c37986670132141c0af40e3980a171a02ec04f00ba05240a1834705a60abc37980e302b60262071c04f00ba05241a3814305a60abc33389df0de2038c4a840f58b8e11a42e140e3888a0a3c007823f241208f412b80ad239203244908245112226a42038a970b0d01f603e823c80bb240c02785a7030a038c37986f50de20ab44bf867500ba048c45d850905c20264096895100fb03d4007823f04aa472402c405d830a013c07186f5055a25fc378890300fa265c19881cd00ba3f244a8823d154e095412b8259126a248444889dd0442087415e812080bb01f44cb82ed00fa265c0e685a701c6061402786f5055a19d44bf826912d20b6c4f0830b0e221bc44818331037a1a54148812f11ba15244a8823d048a0172097c1bd039a0c8c1468087022618a412289d10a8232e2071c07d132e013c34a82b312fe05a44ef80e30d4e09ac09782ed030d04be34a807d02d2277c02780e30d4e09ac4cb89e106161c44050850b056625fc4818331037a07347f58fc91fbe0a5c7db816d02ce237413f812f0efa1f0c122821b185e24d213fc0ad12a20d2c543823b04ae27140578890825f01b401a8feb056625fc48185a71e7a35144e2885123e604bc05591eb1fc509ae4cb89e106160acc4bf89030b4e048c45d88310c5209ac1aa89d10c9e150408686d311ba21940b38a5c84d70acc14d897e81c70acc4bf89971206276c07182bb04fd05a6159897f030a01f44cb8903009e09ac0b486a713b6038c15dc173190505a633d82b312fe265c2d389e1057625a432582690c5e05a215dc9e112060acc4bf8123117619ec4cb85a702220aec4e8864911ba18b40b38c83207d09ae33d818500fa265c481804f04fe1a9c17a826b0576349446e426b93c219ec2d3826b12d10bd6159897f132e240c1348969057623740b381868577169c0e6832314960a3213fc2b312fe265c48189db01c605cc0c3c29d1f890616481807d132e0cc40de804f06c20dc415c804913be061c45d818512d20b3c16b8d0512420aec13f8307061624d44f08ad90b850aee12789510f42277213fc4f50e26160a0c2c37106c2013c13f8185056509fe1398187117601244ef807d132e013c2d3897f1a0a19d413480e30d4e2784135c64b159d061e02489df00fa265c02785a705a60b644bf867512d209a407186a713c2192c3178fe902d30a9488740e3932e240c4ed817320820a947db407d809e1aa44f080e300fa09fc68288bb02d2012416c826a82d3013c35489e100fa18a435985a70906258c4b486390c5e27444ef8501093101f6481804f06821acc4ed81690aa61aa44f0853b0d2a061c4ef8049055a25fc19a8d0f12d20c4415d807c830f038c481804f06821acc4ed81690aa61aa44f0853b0d2a061c4bf8d05066a0b0445d82f500fa0c4418b8969021a237203ec711037a1b4c42d88670efa2d0c03e81a685eb1c440de82d905ba25a449083110da6216c433877d1686069c12380ad12a2145449a427f85661664333837704d7277c317896881c7240c02783410d66276c0b486a913c214ec34a818704d625fc314833501c609fc3c3416982d20bdc18e88dc84ff0cd42a9853b0d2a06943bf8781145e203c3dc86d30d9e148c1ab85e1054d09ae0278903030e25fc07181cd1f9216d47f4418786820acc2cc81858de204b611e895081c70cd435989db0d52278429d8341037a073434a829d0522038c09689691aa60c4437886370e221b4c4338b4312a2091411e412d92c6012416c89df07ba22ea071c55313c214ec0718d0f12d1038e31489e10e2206f42d382730622192c369804910b6219c3be8b43035201f612280ad010e37c44a8404f830a04b403e804f01c60acc14e897e81c7013c0c2827e81af268c32a899e809f01f409680d719d2061407182b3074e0c3402782f50cb609ac13981870c520c043568641130625f427184730a6e0c143fd848a860b1a5440687cd0a410c0615983a7061a0bd432d826b04e6061c314833905ca33a42d385a30d2a1ae432789890142140418883050c52344c18043058efe1e1451788730e7a1b4436986ed11a217442a285e523a626144bb836317cd0c0632d83390566073434a8305145e0c045c584a5095242fa180c3010946127c7ff430585661cf4468810f245a06040d443018cb60ce438781bd0d2a21b43af86ed06021f242a488d1021e22bc16288088603111404c856312f2415c20481a884d7196c19c82e5074e0c340248ce90b4e168c0e6869512ba09ac4b182db0c8a1eac31486b9131211fc4be879901420c043bf9205035212a482b430189c6150451787fd0d9e122c2d88b8a85eb0acc14e898a809f04b40c280e305660e9c186807d0b4e168c0e686bb05b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2d18695058e090c64b86a70d660c2c48488fd121a23dc2eb8fe505da3f02185c955128a15640de894712962564272830b0a8a1c542eb8d510da90c4614b894d052e0b1c22281cd06220c242358261041a00dc02688ef1286251c45384e507721d9c4604309861223ba188c00f0b463d047a4839908163d0c4a3830588c60f9217fc0b31962060c029804f0dea1bc4333807d05ea0bfc1828a88861302bc44043058306014c0598cb1009e1bc4333807d0dea0bd459342ff85c22c9c00785a30b8a472422e8463047e0f9418283091ade399417f8e66861307347ea81fd1cd10c1611f891285eb003c2d1845f08ca11b4234829707ca0a6417085bb05ea03f47328e671cd20bfe205894c85eb3534450429988da204203ec04f00a6199c37886f5030602cc02e815b05c201f40fdcaf511dd067e236846900b1014e0c180b3009e169c0cf82f503f6060c0b480b31962164c02e82b302b603d416e9229006e014c0268299026225d444285c108be2cc44bc4299853223cc48588f905821704222845f11fe0e643ed42f5830602cc2c6804f001e0bd20fdc18301661634027800f03f60bd68e482c706960bd42fb85c083f702cc02781fb069608ec12a80f483f707ec0c1816905fe3fac247894485ff060c059804f0b4e067e37a819e85eb169c385823d0b3219d2163c00f018e118406741fb8166013c2d38341030605a461b819f8cea0ab416880f4830705a40598cb1088a017402785a70b461a5408f814902860d1c16982af0de2199c0c1848303f61b040cf8d0f0e220bd448289e712d606f42ac84e70e1a0b1c317884d1026207446f8541021e274a17ac445001e14ec17a82ff09ce0a648e4823f12ad0bfe0de853b0a9a1c442c487cb0f6e1dec3b482ff0e1a259c08788cf062e384217fc53b13aa25bc188810f1c22239217ac90b11e2139c188870d0c5e21120fdc3470d2a1aa47c68f6f001e111414b80cf05fe11b42348ad9014e07ec48289c71356224c4dd8937073202bc0428ed483f707ec17a890b11fa23e447f887b0e2614e40e183f885eb0a6417a8713133e2e640b98d7085ff07ec22282ff09ce255a17fd24912a623bc17ac1bd05ea264c4da8173066214e46db42f5837a25144a58173082d0a6627384e5135d067e2c984450b4e168c36089e913ee343c38984e70c96067c22d829712b1067e48681bd138214e43db849913ad060e0278149068e050c16982af0cce1bc408f8169016601743538183033e0a642c9858d038a116c2328467052e07ec924895905ea240443d854103862ada17ac947037a253c4a6854107f10a662c6800f0b4614bc7c683e484f311742e041fb8ab2155447f419f8b26169c088864b0931060e02786b30d4e05241a3814305a60abc33386f1023e05a4059805d08e229ec38e8183033e0bfc46288e7037a15644728713088a12c43f5873b0a8a3dbc46c419f89ce043c4724183823e32c422281830612067c2ac8167066206943c0880508aa12c20cfc1bf088a242c486871309ce1524364855511fe116c22f8461048623f4484887b015a175c0418d42830706fc47a899f1342156438984e70a921b220b4c04f0ca605a40a48ce7028505a632980b31962111402e804f0b4e0acc0b4847114f6302423f86a70d66060c0ad84ad0956128c087819f03f640d4479897302ce23420cfc1cd0d2a0a7c479898912e61c44468816719fe0adc82a41838ca6060c0e6829d04f1060e159897306aa23cc1988183053228fa0c1c8f30ab2003c05691c9035225d43c084e50732201425741698ca60acc0598cb100ba013c00781cd04d623cc0c18169094a067c4bc82f5019203a43b1822f12550bd67a08299815e250c442834b04ff095c11d419f85660c120b4c2b31ffe05a44ba839906a905a6479800f239211ac22e81691e89060e0598cb100ba073491384ad02c505a644280af12f102ce0c1816901c602ca0b1d0a30b6e445a071c50902c6038a096c3d7217902ce007804f0156026437d86f7052e033c2d185650866169c24186f302d20eac096814900ba067c3b881af0166129c8a7419f8b4e013c04c8565090602ac0b483ab025a052402e826b033e25e2135c29d054a35920cfc00f009e02ac04c86fb0dee0a5c06785a30aca10cc0b483ab025a2b2c0c2c29d128505a60c1812d02920174027800f0b46141c0b48d8b013202ac37985650df61bdc2198297019e250c0c2813111fe0a6c56541859ad230da0c1c04f03060eac1df8d8a830709fc027812d04d601740ad8149033e171c17a818509ce060a0c2c2f504fe067c027812d04d601740ad8149030a09fc0cf85c1009e04b4135805d02b605247f58fdf1aca2e6453d85f51985061614e900317322a1c4ab418383f219641608feb200619fc14c803510861df41ee889d116a15641cc81a9030a01a40c142f5825a01740cf8975009e09ac0ad814905ea0d564bc8305950e250a17ac1cd07320aee85f8fcc833f09fc027812d04d601740ad81490d2a05a415d86a70d66159404c84e109fe0bd4457898712fa26244b982cd061615040cf42f58b4e192417a830506020fcc243829d1ff50bd67f4829d203d0aee02e812d02b6013c135814902d209fc00785a3039a0aec21984ff05ea0c04182847313ce196461a430593aa2ffc32c8c3085eb073417a89828577) (ReplayFast.packedGroup 6 0xf941fb80a9039a02341fc85a3001e0f941fb808d0152073434a81bf0ec62a3438b85e300da3c2c7988efd020e102c01a81d319b506fe2d1800f07ca0fdc054869510fe24e449981bf0bae1acc79583cb126d0236512808d10fd0a2606f8dc3028d09660fc81b388c617120a3c00f03661acc2d380530cea037c378804f069a32c434a814708b6118c233825905110c2e12d85c4828f169c24180491962111400781cd063602a40a3830b111626f44dc89c111b226ec3bb87150bb228942a687631e5e127467f430b8092003c05481470b46325c2d3848319620c2c1dc8243015a031418988cb11ce09243d68085062a114a189ca25062624e449e82510bae0c5c229431384921eb4189845312b10ee6024800f0152051c2d18c97039a11bc2df891f1192244449183cb144a2a320a3c34d1962163423584610772020c2d08147009a3752185c1cd112a226443c889310fe175c0468a8d0e2e146c79741b38b4e014c33a80df0de2013c1a68cb1001e168c34a86c1036611ac22e846323da02941fb81bf10fa0d5444041bf839a08bc18588cb11b61d8c3d68085037d0c2e0e6822f144a0c2c1fcc93d139a1d8c3d681be86170c2c0568afa87ef073400780a5045e222c4de89b5138223643bb85d9144a1d8c0dfca8d08163cc20d9c0df009e1a540df845b08c22bec05680c51296073400780a5045e22041fb88cb0366239c04283f287ef07341178a25061624f44d087ad14ca230a185c1cd045e2894606831707e624e4496830b0bae29921f9c2490f5a114a185c9391196289452a41bf8b4e014c33a804901be194c027834d0b1a0c2c23383b90b42051c08f83d9124a248448e891f1236232438a8555181a06fc1fc43d9839a0984026820c877332c40e680ef01da03a436e822f01050c2e658804f069a014c3788259001e0a2217fc1cd1196340c3b14259847a08fc55382551802020a06fc0530de2013c1a6800f08be11b402e8288810707344908911123e049c48d405d84b208f2029c04f0b1a35f430a804f069a16346be805300920dc42d1805d015a0fda02ec053009201741b48371039a020c116893a8107014c024805d13de0ee4027858d1afa17940418f6f137d020e04285db0b0901761dc81c300a60124924804f069a16346be830b06d20dc4222800f039a037c41b88330ea20f641f58409015a108c20b805d09ce3024353822d014e0644606843280bb014c1dc80df106e1d441ec8409015a105c2c6804f1afa108c1f58833009249241a6830b00ba0da41b88cb1088a003c04182ff00f6029c3e2821907e50bfe1f581c3039a08ac37082ff0a8a10ce40a85551266272404287c4882f0da41b881cd13ba1f1403d8085045624d2041c1cd09ce13d427689dd117627443e2807b01060214087822b11951026027834d0b1a35f4029804906e2168c1fbc23b04f218120acc159028a0b3c08c43d981be014c1b48371039a0f641fb822d12610fde0248f6e87b320bc517804f069a16346be830b00ba014c02483690d2a3dbc10c800f137a029c37089c10bb2198c0c888d881bf0ee4027858d1afa014c06f85e5175e01247b789bc81bf0ee4029804f069a16346be830b00ba0da41b885e5088a1a541fb8249010a0f6443186e10e6e1eb406f8235015a08ec4aa43f786d20dc40e683f3046a175c11686e112790fce1b48371039a08b449c43d987d6003c0e68219010a029c37087ad046a3bf44f8821d0a8a1b521ebc9390bae24f21dcc053009e0d342c68d7d061601741b48371039a1a541dc822d10fd0f1616e80f48773012444b889506d2179422283b90dc222621dcc5d9062a1adc4178a2f0da2198c317862d10f2220c089888e861711b4185405d809e003c02e845f0e9a0a260658afa84fb0734448887f111a2224093c3990ec50176314805300920ae41b483710b1a013c6be85e5088a0734116805d1122225444b887f09ce092c296868080bb0734029836906e20174116804f0ea601249248629057216346be85e50b860b4416e82d70512049c4ee8997126a25fc13e8968824f139c340884b109a20cc3b28baf130a049c45f4289a492261c4f7899f127625bc13ec30704a2070c13485130e3220cc5b78235044209f202ec0530092169c32582d701e9014e2c6804f1afa17941a68cb10b4e003c0e68695055e185418583110c52218457d9149084601f4043805306061b641dc885708de16fc1448d130c9e14bc0878379014a017470482ff078a222c43c888d112621fc1e5808d15190f161e28baf105e28bc368873d0bae23621e2c9bd124a24e46a0896c8773073423185c502ae08321abc25304b6357422e8d74862318542c985a30d26303c2e1805308ba0954302418b83161cf45128863173a2252185c5a308c20a6405d860485ff07344f88899138224f404285db0ec63ccc2528f2e8533168c230827f0c0907ee0fe87fe83072b1c29c8bc082d300dc3ff40b38846003c2d180cb08da181203ec423001e08dc07780ca80bb277444889e1175e23744178a2f0e79014e30a81cd0b8617041e1820c809f013c02e80b302d2060c029804900fa0acc61b815b05c20a641e185c503f60d2c54382f5801e073412a820d1b6208ea03ec0530092060c0598cb100ba013c37a86f10cce01f417a82ff06220c2c1aac25504790c2e22e845b088a)) (q (ReplayFast.packedGroup 6 0xd342848667229109f602781590106014c04c81b104fa057e714815e8363014c0418099009e169c2d18861036a2df435d8345069219e40d883f314f610241ef910121d63fac253895087bf013c029808301322df42d185a710c21aec0da835f06c60d1436181b107e629ec28583f722f23c8c2048679082e0bfc1ef4417801e0734052822b011a3bc45d38ee2881321840e68161028e14041fcc2db02310fde43085a7036a0d1433c834906c631a404c800f0b462bbc1f28c290c3626dc1fb840907f241da204c161028e140408b43f9a2c2406c8c282ed0ced0fde8868fe7244e43f21f9c04f10c2169c04185a316fa1b0c029809919da14ba0d8c5a30b4e013c430808316fa1b0c6348053013216a45b686c703610f165d885c6874f070c0e0887684bb003c12e825301950c5e28385c084fb1a1c5ed415f828a174c284815e82c3194c2848305028d020e02785a70b46159c2b980830d720cfc18f82f682b305641b4836100a6013c65b8083013205840da40fd81fa21f46a588a082b30d84027827d0ae60564168914884fb0da4029804f04fa1b8465b8285010602620acc0530092171c0278573013213fc0ac8860837f02f466040838b4e168c2b385730d85020602485c680a7003c029808108ca11b40df808306d2012413e8ad70dc2029c1fb924701e9020e040846d08d206fc02b861908ca168c007845f07ca014c658804f039a1b7418b83a715b21b640538087024e0fdc04183491a6202340e986091c7a38e471d8e351c8208841f791f4874f020430c846d08d206fc02b86dd08ca168c007845f00a632c402785a7039a1aec19f91d31c1202940468127010634c40e985b11c690c5e0df85a300a6013c2d383170d760cfc4b191d302290c5e3708c49065604520dfc0810c3211b422f858d009e003c0df83170dc20d7c30a823d074d0c5e040846d08be014c18b804e837f020422f846d00a6013c0df8317922a06e20dfc31701021864236846500a6013c0078ad90db206fc05383f6837f11942368ad7011a003c05385a308be182c65885a7010e0d141a486790c12032c1e281f90b76051c0df8f2923f23b721e2c1cd01ea0b6c320811a862f01241e2427d86d20d845ae41b98b4e168c35d833f04f902062c6804f039a06e4024808108d617141ec8261041a03b45ba4127824e22da186cbd5218109f62d3800f0b461aec35c923b196e032c0c2c36b047902060c2846300a606e4024800f01020ff413e80a305fe078e2e285a70b46078c12d86bb0652021a17fc1cd248909f6231845b00a6163402785a90b4e003c2d1827d019606dc5ba833f18261b0a13ec04f00a609e413e4081830a118c027805304f2020413ec0df0b8902060278cb100a609e40c2845b08c60c340e6822f04fa163400780cb1252020417f819106be06da186c1cd045e171406f89b71e4a0c5c12cc1cd07f106160278053037209e402485930b4e073434a830d0cf21a4c1f9822f07ee023412c818507f33bfc1108f30830b0734658822f011a09643b185a70cf211141fc89b708ba061420489f313ba22544d689bd130a3114471870f0aae070c27287950a8e217a204c5db1295061679981851e150fe600785a3039a08fc1dc80ad07ca2a34205888d139226d42ed8d4284b3169c33c893f126a24e4495865b1e6a24a42f383b91265023612c808d12610fde2d385a303221b6418e86ba87e7163400781cd014e0294193822d06c6096c12981b70b8a117406543d7976217121d3c0cb036d0c360dc804f068a014c13c858d0b52169c00785a3061a0f941d380cb047a0dac91a86bb0d861b8432081b0874f013c1a2858d036d0c3602781b900920d14156813908ba015c2d182af00a6169c0e68bfd0b8a08341b58a2684f3168c301860108460d2422e823b04aa17120dcc0530b4606e413c86008373014c02785a70ce206e41828147074e09e418689b68773031411f43a7839a0d5686485b722810c3606f85c2837f003c06581be860b0d1457841bf9962003c2d18fb122c225444a68399081a251c1829176828f051c18689de837306fc2d380530ce2013c2e191c7028a372c2c685a3039a170422e860101be0ee40dc836106c608320a3c3a713c6195c4bf40df86920d52029c04f00a61bc406f81470cce2bec1eb85c287bb0b341ee43d7a41206fc1dcc00f04f2032a093c1cd117622d409388a4862f341c4974315808a137a189ceed03a6299448c42658b6e3c62046c259011a232a0dfc46b0b81051e02985930b4e073433a81470d4e0b6c24181bf1b02046a12cc25901020c4a12cc879010a23620dfc053028e169c1328674828f169c029867500921bc4027834d0b1a168c0a38afb229206fc12c91d30d8109662c685a9001e168c12c846708c20f9460942598b1a16a40078259014e06441b5810f047a06c420e80ca84b316342d4800f08b6032c11e836b03220ff460941bf809e2bec02986f1069a16342d3800f0b462a9c193808704ba3824065841d0d822d1460b8a1a828f037c00781cd028e07e412c81bf045e2c9c05241bf81be051c0fc81bf08ba1712189c08d11150a263d683d683a7073477e81fd1c7d06fe34a804f00a61bc406f814704b2003c0548cb10b4607341f28289075e11ac1fb81bf10f2232c46d88e70ec6021418a8a8d081a0fca0dfc5a3001e) (q (ReplayFast.packedGroup 6 0x8fc05e833f136e3db47bf82ff045a2a941b8825b01b60abc7d8829d110a26140fd8916867f029456c804f0ad60cfc1fc85c0867f013c052856b01320ca456c83c3067e013c2b58bb10b860fe617f8158867f07341b8822c83c7032421b924e814b286c00781cd06120264052846515ce30fa052c309013201f4027800f0b460bfc052818908b6032428a86051ede01240ac81e2814b286c18482ff009e003c0e680a5064e08b412d833f07ee05642e143f78b4e168c8e986ba867f003c0e68a1b06120294193822d06ae02620c4c04f09f20622191c4bd01310c2602785a70b461584695415f82be17020c4c04f0b4e168c23182b51a56026205ec309129902ce7d785b51ed901f60c480b3017a48ec03e804f0ada169c00785a3039a0c8c04c846b08ce11b41f28a1d15f6025c09d86bb07f21702191c04f09f213ec2c98189016601f42b685a323ee06dc57d860906c610220c4c5fd00f903ae04c84fd01d503e602485c081d703ec07c82610591038e27b8116817b02cc027856d0b4e168c0db8afb067e1b0a059c04f016602f427e84f9150a038a05ec04f016613dc2d384fb017a192427e81cd01d60da456d40eb809e02cc27b84fd0322045a05ec0eb00fa013c05984f9017a0d3427d8189064a021c13085c68313013c059813f89fa03be27b811881d701f402780b30ada164c27e84f706e203fc16482d7023102f602780b309f213ec2e0807d01de03ac05980bd0b4602ec30485930c3503be02780b301c713e427e84fb09ee032e1ee8118816701f4027856d013211ac23680ef01da0b12041c1590b8101f6041804f0ada01f427e80990276038c00785c101ea117c30a80df019604fa041c04f0ada01f427e80990276038c0418a1d036a014c1af818909b9020e027856d0b4e168c4308b7d0d7501f6027856d0b4e168c0e680b301060c8c1fb804909f60b6c04c8a030d760d340ac8afb00fa021a1fbc0e300ae020c1eece211c590f5e2d98e98878b3b4414e8edc810702cc1e2832b009e15b42d3800f0b460f5c0c881190b2e020c1a686c3012e0ff417f80a681070f14059832b0dc2013c2b683c50232165c07181b700a613dc04185a7001e125432084d50ce61bc42e380df18fe032a1e2c0e300ae013c2b685a70b46073408c84f701320f14325804907ae1aec1a68afb02b201f41068d7487af0cfc08943c5809e169c2d1830b0d721b041a68112861713dc1bd40b381c6015c027856d001e073405980a501460c2c12f8465045a02641b484fb07890c2e18583dc82bf01241eb40b3809e169c2d18115140602cc6da84f702be1b041bdc47b0931057e0e6811501c6015c0af837a81670454071805702be0734059837b85b6171a059c04f0ada045450180e300ae057c2d3800f0b461aec360834d15f61714059864906f6025c1f9c45f08ca0f92059c4fb02b202642fb80b287bf073413e43dd80ae0b160e685c104fb0124905425d88be026412cc4fb0b8d06e602b8e2c82bf073416b8e2b041a36e43228db481cf0a6c14e8b6881c7039c071804f027604540dc815f0b4e168c0c88d0917b106e60af80e3009e039c09d85a3001e05342b684f90132118c1f28115012e342a0afc00f009e15b427c809908c6029c0528327029a073417f815f045906c60e6822f04b224a2071c04f0ada13e404c8463029a003c0e680e3014e0bfc56e815f84ba06da071c04f01ce04ec2d1800f029a15b427c809908c60f9423480e30c020d3402785a70b4636d40898097195e312436040e3809e039c09d85a3001e05342b684f90132118c1f285a7039a057c06581ab01c636e46da8113012e32a20afc04f01ce04ec0a6856d039a06dc57d835f06c206e414681910c8e045a073c04f0ada039c1b181b482b319943854151810a29e40e940e7809e15b427c809901ce0eec26e413f943a013a073c04f0ada13e404c814d001e172407180cb18d1038e1a4823c8107013c2b6800f027e290c1a285990566020c0a684f901321724235823d0195020e027813f05660d1415682d10cd2171a029c4210751013e027805302b2020c04c80e30a1205441a28687055d038e0738053010602640ac804f0d4a38a40d880e302a305440738083009e169c2d18b75028a057a0d8c15101ce014c0418099009e169c2d185070ba62dd40afc86116fa057c2178b7e82bf168c4308a4f03690546029808319da0262073c05301060264676804f02b2020c02980990362057c329811f09c2169c13e834d15f60f7c33a889b07e60fdc27f849702a20f7407389ae82a3013c13e834d0b4e05640418053013206c40af83df0cea226c08983f307ee125c27f8afb0ca6047c27085a30d8214bc1e483dd015a277c16281510eba1e9420983b912ad104e4d789cb173211242aa8412858b0734162896f1b72102630d85c082270bdc18e83190229039e0e680e7190a0452073c32b0226021c0c8896f048a039c03d8755112d0fde027834d0b4e05640418053013206c40af83df0cea226c329811f09c2073456d86290c921a9c20489e713aa14dc4ef854d08e60fda204c2cd148e1b9a1f9c04f069a169c0ac808300a602640d8815f07be19d444d8653023e13840e688bb07e613fc56d88b90c52192435388bd0a9a11cc29b83f78962122c3fe880287e70d342e38e2b04121704519808687bf) (ReplayFast.packedGroup 6 0x13f402685a30102021c37c825d013215a40af425d809a1be42d181b9067a082e301845f0c1106e62d385a316f506c62d38a2082bf025c09ac33d0c1103a609a80e902be021c027818504b206260268d7501310616184831f012d05c619583f682bf01241714135826a016c1ef85c2826b013437c835f01d2013c2d381350ce613ec30a809902b31b84184413586c2013c5df85c681d3013c2ce85c6809b013c026859d01d20b4409a81590612026427c85c682b303a41b486e0827f0bdc04b413581d20134168804f0b3a03d2074c04f009a2dac06d80e906c60dac2cc813d0dc20fdc08a40e9809a169c2d180e9010e0cec5bd41138b26476c15584d481f7157c0d440e9809a013c2ce85a7001e168c1af82ad055e134409e84c10996026407d831f0d8614bc08980e881f701341af82af009e0ab426884c10132132c09e859d0b4e168c35c852f01f6044e2338463037103ee02682af009e0ab426884c1013204f42ce800f0b4603a61f2814d08c206e206dc04f0b4e168c0e68db9059e37741bb828d0cde0c9435d404d813e013c00781cd009a05342b480fb01b6029c230809909ee13f4074811915b636e416b8cc081d3036c027804d029a15a404f800f01f6029c230809909fa2a1427d83dd009a027c00780fb01b6029c027856908c203a207bc0bf047d036e027804d029a073406d80f71b7208f47108dd881ef013c07b80db0b4e168c08a811b09fa126423d81130d821b0c370834b0309044e19e818505ed036e07b804f009a03ec2b4809f022600dc06d844508c224a446688811296151c0b84113809e01340898569029a09740a685c4822703dc0e681131aae491c1064113809a013c0a685a70b460d8c1b583711c56116437091e481ef013c026814d022603dc09a8e2b0dba11641b1836b0dc20fda09ac369032103e60e68255041a0d8411e40f78226169c2d1820901ee03e411e40f7809e044c026814d039a03ec07b846100ae0b7422f85c108b2164c01b807d001e031c0ab810f026a0e5c17f4135809e15a4007824306ce135a07bc569013213dc27e80f68227013c0268569029a044c27d81968227013c026814d0b8d03ee027804d0ad205340e6845b013213dc27e8adb1c420462026c07d0b4e168c026829701f30d7c3709240816713f456d40838612312c04b404d801e01f4067804f039a013404b8083016602f42368a510196026427b84fb09fa171c07bc20b15b502ce007807d019e027c0e680f7009a003c03e80cf013e251449488ef129a250c2ae8335037a0c1c0e682ed1ea2349c0d3829104362f42041c0830166003c03e80cf013e073407bcf61125208847be40b3809a020c059807d013e25144a6924912aa24a4477895712860c1c12581bd0aba0cd4160826906ba04d44a08785114e069c0868167119902ce007807d019e013c0e6804908b226dc0594083809a025c03e804f017a032c04180f7009211641a785c504c2021a07bc04f009a025c03e80bd01961702041c04f009a025c03e80bd0196169c2d1835f01ee0c9404186ba81ef0da4027804d012e01f405e80cb0b4e168c2e084590d761b0c185832b0235032e27c846b0131025e02785a70b461584712404d801e01f4067809f009e013404b80cb01ee26dc1a0815905ee0dac18e80a901f229042e040f9801e02a406781cd01f103de00780cf039a03dc054915101f302f40468edb0b6a3b3a07bc00f063a0bdc0c88361014e258c23680e9827e026204bc0970197312c1844097809a025c02781cd0196026427b84fd080203a417b836115b503a618c8594819711944db834102b23dba04bc07d009e169c00785a306ce0f941f485290d6602944db846524550136007807d019e013c2d385a3039a013404b836707d214a435980a52456119c05e80b2814b13ec27e86730282136204bc04d001e01f4067804f01f202f42338c4b0612026420084f709fa1ef2026c00f00fa033c02686e1001e01f406780a50b460f9402682f706c2258c1a08363013e013c2d383090d72025c08d81910232029c27e809908da03cc162404d813e003c1af836b06d20c7c18c831d015206c404680fb01ee046c2d1804f0b4e0c2c35c811308b2013407a40a5813e01f4065836b063e0c740c480a481970bdc1b083630682258c07480cb009e003c2d385a307ca025c37086b881f3073405940e9801e01f4067809f023604640c880cb014e11ac40c40cb8dc20622052c00f019e02a452080bd011a3b6204fc04f0b4e168c50d80a5013e026c06584f908d602642b0856b06361b0a065ca1b014a032c079809b009e073407485c50b82013427d809906120b6c08a40e99436029406580f30136013c56c830901b7026427b8c068197036c5d880cb06d22b5a06dca1b014a03e451680db01d2013c2e285c715b213ec184809881b7036c11f40f9814a03e450d80a500fa013c00782c7019e15a404c84f709fa057a071c4fd01c5057e04d811681f329440af40cb81f22ec2052c04f014a13dc27d84fd09f2015c06540db8b4e168c28a92410df22b6430040a5839a029456c832901b640042d181cd0c0a180c055835704590bfe47789551102256c4a3894b129e157c38a84eb076d096e0388d3c81b7013c0528ad901b605340e68329248617120fdc0350c55036e052832915b201f400781cd0192)))) (q (q (ReplayFast.packedGroup 6 0x13c029804d09f6169c27b864d0c921b6404b84f90b26168c16b8261010e17046de86f90c1101f602780530b2601f404f804d0b1613ec2d384f70c9a192436c8097010602b407584f9075213f424d800f0b4608fc57b825704fe00843508cc10df202940d881410d86038c0fc83670a1605fc04e81cd01b603740a88135044216dc4999045081a411a09ad027026a40a20a8d05920c204d620681fa81b7073406d80e9a06616dc81140db81b603a486c90e71fca2ddc87840e9844216dc47681951fb9036e0e68b5b211a3f2415289768107013c03e8053009a162c27d85a709ee193432486d9012e13e42c9800f0b46073434a85c10b8e38841318dbd010e179407186f902fe18242c886a1047202940d886c301d60d9c285809d01b6020c043823901ba36941f640839ea63d541f7808281bb01b408382ed15be466a06dcf7d1f5a1f347ac409789f213f427d808d80ae0f72029c09f00fa003c2d181cd00a6036c0af808d01d20f9404b846d033e11a405383a9026a1d8c06e8151141e2a340e9840d123d05464da88fd015e222a06ec22301b904d64768933015e21fa06ec5a3001e0f940e6876314f22a3420689b4812f02340af80db015a01f402785a30132025c0c580dd14e202f2074c08d009e003c2d1846524560f6c1ff408d82be036c0568053013e01f402785a30d2a023404c856b04b208fc48988ef129a25544db895b0f26112c0d0830e811b05441e1809f001e057c2c6813501b602b42d186010df20a640a88463014e0f94374807d01d237c40268053009e073461c8ba10322023417b831310ba1a9c1448931136a1d8c2068a8c82a3014c2e240db80a6013c0ac809f00fa013c00780db02ce04d42b5809702a2033c19e829682a3073411f8929136e3db41108fa8826b014c04f807d009e02640d9800f026a47242e241358b46003c1f2823f125225344a589550bb604d41d483bd019605420b3c0db00a6027c03e800f0b46059c04c846d033e119406483e5047e05420b3c0db0b1a025c0c281670c35036e0278189032e119404c856b01b5065e0c48053009e168c12c81b301310626029807d009e003c2d1818903c6065c12c80cb0b89065e007807d0312033c11c81e308da026404b818505ed062602785a30312026404b825901ba062e19e889e8313027c2d1800f039a185437486010c0a1be457b8df104fe0abc053817112560f140c8808c82e33bac10f82211dad054600780a7122624a44a581511101059e1b182f682bf014c0278159829a15a40cb40e98b46181423680bc81bb15a42b5860881670ed43ff4053809a013c00785a300a602cc1b383db0a52026406e83f312a9037604c860b01d225340a6841901b903a63058099001e168c20383e508c60ea406ec0dd09a902ce03e805311de027c49480b3009e1a54074858d0a9615a42b5894d12b60ce46de8955136e092c225822481d3027c0298929016601f404c82c701d211ac233846d08c2252c4aa894d0752176c09ac13502b2456c207914a82b31044206916e826b073409a8f6a81d30b1c49481cd01d22a7c231894d017a0ea409a8f6d1ece102c7b24135826a08847cb4135844228e47d440e9910224a400780a7129602140e68a791419014e059804d00fa013c007823f04aa03e411e833d012e02648e4805301da015c0648c7f240502ce03e804f001e168c0e680b301d215a404c813f08c2117c3018af3029a01340278c8700ae03749014117820e03be176808881d302cc48a809901b7045c04b40b380fa013c007856b0df21bc4672809901660954543823b05ea472402982dd02821372059c04f0ad602646ae807d009e15ac04c86f119ca1be42f281cd029a17d4230845b083e297c26e81410166055c6ab40b3813e003c053836b03220dac122807d013e003c053804f0ad60264222804d0c521a5404682f7092a217435380b311da232c496893d02ce062a059ca6d01b62994059828911f9036e4c7899513421d2c4c840b382ce28245324081837a070444e404d81d202cc0778081009a01f406d818902b204d2077c35f02e1036e370804f09fa13dc05980810b4e168c35d8295023102ce040804d00fa013c2b586f90de202cc1b882dd05ae036a059c04f009a1bc42b581cd01de13dc05940ef8622026206dc0db01de026209ac00f0b46026409f8135041504fe21187cf03c504d619e8b56822f013c2d18569030a04d409f40e982be013c07181170102013403e804f0ad61be437880e90131045e02780e3022e0dec2d385a31899045e08b811b05b2258a0afc04f02be038c0c4c5a30b4e1b0c04b8081009a01f4027809903720d7c1b58b2501b5057e027809700fa013404086f90de203a4071809881d3036c1b8831081b7164c6bf800f0b460c4416e814102be321c26e4081809e073403e808101b609742d385a3051a0c944b186c1009a1aec378826909fa0d7c0748db9001e057c0c4426982821b3456d425d810203a40e68db9009a01f4027800f0b460d84710815f829a13e40658099019211a411d860481d33124184408391fa270c3d3830e8103020c027808109f202642d1800f029a11a402685c900fa47243028af706210206040836b01d21b84184815f013109662b4856b0c01057e12c804e81d335d40264081809e03a427e8081030a0622040c04f01d2) (ReplayFast.packedGroup 6 0xb560268aea835f135c02690e3035e30ec29982d489af059c02685a709ba26942b4853309ae13b427fc5b721a913b60b385a7009a13744d285690a66135c24d8407095e00d41d087d30fc22ad42db903289bb013404a8535095e06bc26e899909ae0b662d88a8082cf013427681670a6a13fa0d7c04d0a6a025481b81af05b2266227fc5b709ad0b5602680950b4e438c0d78ec106a23f8415990f7054a25ca0d7c4af05e640da0b3c16709ae16dc276416789da01340e685330aca159c2b08c3b18a236a4276804d012a059c4cb85b709bd059e0b384ed039a062c6d04167895e013404a81af09fe264c4e786990cb619544e6897913960b540b344ff89da07346ef85a3039a102c25685b71f9242245e6860889db12bc02680950b4e168c201903321aa264c57c85350a6615942b08c3b132e434c205839921b6263c30085b901ae19c40d744df809a2d6226ec5190a3e40e226bc4af009a02540e6902315f2420a266c5a723ce12ec5ba8142897b055c58444af809a073484785b122150fde1fb80888957042c31b863b10a5128e10f920c894301c410b423d953a2d340dd422d84a608f41af822c893f134c0a4441d8c4a37b42928480815711740554319883a0c6224ed1dd23aa07d2248c19505360292247c29d1a291236026906a891702ec6704487890e0bb417990ec890f40d4177905e87c718949128b8281ff0eec03b840907c60d9407f446f84424832191c4cd0645046e569811a81ff2bbc07f8cd106c6197222cc04d1ad9115e1798a0b245e346a22ad0e10dca436a0e3c6270132071c2628482834b00b4035861123be060456483070f1e0cc43f2872d194231042a98539034a1e1c3bf810b1c4d114e0858b2a8887168403d425f9962097c1d544338b5e421a213c5af1fc9108600e80191c610bf65f8904a811f0bf404744138b5e464a1f0c5af20e50f7e084806d01110f4e82785ad209509ee00e80191c5d096608581051f6d08c62d79190811f023c23883d3084e17341ef83e115c6381a047c08f05f6109c1d480750b9a09642de81e7156608c212cc2fb1c0e109c00785cd0702180413d825887bb16bc664408f811e0f745ef43f98b5e43ea12cc3d3084e1734302860104b21c1a1eec3dd084e068c1d484b7082610221eec3f921d234041fc921d21d20d441ee81011b3e16cc2d7918f06f63eaa20bc5af220d0f761fc84270542068c1d484b70826102487488ac811f0f7404744138b1a0f4c21385cd08d2181430081a3098e1c1a204c5250131023e21385cd011e0f841e98e070ac22ca2047c3eb07a6109c90e82fb05fa017c8978f89226a3c5c824822305e608543ce8741011e2fac75143f9884e17341d48e07098611ec09a83e087bb0f4c21385cd07ba0f941f080750a4a0ea470384f9098e0fe42348dbe87bb381c21383a9098612dc1b283dc880b2c3c201c2f305de40ca200c2a514c231e433041d3854a074a1fec5af0b5a16c484d43f9813210142b083e087a7013421385cd07020fe41f085290752381c27c809908d20f4c30043fb87f6006c00a8e7e87f73bdc00b8e3887f30f7c026868e87ef01a40368f5687e701a40368f5087db007c00c8e8287bf109c1d483dd88c6101212fc3bf013109662e682591c0d08c66b5823104be18121eac2cd02a50f4e35785aa879f187c36c864a878b420c8148ba71f9d0ef627f8098876f126c53d437d80d61cb21bdc29d05da150a1bbc62508fe120c1c1873903160a2434184910be20df41e185c086bb00bc2088ac524090d5e2068442869f0a741778180818712940614347970a488417b4341809a1dd219fcdf11ad50cee0c991ac865715b409d81b4865313f4915432589ca190a16bc2d70d410c7e03491fe863b01a48e1871e8637103c6c34319885a0262189c5af1fa50c462d990ba861f216484a430b9ae64272184c2f323050bfe8fd8bcb05ef019c07542e3806200b40138e4885bb00c40168f4285b72874634857103450b6616c91030a3e43ba16cc51b0a3a43e2162c01b1da50b0e1478b0a85631e64902429980e22dc214acdc10b810a26341818b0cea0d1c201428589a6163c4fa815704d315c45ba42638c2e170a11ac871046909866c5867884bb01946124257820e314a125c1031561082e0808d16830f082c0c342498aae3742122c06713f908961618e14843b103c54d420b823e320a0e9c10118ed07060848948837304241fd41138b1a044a0bcc06f02f106ce03783ce836314f470841a1870236ea0cfc10319e1065e016874281f70ce407d418d80622f5a0c5c61d17f906261a2818c830b0d1444d41678a0225820aac01f02a9057e19b879482b30a2c15841518ac6466209ac4ff038903ae0188d6681b7042c52d40a5820e2c7a04fc10317dd0276341861d0c920c945d5407d80e22aea03dc6790ce6476c2b684fb0131014e2d88f8a809f0d241a18140809b01ec03e804d0b4e013c02984fb09ee193427c84fd07ba025e02b80f70bf21702025c037008e012c5168e2b10f901ee03e804f00a613ec04f84f90b2613f4270800f0b4624a44ab88a7128e0b3404b894b07fe10141e9807b0fa2220422b82491be9025e027805309ee253c29f84f9128e0e1427e88a709f6255c166804d0c520a141ea8037009638ac4894083843a2d0a03ec04f00a613ec27c85c700fa)) (q (ReplayFast.packedGroup 6 0x11c409a8167116623dc09189990a6608bc2b28997134604942748945047e07142f28241849225ca091c04d012a264c4a2850b001e013404a813511ee02840e681c512e6048c13e806d04823f6c7a7802d022e007c7fe427d81423ef40c38f39081a0d447dd42418142013404a81cd00da2be416e8fcf022e007c7f84167811a04d402d816703c209040e285a70a16120c24084f70142013417682ef20ce3d7c14d897911e60f2c20680af12ee121c44284671a5109060f0850b0142013417682ef20ce3d7c14d8943129a0acc1a8840d090d078605082ed014201341778fc682cf023409a805b02ce28fc0f0822f138e2414057889312a6168c11f824108fa09fa120caf71be202840268095039a164469b885d051908be02690cc83c328fc046847100b6028402685a70b46120c0d18533090e15940f0823f1be22bdc2f286010b2219e4117840d1e120d3c806422f801e27143bc89cf116e13a412441e18b4618240f084111299078602682ef2039059e046805b009a059c2998c3b0ac20784243412f825e25420f0c08d026a016c050804d05da0bbc8338f5f081a038c4a681c58b322d7a0b3c08d026a22f44828123130616645af8952826b169c5248a1d0905023602d8127247e0d240468510824f013429a80a1012a003c046899911ee02f407e851f0a3a067c80240fd81fa146c7d38195202103f67cf8195201902f602680950a6a266405080bd20de3f1c0858a14817b02f40cf8fbe817b14643488a151f790236050804d05da0bbc5ac88471f8e3d7c0858e19003e101202dc0fd00b6013400785a3011a2b941f485310ace050c05080e3017903f6026800f0b46023457283e90a62159c0a185650b16169c0e682b30b3219c45af80490c1203f205ec04d001e168c57281a307d214c42b280a1012a169c0e680bd047e37c457b8601200216442dc8679028e3f647e28f4d2042041c1768c9d03ba24b205ec04d012a168c30480bd129a25142438411147d02f6050804d012a4074177894480b7013400785a3011a2b941f485310ace050c2b280a10b4e016c05e8601047e26dc09386791286038c14e901a824f013429885670286162c2d381cd05660b4407ec2ad05120d7c24c828d023102f600785a307d20134046853100b607e457285670286068c2b285a70b7619c41598147017a050c15980a1039a038c7ec8fc520063fec0838067003e0782071cd050536056c54c40bd81423e947c8872f1e99016e02d80bd14a2171205ec05b009a003c2d1808d15ca0fa429885670286159407e85c70b8a01240d1804d012a169c86280bd1be2164433c82f912e604d4243408d8b46003c1f483e50a4a02340e2809908ce015c1b281cd045e0ea46da847b092a2dd4093814301c646c41af836b06d237c4156820d017a341407e8e4881c7119c02b81cd08ca36e413e8f6e811b168c00783e5192a33b407184931b6a046427d818f23a2023209acca312f103a68e880e2814303a40b3804d012a003c2d181cd077a02842b0813507ca090427d836509ad09061de804d012a03a4050800f02ce168c09a83e5133e09047b7922a848304d407480a1001e059c2d183e5056a0ea402685610a6202541de8945097212ec38382b3134625cc32b904121d61b2c7f5806d006a04040444135809a02541de80e901421584298847b132a126c4a28167080e05445cf814d050226444d1898f013210741c284b709f6434c86f8241133d02860268095077a251407481670b4e12bc0508563050214c48f580988143013404a83bd026a268c07484af132e059c00785a3039a0f944c984dd0a0a118c20480a1073616e44ce86010bce436c81e90fd2112007c1ef44d7845e24b426b8bf7210d135e110821f1e15028607484af0142073426b44dd877a013404a8993132e03a425780a1039a263c1cc84d7a10216dc869413581d212bc050804d012a0ef44cb894502ce169c00785a3039a15945cf853107ca264c23f81350a02263c1b283990ec608bc49644af809a02541de894501d2059c2d3800f0b4612bc2b28b9f145217dc29883e508fe04d42e044af809a02541de89970b4e19c406b81cd19e5100e2e085c70bf203e407b8056877b137c20184ae876311741de43178a120c5a074c04d012a03a44cc84df02ce168c00783e9095e137449b85f313d21a644f68b9f12a503a60268095095e059c07483b109ae06bc2d1800f07d207342768513173e268c34b89a10be624b428a9023044240ea28ac1cd0a3a282c8428797233e0754335451389da14460268095128913b60b385a3001e0fa4257804d09be1a7434d84dd09da2e7c4ac85f3125113b602689fb0be624fa26ec04d04422a021edc5010d0a142456d43b18b46003c1f4804d0b4e2afc7038425075608fc16f8953128a2e0c34e870312b503a60b3800f0b46325c257804d012a03a426b8abf05f60c8c27640e98b46003c0b383db09fa13ec1f4814d093606bc20384af009a02540e680e915c2003c0e6851d0a22145c86b9085003e0bcc0368035131e267c4598851076204043a744d782ce06bc257804d012a40d424390e5087314744cc41af8b4e003c2d184390905059e257804d012a169c0b384d7035e0b5426e89a50a262be481a45138b4e120427b804d06a20dbc63084ed9b1e08fc4ad89530d3a2512201c5b70805) (q (ReplayFast.packedGroup 6 0x3cfc6a3810701ba0dec2a386c8816700845ba804103c202cc0e2812e817b003c05e88b28107010402d80210106013c088809901c603d422085a701fa19c42fa86ff055a0b442e140fd839a0124280868515b503d62d386870ce9038e026853100422dd402080a1012a0acc05981e1133225cc0c38301053a147481040b39a0a056c45d408380422dd4027804d012a381c11f8945047e01040108057825e0782020c02100b603d402d8057029a36b402b805b0ad200840418141036e0d8c1b0814d013206fc27d804080af016c2b48021010605040db836306c205340e6820d0bfa015a041c05b029a013c010808308c2117c08880570996171416886dd06c635fa041c05b0ad2053404c84cd098213ec04180af85a2171a041c04f0b46003c02d8569009a14c41f3809909f60534157835f06c603a4020c0210081013e010805b010602cc2c68ce1015e013c0a140af80b60b5401080b308ba1184041858d19c202840e280af01fa126c071404f95ee013c0a082af0cd23e3207ec05b010608fc059841f08ba118416a8021080e02840268095038a02bc14d8973152e121a059c083047e016c2fc80b3029a15a467a80988167013402d8083173e008405080950b4e02cc2b88143038a038c33c81e106b21dc2059c04d00b6020c5cf8021014210ec0598b7507562f3415982df01c6051c61b40f584d2050a05ec997024a23da059c5a708760c8c9118670815f015c0268095001e078469688b3131e011c443402180422bec2d3805b0ae231a409d81890cf2338407a81cd015e02640b090510b6e40ba057c45d08b6013404a8945128e252c1c384048043020c010805b047e0a042fc842b062e0262041c04d015d008602680950042020a057c095010702344a2402181ea016c203804d047e2e7c2fc802101fa121c05981230ad202bc041828f14ee335455740b3809a121c11f85e500b617e45cf82d50b4e168c230845d08b6043444589bb11fa270c2cd89bd080a02f4198855301662d24833823504422a52086c04d00b611742028445090e08fc2f28b9f080e0284086810f053607840a4849b03f607e46ba410f91e6262c4c18aaf037a0cc42a9870f0d3a14e41d98bb6821b016c22e823f14ee35d207ec431083e048a05ec2ef0141008611f85e500b617e40268b9f1be20b5404a800f11ee26644d1899d037a154c19c80bd0a7211440868021110e08d434b80fc817b013404a805b01ea101c4c8845b024615a405780bd0292368c14781811ea900860268b9f134608fc2f28af71be2118457e80210246263c4b98569064a265a086c04d0bae03f636f89a081eb016c050804d012a169c17680fd01ea0b54091899908ba116c4c78991021a05ac469810f0902473c4ca410d80b603f407a812308be168c57d8ce118d20624301813b2342090a07ac0a105da013404a805b01fa169c07a91e701320a044a240f581fa0284176810700b6013404a85a70a6204444cc809909c213f428185070a12265c4ca898f0756267c23984410bca059c0b588d3021a03d432686331f46461c898838d1939059e07e80a105da013404a8afb18d206244d1811f048103f605082ed00b6013404a80fd085604d611f8944824f043c4ca40fd809a025405082ed00b6158c4cc80af0ade15a408385a701fa2be428e8f9b06f6150c463916c81fb016c057800f009a025405082ed0ae223dc2b189990ad2041c07e8149051e150c7cf851b2355048e04c843b09fa141c1d54111809a003c2d1858d0a62325a07ac95f11e205cc4b540af8b4e29fa02dc05b011b013416c8b588107028402680950b4e19e40a481e1010625fc0c3876f1205020e050804d094e0bb4423405b809a02544a285a3001e02341f483e5009a02544c9805b039a08fc6f89001125a02bc300808308ca0ca2057c00f009a025476488f70b4e07342b2834b0a6209fc8f3888706ca02bc0b84083809a02544cb800f0b4602341f48ec911ee06f40e68df1200224b411f85e50142169c4d181230e1e0ce44b98679029204c432d86ef1fb221d410d82910105023602680951326016c2d3800f011a23dc07a8533045e19f42b289971346144409189730cf20524098865b1e1103d60268095011a016c09a84fd022215ac04c89450ad6013457b87070696199417a80f48223016c02680951332264c007808d11ee15742d385a31346144419c823f1be2048c2f2860112e6098c4368873242a1e140b3812709022174088810f0db6257c46988ab0361098e050829d242d059e08f8af7009a025407d80af110e2bf452883d9177904d604685a70906049c0a481350246144209ac1350b4e120c04681270292199c288823f16be29dc1314135811a169c2418127179a1442046c04d012a264c02d80a10b4e0924046813505b6287491f8997068a25cc221829b04d63c2209ac04d012a09244cc805b011a2bec4d189930b4e04ec09c81a3132e19e44b9857d0cb6059c09a8dfb2311059e7ae840d20c904d657c851d22d902362d381350276120a02dc04d012a023413e816700b62512124c04d0ace14ca0b3c5a3047e013c659405b811a09f402d85a3049218240b3427d809a2bec0a1866d02810926050804d05da0bbc8338f5f081e25320b3c0a1009a0bb417790788247168c11f8df115ee1644300408d80b6013404a800f011a) (ReplayFast.packedGroup 6 0x1160108047075a013404a89970dc6003c2d18531133201fc2be80450132108c09f8279132611a41cc898e808b012402081cd07b501060268095128a028402680950096013404a8045004203144c980bb110e1134056800f00820c1471491c71166012448c899f049a0c52020c04d012a011401080c5132602ec30789a3008e1794056800f12e6013c57780570132174c4c78041132e1bbc697835a8083013404a80450c1e268c007813b008222ca02bc04d012a011430789a3066e008406289930176221c22681c30ab6011c2d186010e1e1794056800f08d211944c783e5132209244cc853903060c942798997027622c2027c04d012a011430789a3008e0084007856d0ace06b44cb8c710cb61dc2022c0470142013404a800f11ee01144d185110bfe1c1c1a5856b0aca265c0428bcd18e225cc098829d0ee10116007804d012a23dc0238021015a1b8c027805712e60acc08f80fb0f021d8402280cf058e10dc04c805d132e050c28480d680bb011c0108437013213840268095085e0b544cc8435023e25cc00781cd093604f427d84bb1166267c8d1857d059a054c15191a4808b003c026809511ee0084056804f00ae25cc159811f01f61e043b0878506721c3c0de8047039a0d0c5e68237055e35fc09e836900920b3c48c88b3133e257c27a83d5044a29bc022892d11a6221c04d822a80af003c026809511ee0ce42af80470bca008405680a1053e03ec3c2887304c5013e007804d012a23dc19c855f008e179401080ad0142485c439878501f6012e08f82b314ad011e010804d012a003c02389970106013c4c981a300ae020438189a300ba012c06789730292196c80d90030bce0e644ce898f08d233aa02ec04d012a015c04087031346011c4cb805d01ae196c0248e2912e5017602b804d01021c0c0278095132600840e6809703560d544d189450bce01744ce4097809a020404a81b506922512040c057009e020c0268095008e265c01080a10b4e02044b980971346196c0578567035a120c4cc81872042147480740af809a02540238997009e02044b9802100ae025c4d1865b0346264c04180a1039a05240c38fd92042400c083806d073602240ee81df2115025e026800f0ae61c141a580ce80af013c02380210b4e003c02b80810cf215cc3808297019d0206010804b035a016a02bc04d012a013c4c98047004202b42d3800f0102268c33c804b068a016c09c88b30a22122c904805d110e015c48c4081809a003c3848a292465013e0238021009a169c040804f0cf22e7c2b78a93069a0b1c07a8098809f013404a808112e6020c0238997004202cc4d1865b009e10b42b881490ee1013e0268095008e265c04089730166268c32d85570e1e02bc04b8021015a0b7c4c784e5017a0c6404c82d5088a118422f845b13322514443899d1322013c0e182510a7220b205ec04d012a25cc04180470142169c2848501028a11fc0c39021201e14c421c40b38ade1c0a057c04d065a0cdc54989a2812f013404a8081133e011c01080af012e0522057c04d012a011c4cb808112e619641608407010602840e681871fb2406c810810714161e5c3cd8945104647342d880f70bd609bc44382750241020602680950042020404bc0c51289020614784070106013404a8047132e008405680a10b4e003c47b855901022a4c4d180fb0f02201404286531706012415681430a120c641b782d5134a26642be8aaf006a469c272810b096102165dc82b28103013404a80808107013404a80470142047c14d897300b602f416982ad01030d0c4a2405b8566169c43083450ce20124156404b801e033c1a18296808f013404a80470ad6268c2b68569128a0a5c1b1858d1326012c2f3861b1339012e0268095128a011c2b4856d052e0d0c4b9856b1346003c47b83390a96008405680a104c621cc14d878501f5011e0268095128a00840258099008e11b423580ed01f21712023c04d012a011c4c989451452268c01080ad001e2bbc06488870356037c09d805d123222cc02bc99d008a179c3ff404780960264222804d012a251451489a30e1e0084056800f06320534230845f08b60ee4299898f110e26744c888f71332070c12885390672157c02388b1009e20b43e287490efa069c0b588d309d6049a027c991039a0214116892c808f070c27980470b121ecc070404b809a02544a284fd09f613e4201804d012a003c27e88b3128a28a44d1804b12e601042d384fb0ce613dc01085a315de13642458481052e14cc1af80e907c9012e0268095128a0d0c31e829709f6053402580af0559012e27d814d098235fc2e340418142013404a84e1097e130425d84fb09f214c44cf898f1332195c025804120a2451c28e9132809741748b2851d22ad010615f83b501cd00860268095010204d4010804d012a003c04088b30082015c041897300b605344c78569009e169c20d809909f6251457b8b9f012e012c33982f88107013404a8081008207144a2408180ae126c020804f00b6101c050804d001e078414d8a97090e0bec20c8323047e386a02bc041009e008402d80810ae210ac11f805700b6013c040842b047e1442040c041009e008402d80a1009a02542d3800f16ea02040418471035e11fc2858151076202cc459899711ee264405e898f09d2156422783871f72))))) (q (q (q (ReplayFast.packedGroup 6 0x126c0c989f4839b16dc0e2c5b1225d070e20382fe837f16cc87f40d1880e034471141bd8b6e06de2d88ff4836b16dc0d8c5b121b1046e084848508e6046a042c057010903d62db80f4835f04047f14085821e021207ac5b1227502162e78381010a00d42db81af1da63dd400d825711aa3e4407a8f8e835f16dc2e78381035e3c1c08381b4835f02142db81b1006a06bc12e81070202435c7ee8a7b1d1e13140ab82c921b207e423741b18b9e0e0408481b11e0e06d61bd810d1e3906c6084803504b906be0fe84a2835b07640ee920c8357129428641a58b623a920c3c027005a39420a3c067172502160c381a5028e005c00f85cf0702116404281a98b6a3aa20c2c0270309051e0c381a506da051c50386c7010a0b8c0c2c06d030902161b683bf0b26023c04289e4834b061c36385cf070206940168459034f16dc2da8f8e834b051c08485cf070211642db85b504ba3c6a0d0d0e7044206820c4d119044206220d0cb171eed062658b8f84830f0e042e784590b6a16c48ae4185a38a1e3c0c1c79d03e60754109416b805a2c5c0ea831c82d300b418e41678b6e05862d8911882b716c47d041538b6e446a0a4c5b52239051e2e7838108b203f40a386c70702173c07d845902920db450381530f9a2e9c807414980da054c08387cd237a3e94016814882a716d487f41518f1232420a6c5b121f50526396801f00363c5a0a3c5b522a9050e2858ec08277217409d8d1282830a740d2413f80e2092a09ec10b02063efa09dc49b041d04e64288c1b157504d62638b80825f467c335412784de35ec3d586351001049620580e70fbe3282091c6830c3a048c30e80ad0b1e134c2fd818a8247163c2698b8282430e5401e400f801e2c8208ac00f034104460078e16821f003c108410d801e492a07ec00f161903ee0078c2281f3003c8dc40f7801e1cca07ac00f0e7103a60078c548027003c00940e78816037a071c2731505038600783832496125442e86ab1b65037e4118d4e81af1e3c53040cf83ae2eb2040c4c90101010602083aa8197352481240c79aaa0bf2062c3af176902fe8cf81f4817b126c52640bb8992397476040b9805a0df205bc141157a0512057c29d175a1cb4139878f015e07a2059c20717d61fa4632897b01724542057c1f903e902b600787348143159435885328137003c2d54091801e0e0c1bb87390d62062a02ac00f13ea055c0098a4d068a01546ee82af016e04541b88091165d025e2b389f4811b07e4646407f80fe411a042c4fb0529020e0168d3a8103188472e86b4808301041d4407f8b5e418202ec4d30b1e0a1406089f480b74674205883c80af003c347404f80fa2d34244404d85de4762025cd770ff101262db90dc808f405c2d78ffa808b3fec2d9901e808312dc1b740218b5e2a02007c08d009a02544a280a1009a02540228973008e008411b804100961bfc37e85a700ae36ac0248087060617dc4ce8715001e013c05d8887038602b42f2805b12322ebc38d883880b705a436e400f809a0254023804b0bfe264c02b89970aaa010437e85a7008a1bfc6d589730bca0084056800f11ee0cd409881a90f061fb41ad898f0a0a472404c4057809a0254023804b0bfe264c2fb899d08961c5402086fd008a25cc32985e5004202b40078665133e0b0402b88f7019206f42ae83350196263c2a884f1108621343d2877d103a10540d383c90a1e14cc4cc4057809a0254020804b0cca267c02385ff132617dc4ce844b0dfe194c2f2800f009e0cac30688b28097013404a804512e6010432980470bca00842d3800f0b46268c33c86730e1e0cdc0248945046e08e40438303009602ec19580c5110e22cc4c98601243216ec48c83a7057e21d41268b428097013404a89a3128a01142d380410ce619e427d8973066e194c02385e5004202b4050800f11ee078c2af80bf242e264c439878505363512022c0410ca6011c2f28021015a013404a800f00960d4c022899f00ae19b431e89a311ee157c4a29217047221bc439878501f6047c15682d316aa22ca022c041009a025433380451345015e020804d012a169c33d867100ae2e7c4a240578082011c2d3867b0ce21bfc0258021009a0254007805700b60ab406782d10bee2464127899c80af013404a89930082011c2d3867b0ce21bf44cb84e70096194c2f28021015a003c08f805d131e251402781432392141c04c404f808e008402680950bee02ec4ce8251110d012e0208653008e17940268095001e012c4d18667133e015c0c2804e80bb15541cc835b100e12ca02bc04d012a010402589a30cce267c336899709ce008402386ff001e015c156814300ba033c06385f507b2170a02ec0410ca6011c2f28021009a025400785ff0bee264c064899d07b2112c48c852d0595015e007804d012a010402589a30cce267c32980470bca0b4c027c8b3128a17fc2fb8993133a112c306404b8082194c02385e5004202b4050804d012a169c00786e30e1e251411c8045133e19c431e88f7037a157c19c921710de21cc92e87690f0a03ec08f82ad05720b4c16787c31166257c13b86e6808b011c010804d012a251411c80410ca61794056800f009219a41568997023e155c02281ad11ee0ce462740458dc6011c010804d0b4e003c2d18045090611fc299850106320f9420484650c01) (ReplayFast.packedGroup 6 0xf0c7cc40cd806a333c0668be90fbe0ebc24d919f049d09d6083826b8e5a46f2062c1f90189054601d81510442072e0e58040844304940e641518442031c2db8e9f03fa009c0a8911884430884092803b0b6e059c5f583c10222101c0208f17043e1afc1fa912e83570fec0888e9e824b06ac0928263018d06ae09280c7044201bc28d826b006a0e8c0d585b1093609d42db82411bee44ea13ac10900de324c3f381a50b6216dc89b426b8442049406385b10b6e44645c88731170d088602e81858b62284a092c05d030a00ec00d801f21aa06dc8698f0701f21694024801f018e146c09290db04d6437c378868321b219cc110828f23dd09ae15b90d8836f04447834185818e06140368035238a1e742db8b9721b1061602e803b018e061427f40ad8c3e02b20c2c1b70b6e061474741b78a3616dc8698beb0222101c0db8f0684d30824903425b853a07748f7424f977a2aa4526403b8076031a0dbc21f04b505fe2e586230de22ba40bf40498b6a01220d4cf750b5e3df20d2c40b1b2d062600687e71b2d05be20787a282c316bc8b34153881604e201dc03b00a503ae79f85af1e8d01e60d48383027603dc753403b807601e400f8017034900ee01d818900ba03ac08384fe829716d42db9128807703ac03c803b00ba04040a581fd02c205bc246862702a607dc8f8416f80ce00b4207816f1ac105860fe8101005a189c12681f702a2401a0a5c1010c4e052c2468160829704040a5416f8f1e1d1c3f280b502de29a20b0ceb503ee39a20a5c6270296103c0b9414b9d5e07dc73340eb829a01e407581fd02d104ce86d81178b5e4412075ce8f016f16bc74a40798076017403c80b704d6007c0338117081a09a4099814b0536076463a878f0e8e03aa0a5cffb01c205262da8ff88267103412781b6822f007c08b826902662fac4f28407098e0d1c7fd4133a23e03840a44117803e00b414e827502c203a45f589e5022e15a421f846112f6299c0fc814b03ea1e3c3ac85b102663fd213ac62703ee0582135c14d00f1094626389e4819f1c7c8cf829d019e07d2127c10704a1070e20783468333142c1a8414d820e019c016824e822f189c4ff40b780f201740cc801f022e041c05b41178332007c03c8107006e01740a68116833301e401d802d00ce041c391879900ba09a40e180e1033247ec4d341c3820e019c1bd824b201506861c18340833300b446a831f201101e603c803b00ba066400f90d5081a09a47ee82ff21b1066603c81890076017403c82691fc22c6c24690f2831310340b9c067005a05ca03cc079007606640c4801f17d63f740e190d8833301e400f90d28313189c76084c902ae051c2938b74828f13244fa407980ba00ec0cc8067005a06245f589e5080e12dc0748c6100f206840fc8175028d05ce0ba822d011205cc55d418984d216dc7f78101031109a631383830026281403c81c7078603cc7cc41998c4e16dc88a81f717d63fc42038a74807700ec0cc826383ba077c51b4199833200ec12ec01f1ee909460ca875a84871a0c0c58acd0ce506660d6803a816f0e5c08b82ed0a860a3c14d8ff102ae07ec52691ad016e449c2688afb1af2172c304845f087505fe37886230b962dea0b0c01f02c1056e0bf879909dd053686a91151d422e9c1428ff0822f43541bd912a8077053401d815a80fb0fe486b403b80fa053408b805d1a3e00ec01a840d02eb05d48eb80b502da05bc6c341758f2e1f7c0ba920480fb045c02e814d007600d4206807d045a05cc1fb403b9a3e00d487781070e3e095c8b686230b6a45ac128916900763664097414d822e053402e8109048601bc64987e70ff206646cb840b0b6a16c440f8fab1f52126c6fb4199848601bc01a851b035616c47d6414d80ba045c0a6819880770ebc01d883b080e126c37485b90d4909465888829006a019c38f84111a7e21445e4828f0936182c2f6867883a30a3c737419982122c443d7879d006a47ec18e90f116060bb40e8826e829b042428d8b04822f045c0cc815a822f01740cc8d1f005a045c0a6417582ea32820d0cbeb13ca25ec2b480f3087d06660cc80538b6e014a0ccc1a104a20dfc2d8810900ce00b400687e703321c9c8f4811721b2441459c80f7220d094602e8067005a47143ce91fb142506860848067005a0684127c2ed173509362db911484930a3c8ef42438b623e72120c5b5227102165a8801d2049017607e808500ba0c3a042c085131908e60818e18846f40d4047903c8197042c0828fc880bb08dc02e80ca846f16c402e85b7209508d614d84a7152d08be2db8f74845b01a40168744845701dc00942259c1a424202ec10f00b9086e3e68fd884232e9c7e6420f97ba3daa0fdc41106ba39bc3b9417188222abc58e828f0675017602b81fb020e02142e7838100ba018c1bd810d01dd018e7b1801d1d9d01760fd808500ba0bb401a8063238a1e749028171160503be84e801d1e05017602b805c80c3041c03680ee80bb07ec083808500ba3d8c8488ef700c20fec5d38fcb050a0dec84e4061810a3d8c083806080bb07ec0428381174e083c0aa801d1df23b7c009805d0f9a3c0a030c0610f3a37fa107c08500c607ec08385cf07020bb43e68089005a08343118f7080c7018c0338ece841b02b408690aa83f7021483f80850865078e2d990a883c3)) (q (ReplayFast.packedGroup 6 0xbb459f828f232e064c413883480ab13241bf80548627023426489e480ab051c5268d13238e0152182c045018e0bf4099c133003e006473e42fd85fa1f3484e80171d550bf600f80190f9a3a2a099d07f002e3a3a046c2fd0166023409980451c92006479f42fd811a04cc0228f3b003e3cfa099c133016604cc04690b9013d0b7e7ba80191c9d0b6e00c85b31cad0b4e13d8ed3002a3942099c08d008a001406381331ec63d847b98f7105e247741c987af058b1f940d94133803e3e440998f7480c7018c00f82c483ef07dc726801f1ca107de00b80191ec50236022808d03ee0b4c05982d99cc200647ee42d3811a02cc0fb808d008a0b1e0d482c39ff6006473641a9800a000414e81a884ff108477080151cc507de04680b303ed09e686f801d1e1d07de04681f704f23a3c85c83d684f302340228019217248da124c019003a38da10ece8f002a3c1a0fbc08d008a07660028001053606a61198b22833316b48a2418d831a3ab400e8e46831b005400c8f1e82df39d400e8e32829b0534755801d1c89053600a80191e39050e2d68f18811b011404681431f92007c7ee414382863f6c1a78fd88287007c12d8ffa82670a6c00281d903be29640c640eb9ac64272046c045011a03ac0d6907e81d703ac094c19f213d03ae0cf825b228d02361598045003e0234847908d054a031c04a82db032a0bcc5b9408d803e067c13c404582520f240fb8045011a03aa095c12b16c104a6022809f813e3e2c2d68f8e813f16bc65d408d808a053404f8071029a023402281a8811b02343ee409f80e20b746cf8f74808b027c02284c70c4e01ac094840f06a2142c10e83d08253027c0228129091a072480985af05f904a602284c7013e189c0998249033204a2099c09f039212347e1827f026502d63c78b84808b0b0c04f862705a6011416c80b50286041c0408fc4828744347f5814305bd011604f82d3060a072402240b580d600b400682c70fce02d40b7901707de3fea182c2d305b30b6408182c885b300b41be878f170a0b6486f42d385a60c14040831305aa041c18acfc10b5e3ee2189c02d06fa1e3c6f082d4860b047c1828103059e16bc1664305805a0df4181c78f19550b4e169809f03920c0645682f485a70a94169810305f50b0e246809e8493103c035802d06fa020c41482c2843b08743ef86e3233e092433c42fd8c4a02ec7fb42df805a29a40cb87df0326467c5459196816b00b40358723243e020c05a828f0326465a0fbc62103ed027e0c4809e857f101c15f409f813e0b7c17e808105a90bf616f82fb9b3e48da16fc3c905be344c42e84c30a650b7e16f82fb05f90bfe3da8e2885fb041c1e942fb85be041c68042df85be00b41be878f1bc20be68a185ad22750bd67fc85ad1fe90b7e2d785b323220d3c8c742dd8fba07e40f4827323fd0b662d782d3054a442211cd13f0b5a44da10fc5af20c505a65d98168834707a467e81ea813f027c0a6806b005a160204fc14d013e068c91b41e58b5a43620d1c02d02060df43c7806b23fe09cc14d81030345027e04f85af2216087c81d409f80d616bc540809e834700b40f28b16829b068c020814d1ec2068c020814d027e072479d414d80d600b411c81a30082189c0a684c70392031c16c8fc91faa32f4083840f010620ac16142d9818e01ac016804102020654391921f016a0b6484440b580d600b420780b485b3031c080827f85360b4a0a6c1a3008209fc83f814d018d09fe0d1804104fe189c1e481f7062509fe0d1804100d609fc125908c84ff0a9413f82d2847312340d140f581ea0c2a110c5af231d068e11082410792131c0d1818a844308e411082d7836a3d82110c239048202040da8220847308e402982768473090411c808105ae0b641a78fda85b301ac12542d79fb2067c86842398482020403585b1047200b40678103069e406211cc08105ae08e481042d7810232740818046825329a40cb87df025234e20a4c2d70b6e052216bcfd70b663f2a024c04916cd083e0d3820e85ab109c7ee41a38c4a131c1bf809b034632c416042d380d6020a12fc58b096e097a120c3fd05a2090484b42d18b6616dc86142cfa07604047f242cd9fba040481942cb9fda040482142018402437a164d1090b5e437a163d1410b5e4632160c56f0bf610fa15fc51f156a0bc43f191cd10aa1a8a049c09303cd0ae6177831a81670dfc0598012856b041c06342af979e421a156c08f07c50a8e378918a852f18745fc412187160482048c091243504f6083813c84b3042412c415582aa0fea0bcc10902f1073e12a82d68083073c02042858032484a140c5b1227909fe081843284fb427c13cc5af218d09de5e38f6a849f42648c1909c84433f248479023043f0bcc45441898c4a397a037c06f021206220c1c71f0e5a467c0c141c7a1e216bc86a41b1974e402a0d5c07102a307f400b87dc824b1f740eb91fe80f3102c54b404180ba00ec063812502a206c400b801b003e000c0008041035601e475041ab8076054400f801b018e04940d8838301f203b47708ba71e0d01061c181ab01f23c4c1e080408363007c13190d682a316dc1108151018e071c08381b0838f00d402e803b038e01bc0a985b1091a44da0e3c1c7020e43520e3c383006a03e4036872d0f3a3c5410f8d1881db189c50281c701da) (q (ReplayFast.packedGroup 6 0x27a01cc03900423d4c2d78f588073008401d80391e7a03f47c180b305be091201cc021174e1f347a6402b802a311a010c021005600e431280bb062900e601580fd0072363401d83e11bc20d3c3c5879919b216cc10c872920f500e601580fd064640ca015c023011e08fc01080fd08e20e5c04a80390102194c2638625017600ac0588fed14160bcc60f8b6303021e5c0ce819b233e12d46b0880b057a1eec15340b18c4a02ec263802b0ca6019c011808f047e00ec2388397020e0bb40168b3f00c2307c5b1828f052200640ce8675096a202c451814f14e602cc170408180ce03f4011803b0256015c04080d31e1e444c0168a0b05e61e5c0c091d7051e465c0a3819301623a6a069c03902560204011808f01a60c6408b40d38046023c04080fd025600e401d80570992025411f8f110386034c60f81810cb629ac3818c2681a700b4033816d028e30f474e87470163034c05841c3804600ec02b8f11003a00b462340818256008c26480fd012a023c11f802108e20e5c08382ed0f9a150c60f828f232e183c6138557096a1f04439808102bd04ae01c80210076109c05ac10705da020e01681768073008407e8023011e00ec20280390c4a02ec7ee802d020e05da01cc0390106436c15090e08107041c3e6914701030c5c64e40399ff61f347ee402181fa008c0108625098e0d440e1847e80572bec91f83450cf1008607e8021005641f40cf9040805703f40108039004600ac88982f3174a015c13c402b8202019c01580810e5a02d2040c1950202047c1598095003a0a6c0408a7d0a8502060e982ed143a2dca01cd0df033e451a010c3970076008c04780fd023e0204159823f007207241568021046e0a9403485a1182a04ac0414021812a0a7c0108c10855b007402b82ac839300ac033810103921cb418141c9832a00e401d8023011e03f408f8081056608fc04a8019003a07240598e9d054a0bcc60841c9823e0acc04a829f03a6072453e860f18d248fc62e8c670b160d8432a8d130d26318a0e9c02300ea0bb45b98c69149210942cf83e8807303f4011808f1b1e047c50e849b072e00ec04082b3047e015c0e98039046f410c11b82a50dca306201cc11f004600ec02b808f01fa0acc040849b143a074c03482ad003a00e2156cee7033e3bca0e9c195039200740e941c9812a29f41528b728103047c159823f012a0204202860f143a309c608865b183d00e60818021007103f607e8022832f311c7dc4081847e194c15683048047008c0cb82f50392008c040832b06e60c7a195c0230312402a040c2f50392008c19585b3069e3f8404090f486570bd40e4832a85eb07240118ff101020c920e4c03b004602cc0e4832d0662067c17a43319d7a43e4034801904950cb60e4802305b10cae0e48023201a020465243298b6616bc8b842f58b5e43c20e4c0230392023401d80b303920b8c011807f02020bd45d38d931d210c9689285ad22510c7e2d7917285eb2e9c86a42d9a1aa067c89642d78032007471e42ad80d206a41254281a13e007478241c3855a0e9466f81c2807700ec04782f481df16dc140403b81de00ec86d85b7211100ee077803b05ad09161798ba4807703bc01d82d9211e09147e4818920460c648464245a046040418f908d054a091469f840717d604ca18fc3510a16115a16cc0ef0369070e1dd840881df0bd401d81c301de062410040ef85b203bc0c4834f205d03be016810705e2469c14e8057031203bc64e4319904e0c2216cc18920621f3486841c385b206242db81c285b316dc16c803b035a062464e810706450b6601d85b705b10c4e083831285b3062482987cd228d0a867ee840521be0b64150431385da326217ac023058e008c0c24039805600e216cc40723050b1e84982498b5e42c210ecb371e2a006c84941979f0e16bc7ce408d9fe216bc803403b832e023407e80c700460dcc10e824906a2142c5c4803b04a30bb4841424980763d9a10ec03b1f9d065e07e8023011a09440209093014b0064740408d81fa008c063804121061f3485a40559ff6007c7ec404584920872011c0a5011a015412881c9008a0d4424682df0a160b6400281970032008c86d41979d2e39cc0ca8196814b023402a82510392131c0228d1306a2142c24680a505ea006473585b31cc502960528e4b00320b1a052c005014a0c4c00c802320990c4e7618e74814b000c0ca829b05da02920ecd09900323a1a02ac1d901660152182d0df20660a9469941c39f221f347a94055811a076424680450386097402a8305003e42348448fc9081e09140634305807641fa12ec25d1ec1070e0ec808d091a01540e180410403031c3e68f708387031c01d821b03861f3486441d9811a01140ec82df008a07241008f3f058f2e9c7a94201803238720ecc08d03920b1c0ec90d9197e08020ecc2c7060a01140ec8fb90f9a0b0a163c305011a01140e482c70032000c000858107ad0b1e0ec82c6811b062404642ff9a263a2216dcb4104322c8a046c31305fe011404684c903ee0b7c68982db1f263d4c42787e516962ad217fc31901660c7a0a3c4c9028e0bfc526431f808a023418f8325206643844138aaa864b0c5c191d053069e414218fc045011a132400c8d1307ae006418b8e7b069e39e218ec16f002a3ba218cc31306090c5e00280030002) (ReplayFast.packedGroup 6 0x18a03bc19d20fd018e83f909f05de02ec346829d0073142c0e9909c800701dc124807900ee00fc044810f003a000c6fe8367010a018c77a87ef1dbd000e087815f000a000c0008193082200e402a91e106ba20d458c8131167e408a02ad0310fde423a01ccfdb1f923ed401c818906ba052402a849b0121064e79d8f73033e0972044c07903260724044819a82033f247da83131e7502261f991e10202037c04441019f923ed479d81071935037e0808103204501e603b803f0706037c000801900f23a0410e80f9018e3d9c12881c480f300fc1c1822b003a069402b80631dea3b940dc82ed1e0601e41ae83b70501069600c81331ce20bf426582fe81bf037c841819d818e00d403040df81be064c01f8035037206940ce819b80ba066a0dcc1570996074c4fa852516e90696846902f06263dc20ced1e100f23d843e68f508337423c8188f73005e0c4a0c9c137007d02f601a80bc81bf037c8418e810052070a06fc077007e04dc0c991e101be39f48118f61076a379450540df87e600d404481071ea2104406f92048327064c02e908e832700d402e80bc826f0e0c11540bd80c240c203cc411230501de01f909300f23f2c1c1907f002601dc81287ef1ec501e609b80571dee019483f8079021e3d8c81282ed167e02f41ae417d89360d7209bc13702bf015c0aa40df81be1e5a09bd07f1cfe00a4030902480f3041c812403f861a0c3c0af80cb007e01e409b8071081600d40b680df072605e63ef8cce826f01e4219817900be01a4032817d094e1cbc7b38efb053604dc072823503262fb20becfcf00ae3b7a03ccfcb20fe129c14d819f00f2427c02e909282f316bc0f78fd282bf0c3c0cd840b00e208dc06381a50a361f7c3f187e7233e208c3b5873102f2057c176882108a605c60e8817c819b03341c48170833700fc11b819b212600ec84180c705da067400091a7051e0e3c1ca8a4d093611d20cec03f006a07020cdc03f033a10cc01f8237033a00d402b819b037200740878ee51d9e0bb420892050f2e0e3c709419b80da066a0cec23720fe4094176819d0002043c7b181c5882220d40f0835c833b015c77b819d005e043c7b1419d85da01b43918799033a425a0e0cd9b1b3a00dc391871f0f32467c8ca81f3042602241978291048e07fc18387c6837300dc391871f0f3220948cf805d042646540f985e901120c1c1978291048e0bbc0ff8da70f8d00fe01f830c81af035c0dc40d5878e0a5201fc03f01aa031c03881c51d06070473e41c58032102c014828500de041c842416f881605b60388cdb070e347206ac03f0816425473f8029018e069403787df2366467c1ce804303e500fe01f9093215e3a04063803b005200648e2879d170e420a01fc10f038a0fcc01f821b1d063da41f6902b076a104406a8b1d02de1f4c0b682b0843700fc0e28237043639f47268e7105da10441899205071e2b0a11bc10917c9086e00c83f3043500fe0e28e7f1ec6409483f841106260bb490287972366475c01f421b8e461e6410d902300ba282c847421b8e461e6402e8b872062478404440cb819642140818fd0841b142c0e9c4cb2435057e038840b1b2200d4346919503e6282c10991bf0bde0b9c17582bd048e1c840af41cb8a320c6a01fc39d007e388a0e4c02f00663cea0e2c02f005239320e1c061018d0706176851b0d1906ee5d380c6836f456406341b185da031a0d4c065033a0054900419d80ca2cd20cdc0651dc906262088308830303e477c416f8822019c66d40cf84b6033a05fc0bf0f2d053e016872b1bc1051e1778082826b0dfc1cb85b3041a188c605412b853a1e4204cc29b0131045e0168de103521caa025c04b0166031a07ec86b0429012e07e804b21aa16dc0599082817b0a3c05e404b81fa012c3e68117016603f454783c4822f02cc85a40ff853600c416d404b8b6e010407f80fd0d2244b420289e50936045c560804b2251045e07e804105b21f347f88123225503fe07e8021224603f401085b7016642ba07ecb470166008407e802117bd03f60e2909481af0e440e040b18f6247f463d81f4810301047e540238b6616dc8594021804600842648cb1140e133a023c01902dd008e0c48022804b16cc2db8f008047008c164802305aa008c010802517ea011c2d785b71b3e42e48434047a1b216c42d6907f21724372012c023008e02c401290f914c21e2c3cc8a0b00fd009601180470102045c03880210046011c0408031054a2984308878f0f161e3410c87e5104a20fc06b823d14c21e3c011804701023a74165802481af27945f5849b080e06ec62083eb07e22cf4788408188aa438486d8a6108021e2c24d88251b11011e05881c70082011c04080710b5e0b3c74a802501ad02060598432808f00c4152802121b2184411181b680730bbc1768fc68047008c0238023007202c404081b100fd02060208ba7010204fc82880b3003239e205dc07105de0a646638b3e8047008c05d87cd202902ee3e68fb8804702c401187cd00fd008e01180fd0b6e02ea07ec03102060a74069c405234d02ee14e8099010102c6010825f085237ac1d48beb098603fa04cc10300622c8c10c86108103031c5d3821a807701c4036807e80732e9c0cf907c8047072c010c021004613245038cb114d60262010c021004600e407d808f026a)))) (q (q (ReplayFast.packedGroup 6 0x16ec66240df8216037c0adc09f00d2045c17c40df8216023c1728083013d037604786f10b9605c40288609080e2c1c91a88e0811f1bc431185cb18fa05fc0f5405185060cf404781cf00a2079a04cc1a90132037406f85b322a9037e06e80df021e064a06fc0d901bd039e01380191885037e2d9905a81bb445c06e91150702173c086911f0f9a411206ed04501b3146c1768b8702b6037204cc1a901ce026201fc035081601c461e87d50fca00fc1ce40c3821600d405880c2813306dc1ee821f021600d40e08099021e0ca204cc10b081601c4666809901b2037c80b8f33040e12f20dbc1bb021e06da0e0c01d00ca310a0b6c10b1b05039e07d81c1043e039c1948ccd1991039e01a810b0652039c20580710fbe05b41c983cc838303ec0db81bb98da44ba0dbc1b70471010e0218bc2836f042c6e682ed0363412c666807e8353027c0d2c19b033b02d4680419b816a0f4a0cad1fd0e6230820c9c5b32299062604c830082fb00f4700911c807b16cc2d69118805f042c017838f007905ee01680271ca905d601680271cb105a60b491b482e70bb4083803505b505c61af8287011d057e01680271ca5054e0878e5a829f005442781070e59050628c91c0826b0a6c7ec413388ee009c6c240ed83d607a410c81f9241903ae034814e81af16dc09a40d18c3a0a2205dc03302a502e60768280814b011c18e408f85060dd203cc3c90095016e31081728093287c06b400584ee001403c830e801b173c056400581760894006800500ba012c1868049011e103c2ea811480930174163805b018d0036006827d0092023c0af802d23c248143cb91d7233e07cc0fc8beb01a225ea047d09300960292024c23704fa3274157400d800a0f240258049046e0032024c13300920bbc047400d80d600b400687e7017214645348c9d211102e686580b9211d023e02481cb03b100161bf824101ee023c0348079000a42dc06391a30212322c3ce879b0eda1fdc8e68ad1090a05048414005811e090403c8175018e468c0258005026603ac024861d02e2134c15f858e82eb023c034802d00f2031c8d18109009d02e6207806b005a326409f80b9029e08b441482e90bdd03ae09987cd01d505c60998b8d05da05d208ad09700323a1205dc07901760c3a01ecdcf072600f205dc0bb022a0abc20680d90615045612080bb02e204540bd8115211e01ac206851907a21f7c8d9919f146a0ebc5f981f90cd50456085840d022a16bc01290c6822b338c84f402580d6103401240bb822a0174841811500ba090430f80030b96042c0be90b5053a37842a1878f0f1a0b943fb883f017505f608a81718482187c00186f10d06090c3398407054504560b88115000505ee8478357211905e6312809a82eb019c24841738706026a03cc02102e6000c8488003004205d4856805d2142420403c81e282eb00842388175215616cc8548d132102132c0cf816e82eb00841a7908082e70084112817307060d040b98175022b090408a82c682eb05cc3128383081a0abc13e824101360a6412187970be22f220b9c48d02e30abc07a834f04f905be7e880211f99054e2568849195900be206802f02d90506176817b1be609ba09dc51905de2a4209cd0d7021240ca04ec6830c42192404e86de826301b413a41218ed6473409041298e5a08143d791ba824347a408582f10a3a2b040b8827082372b4408d8ac080f3429c03c885c8037007c00d8f12823f16c41324077803601da080c065040903b600f801b1e3d037e89d918d050a3b12066c02102cd02f612690a08177129440b40918b5e460203bc065240201da044c003214502162db8002810301c41778b4f0f5e1eac3f291c10c0e429203bc065155901ce17981a880df12b46eb857880b7103c016806e80ab2f8402540499bde427a01fc387199d003e1c185af001e0b42014c38301f100960908ab880070c3401f800300520124012805500b601dc038840b00e6031c0ca82f7163a475c1c4817880ef3f2404080c680e70724038840b0272037c0e4810080b741fc03c8c090936206c3e98c5b212d015679d81bb1ec1012601280290392000c038803f00e601dc0b78193009201cc205805505de0e4c6d1405580aa3f6a014c029023e0094001840b007e016c0448f61010a074c28581b6811301c420580c7010205cc0668132810b08047b0408180f20bb40be8c0880b71a54038840b08e241fc7b1802f00f2302424d835d237e2fa48ce805b06660bb429c87d30f0e2c5203cc50b03620c6a014c003004a00fc205802900f200d4038813b041e07148f08d2280f3047c205807903a6142c65087df23662bfc7268e8d057239f203cc079026607dc00c8e8d069e3a2a03cc035081605bc03c8aab018d01e60388f73211e43440ba8140805341fc84f8f6305de093c106831a804b000c01f8029006a00941c180f900e2020403c8153003a3bd476f917d018d009601a838301f201c4040807302de007409d80248103031c06f81071f9101e604081bb20fd01de039807102763684081814880e73f2c094907e80c703e40aa4029807e00a4076803f070603e4001840b018e018c555908e80c7031c2058aab050202f2014c063000600fc063807100e639f4014804982760122039c071020e16bc1428e8480c7000c01f80770706004c039815501da) (q (ReplayFast.packedGroup 6 0x127203fc51900e218a4177810b0eae08545a0879d0f360a743f287f710aa328455082930d3e111c2aa84850a7e0e442718bab1bd221a2027c2ef00fe213c3f9876d0076046c03f4015809e0f7400a404f802a02642d9804e809300d4024404f882e013c392409986520052027c0b1109e146c1c88d94808b16cc118403d850e08a40f5401583760c9402280150a3201c400082fb02160bbc041809f01f2044401e9139009e09cc5418b790f56177c400404f83d6086411487570db614d42ee89ea807b16b401e816d20950116000913d0002066201fc2f30a3e1d5a00ac2fb002a011401f83dd0002042c04c807101363cdc79385190096390c0138019009d026e08583f101360bbc28c81410eae1f8c10c91cd01c607aa04dc00122c6012c766907b004e2cb4427409982164534796804b015a007475c80270e5a213c03f408b805a057c0258f94808b00541ee803f006a005419480491dde000401a80490216030c1f887e714a6470201fc5b3002b000401f801521a6438486a90d7009602b428c8e8f008a009c09c804e802b00fc04591312252447478d810b00e2012c754904f004e00545e9408b81163c5478b80d91dd1022e032808b222e012c7519049011f009c0a7408b80ca042c04582ef011e146423b879b042a08640f58273024d023e000911500963a848d2813300fd022e000912100963ab40c68c9f20a500fe000803f228a43748989129227204ec78d403f83ca050c000803500ca16b48979125227a042c28c82ef095611dc5bc87e30e4e022c0a04001800200fc295885d2396023c0d48046811f000401f852b10ba472c04f819b05f501d624a920e807f0004246803f011e000403a80211c09023e000802100ea4474010803c80f30a740b9403f800201d417d803f0132041c6c1403f843e00fc19440758c4e0e0c24a885d0e5232348f186ab01350146016810f1ef500be2c081be800300bc000807c805f014401780011b1a04240368047021e012c07380b680a3014401780010b5e439c01a80492075014601780010b5e0bec04790f0808f16bc17d8f7d051603b2017c047005e00041e4804b1d1e009c0389033032a2e42023c02f0002436402385e121bd011e000805105f500be00090d5011e0bea015d0d31eea00d4034858105f500362d783dd22fe3e84394829d04650006015800d005e011c03a807100f200041ee80090b0101d601780470056003403c85af1e5e3afc8348027020e0702023c00d005600bc03c8ea3004e01c4897858118dd0036017802b008e01d42d783dd001a459a03ad1330f9a4122023c02b008e16bc07d9166808f03ec891402b805e00ac03a804700e201e40858001822216bc000817b1885000600080190b023b0a023c02f00ea02b4015802f00f2042c2d780471886009c06c8e76808f287c02340a58e5232341458e0b180501d601780750222029401580d92096334c82840a5805601c40178075015601e408580a51cc6009c05940a585ba03fc17680a4816709fc0cb40ab86fe004c5d1858f080e030424f828f104241342ea904a80eb00bc015807500f2061c0388581031101d6017802b00f201c40858075030e16040ad4075940e188c2c7890709a602ac5ed82610b7e323a015c02f005601d2056c05f01d101d608580b300ea173c36380fb015a056c39780db00d23d2a06dc2e31886006416181171c9101d608580db06fe01d406ec05f0025036e7f88ba700fd035603480651da501d62d780da805700bc015811106fe004c03a804b00fe017c0858283140e035406e87cd01ce3aea06eca0706fe188c2c7890709a604341dd82c104c219c415585bf044e079a06acf8705da1f342a1912b051e188c2698260805700bc059837f0026017c085802b01aa037479585cf01f6043c05680df014a1f340a640dd81660dfc009805f0216007406e85cf01f6043c05680df8b66037c07587cd1eb5037e0738eca81bb02cc085807f109e2cb40138eb681b702cc0738eb681ab00bc2d7802b821600ac06d80d51e3a1f3477440db81f6449206ac0b301aa01fc82880a5021e03ac7a940d581660354087818720e10356750912b004e005412b402b80563c542e7810f015a0694769402b86fe004c02f80b30216035405685cf1d4201fc013802a81ab16b4754904f004e00548e2884e8187019400e8c92813306c4826402f805e323410381f9011e026406180d501b607d43c785af22a63acc8a5810b003201c439640db804e3abc75985e11d61035602885af22bd030e0178051011e026488a911919a6447a058c7f31445026601a803b0b01023e1c085cf08b101466468203040e0a2c30f828317561a0c02884970d4a0f3c37880870ce60aac0ac8cd706f1014630f8bab0d06125c1e780870dea062c339811301a900be0be802f07ba037a017c02f021e026408580df006a014406d817e80a3172c37880dd011e05c40288609080e00ec91a86bd0936379a017c0df013200bc07d810b006a172c0bf829d094a02c40618b230fae210403a83a10cc20cfc5b2417f8b660882017c02f01bd036e06d80b11bb500be194802f013d037e04c81bb01be043c085817f006a0be414e80db094a02c43eb87f9108231cc1d084790cc2197c27584490a9e14dc38786311bc621a20bfc6230de2023c172817100a235e401d92350ce6) (ReplayFast.packedGroup 6 0x242043c257012101fe105809080f7067c048406b98660242033c263013501660ee8b4080a300d4067404580a20b32012c7e50fee2d4a006c1090019004600880f88027004c008c001012200441c1837f070214d4063809505da266c5c7857d2352007c01a8130802300441c185a506fe0e0402080c7004a42bc044909521461bc417680450ce61a0c1884045851e023a012c025051e0e04063810b00763162012c011004a01141bf806702ae2c2402c8a8480cf010400180a080b3169437885bf0ce50046012804501ca0e0c1bf801102ae2c24542807b09f2344426a8d21019100960028059004a019c1c1810b0399019e0558381045e01ac677402580b20e0c055800506fe0e04033822f00fe43ac88090df21ee0094889407f870201ae27f838306fe16dc86990e106ae435a033c0050b6e0164055838306fe019c0358f911f123e147c984a500fd01ae0338059000a00b403580cf01e9019e02c80050702022c8958f87019e019c063407b949a471c4fa4059808a169402c835f06c20aac03d828d235a0d3462f407b80b20d7c055807b0dbe300a03dc059008a0aac1c185a502ae04646e2849880b3011402c807b00b2029c04383210145029e02282a902ba051424d800501560e0c1bf8381036a03bc0e68167030a1b1402940a380220e040c780a3015203cc1ff407b82ae165404382a90d12371a02cc24104d203c403d820900b200441c08267014e11a41ff407b80220e0411d80f104a6095402c923d014d01161c1837f008a136c159807b015a30d4096803106fe0e0408280af21d642ac8b2911f229e0a6c00f8cf6815f129c4c0829b19e502b61c1804505660dfc26d80ad015e0aec2528981053a0592057c3831fe502b61c1837f054a260425684a902c501ee02283830702010406580c7012200ec1768b3f0f9a04d2022c383008a04f40638259035d011602280ab018e024403682ed233602b43ce404586fe0e04063809100760bb410b87970f3a02b402082110082467c07283830b4a0dfc00891950006011414786f1080e01ec06440ad8702031c1c1837f0a6a02544cd8b8f235215f400f8b12815700040208004814b041c0859048811700d4045405d80020172050c0410002429434a85af0139027e0d0909c813b000484880412241025e00f809680ff04ac03f409b80da09aa04cc49501c2027204bc005003a0602049c0011c19024603f85b700020aba047d1af0941020e0d6816a80ff06d4000907e80fb000406340759522425a01fc071007d01a60008035006205ba02dc0010481013e756819f1cc5011e0389074808b467c8d98035073a0314335403f80ca3c8201ec06d00ca3ba2017c5cd00b500ae265862101a2120a006c1210e4d000601f800d00420e0c000802f01f200aa017c001001a00bc17d4001807e013c0068001008e00f40224047807e013c006802f008b047451d83d3043209cc51b403f808a003401f838301f2011a01fc04f001a01a4087802f008a00042d9811d222243d4786903f04320fc401f404580fa00040068075007a011203ec00d00ea013c1c1807c80eb0034017804f023a28ec10c8273146e340201ec03d0dbe01d203ec0f90026081c049407983a6132c04b853280eb125414588fa808b0c040cf8044809f00341c1807501f200bc17d800d000201fc02790b9080a01f4028c103020e3ee2027c07f00ea00340108383026e03e401d804f1d3e41140478f12809f00341c180f9005e04dc01d8035009e01441e98107109e01e40a6872c809f00d400683d3020e213c0b980790e5a0a3c0a6804f0142074a03fc00d070601d407c800d005e01d40068137001a0084702803b000200d46808107109e1cb43f2818d072606cc16b407580d20034010802b0002003402b81a880d3011c006800100d2015e394885d1a2601d419385610322015c29940698b6616bc0ce8faa80a30e0c0bc404f8c4a132c33c402f8516068c03a401580620a6c8ec400d802a013c00690d7021e3e2405a9048801b013c00a8381001a0144017822b1ef500be034802e801b00340878014801b013c000807f0122003203fc3dd009f005402780831ba60a2c1c0807f01da08ac7ba407f85160e04000807f01da03e408581871f260bbc0bb407f87020004115807e81070054041810f008d020e0278c8d040e013c00a80570105024614582968107043c085872904320a2c1c0800101da09ec05280dd0106009c0ba8153091e38ba041c0af1f663b741778100809f013c17d407d860203fc03683d2809f0004027810b002a043c03e85ad013e051c89e407f830e042c06a807f05a63e4c393872305de47343cc80fc80ff042c04182ef1e3e06340b48eac80fb45140a38f8e809f0bec00a810f021600042d985af013e051c8c84015809e01f40278001002a1ca464681f904320a2c51d829700fe0264038809105de08543cb919f0b5e3afc8bf802703e90266027816080ff44d489191331d460bbc0388027017e0852027c015051628ec02781c700e202642d7807f1d2902660388e8f00ff009c2c0404f80020054394828b052e28ec10c804f00fe01c404c84130136009c70f409b80e2042c05785af00323b1a04cc10b0e5208640009147053a10145a0404f82160054000828b052e28ec64681f90132013c8ba4099a25a3a8489582ef004e))) (q (ReplayFast.packedGroup 5 0x5400f82ef0042088c69a80a10b5e015c14e80391521008600e80010052284200fc01d000200542d7909f00ba424c15b809e803b000400f8021214a00a477e9097003a40b200fc02b003e016a015c029023d007e048808900020194066809900a203d200ac01f002a00040da8002803f008400080cd003d007600e8035004701840484015810a00040018041006a008c00a838300c600ac030905280570e0c000800f004600540318003008200d404482ef0b6a01dc017802b00523c6a017c08905de00d40178eab1546060a017c03502620bbc04481fd093a4142011c0150002000c00780890082008c7288f93185a0bbc55181a700563e42011c0010006006e0448082802b00540078001000602240208405003606e403c401b806a469c147829d1f2207ec8a040158002000c02080350022003c044803d080a014403b85b51e3a00ac78d400f805e003c066800100420e0c813807f012e4242007c01500ba00bc018829b0112034c00a80010b6e000c2e6800e802f043c0024015802a00bc14d80310036008c00b85b700420274000808919ee029200bc041053600040108383012e005c74f801101120084531803a804700840008015003f024c037401b805e0054010803f011e00040108383012e006c03740158046016c000801500060104017829b006602242db804f008e01c40228125003e004405c401f808200bc044801f02d6022c7cf401f8082007c1319052808b01c4177805919ed008e0178023008a0054038800102a2000a022c02f004600040d580450b5a00dc08a807f00f901160d58003053600cc044909b091a006467b806a80470004022814b0046424a022c02f008a000c2db804780f601a2017c047005e0232051c001000900be0008149014600bc00081bd000502160008084808f000402380a3079216cc2db8003002a3f5a023c0a3011201c401a8fcb00823ff4177812903ba077c02340a380423fbc0108dae8113000415a406f80424242035c5b30b6e433a022c04500ad01a684980412259015e0c282c6802b0054022c38301ee015a01dc0891f09005604c8015018e16dc01d8471012201a4083806f1f9e3f64022806a80df0bb401d802100de428485a8087071e02ea037c29b05da041c138804580420e0c3d487af23661f9439680971a26217424d850b073e0e248e04015818e008402280a30076424483f90931f960bb414d80a7213a01ac00a87a903f246cc328806e814f0bb484b81a1213e09c428f87af0f56181c16240a38082188424a80a2814b008405e40a388fe433487440a1805e090204dc0a50271023e1258090811704fc04840898a86) (q (ReplayFast.packedGroup 4 0x3400480110f5100260488003000e004c004826d03b6084a009c00d0f2e00468cf81f0801b000c0038091001207b40ea81d71911002e2db8002800f000c2db8003012200340058013000e0a7400c80110b62005a009c003000216c403690728023017c008801301a90046008803c801b000c2db800500da414a000c003003e000401a8015005a00340258be100a6000a00cc04d0121005e00181fd1d49000600080910006042c03380c6801b000c0028035002a16d401385b719ba048c75440058082000e000800f061e001400180172125001600b824900070f24001800500fa012400a804b1c1d001603e8005000639fc0088ef701220bb428d80748007000c0488005006e009c03e82ed0a3600342e58019004600740888015087a42746fc828f0d7a126c40f87f12366010c0974019804e012400c8015010e035a006c07d004e01c40488021174e16bc00c8fd3001a431a010c00f079201f428d809105da14d404a899b004e00dc038810b000a427c84b80731dee00847e5829b0cee0444040402180c60032001c09100060bb403e40038006005403e851b00e20244085919b004a1e7200fc00f039900760008154803707740ef8b78802b00040b38224801f003c00a8053002a006c04840158146003e00e85b10122003c044801d0002) (ReplayFast.packedGroup 2 0x30122003c00580070012000404d80ce80030004007800b01220014006810b2265003604880070006002400d8128800b0244002800118ad00260488001001600b4004829d1f2200d400a8055000602440008009053a16c40138ec48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37257 : (runProg 6 (evenMask 217) (s37257,get4 s37257 0) p37257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h19 h21 h23 h50 h66 h67 h73 h74 h77 h83 h85 h89 h98 h110 h115 h116 h118
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s37257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7365 u118 118),(R u1 Z3 1)⟩,⟨Z1027,Z4751,Z1027,Z1027⟩,⟨(R (R Z1972 u98 98) u110 110),Z5480,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R Z2834 u115 115),Z6620,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z261,(R Z3994 u23 23),(R Z7513 u89 89),Z261⟩,⟨(R Z1333 u10 10),(R Z4976 u23 23),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2134 u73 73),Z5704,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3078 u52 52),Z6798,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z4226,(R Z7716 u89 89),(R u1 Z417 1)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5100,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6044 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3256,Z6956,Z3256,Z3256⟩⟩,⟨⟨Z679,Z4492,(R Z7826 u118 118),Z679⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2463 48),(R Z6334 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3463,(R Z7126 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3764,Z7397,(R Z61 u10 10)⟩,⟨(R u21 Z1102 21),Z4875,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2010,(R Z5537 u23 23),Z2010,Z2010⟩,⟨(R u113 Z2927 113),(R Z6688 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z293,Z4058,Z7531,Z293⟩,⟨(R u19 Z1377 19),Z5001,(R u19 Z1377 19),(R u19 Z1377 19)⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6840 u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z513,Z4290,(R Z7740 u98 98),Z513⟩,⟨(R u96 Z1556 96),Z5147,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,Z6106,Z2318,Z2318⟩,⟨Z3320,Z7001,Z3320,Z3320⟩⟩,⟨⟨Z741,Z4546,Z741,Z741⟩,⟨(R (R Z1791 u33 33) u51 51),Z5290,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R Z6382 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,(R Z7153 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z155,Z3857,(R (R Z7442 u77 77) u89 89),Z155⟩,⟨(R Z1198 u85 85),Z4930,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2028,(R Z5579 u23 23),Z2028,Z2028⟩,⟨Z2984,Z6727,Z2984,Z2984⟩⟩,⟨⟨Z341,Z4114,(R Z7557 u118 118),Z341⟩,⟨(R u32 Z1420 32),Z5035,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,Z5814,Z2225,Z2225⟩,⟨Z3156,Z6865,Z3156,Z3156⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4370 u23 23),(R Z7764 u98 98),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1602 96),Z5193,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),(R Z6250 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,Z7059,Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4614,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1854 116),Z5346,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6520 u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3613,(R (R Z7302 u77 77) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,(R (R Z7463 u77 77) u118 118),(R u1 Z195 1)⟩,⟨(R u96 Z1244 96),Z4947,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z5659,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6768 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4172,(R (R Z7696 u89 89) u98 98),Z378⟩,⟨(R u96 Z1458 96),Z5064,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z5934 u118 118),Z2242,Z2242⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z6922 u98 98),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z601,Z4430,Z7792,Z601⟩,⟨(R u96 Z1644 96),(R Z5223 u23 23),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6288,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,(R Z7084 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z920,Z4686,Z920,Z920⟩,⟨Z1918,Z5403,Z1918,Z1918⟩,⟨(R u50 Z2753 50),(R Z6556 u98 98),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3665,(R Z7345 u89 89),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,Z7374,(R u1 Z9 1)⟩,⟨(R u116 Z1034 116),Z4769,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1987,Z5505,Z1987,Z1987⟩,⟨(R Z2839 u115 115),(R Z6636 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z265,Z4010,(R Z7518 u89 89),Z265⟩,⟨(R u74 Z1352 74),Z4981,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2158 u10 10),Z5711,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u116 Z3087 116),Z6803,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4238,(R (R Z7725 u89 89) u118 118),(R u1 Z424 1)⟩,⟨(R u32 Z1522 32),Z5127,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6059 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3261,(R Z6983 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R Z694 u10 10),Z4506,Z7832,(R Z694 u10 10)⟩,⟨Z1725,Z5266,Z1725,Z1725⟩,⟨(R u48 Z2471 48),(R Z6344 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,(R Z7130 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R Z7403 u77 77),(R u1 Z92 1)⟩,⟨Z1138,Z4910,Z1138,Z1138⟩,⟨Z2016,(R Z5542 u23 23),Z2016,Z2016⟩,⟨Z2946,Z6700,Z2946,Z2946⟩⟩,⟨⟨(R Z298 u66 66),(R Z4068 u23 23),Z7536,(R Z298 u66 66)⟩,⟨Z1396,Z5007,Z1396,Z1396⟩,⟨Z2205,Z5760,Z2205,Z2205⟩,⟨Z3135,(R Z6845 u98 98),Z3135,Z3135⟩⟩,⟨⟨Z524,(R Z4314 u23 23),(R Z7745 u98 98),Z524⟩,⟨(R u96 Z1560 96),Z5163,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,(R Z6112 u77 77),Z2335,Z2335⟩,⟨Z3324,Z7007,Z3324,Z3324⟩⟩,⟨⟨Z749,Z4566,Z749,Z749⟩,⟨(R (R Z1814 u67 67) u115 115),Z5304,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2520 113),Z6398,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3555,(R Z7163 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R (R Z7446 u77 77) u98 98),Z160⟩,⟨(R u32 Z1215 32),Z4934,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z5586 u23 23),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2993 u114 114),Z6732,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4126,Z7562,(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z5046,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z5845,Z2230,Z2230⟩,⟨Z3167,Z6878,Z3167,Z3167⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4384 u23 23),Z7769,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z5197,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R Z6256 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,Z7064,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4634,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z5358,Z1871,Z1871⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6525 u89 89),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3617,(R Z7309 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3880,(R (R Z7469 u77 77) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1255,Z4951,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z5665,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,Z6775,Z3035,Z3035⟩⟩,⟨⟨Z383,Z4186,(R Z7701 u89 89),Z383⟩,⟨(R u21 Z1477 21),Z5068,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2249 48),Z5966,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3233,(R (R Z6936 u77 77) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z622,Z4446,Z7799,Z622⟩,⟨(R u96 Z1648 96),(R Z5230 u23 23),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R (R Z6310 u77 77) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3443,Z7088,Z3443,Z3443⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4702,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1923,(R Z5427 u23 23),Z1923,Z1923⟩,⟨(R (R (R Z2809 u23 23) u51 51) u53 53),(R Z6561 u98 98),(R (R (R Z2809 u23 23) u51 51) u53 53),(R (R (R Z2809 u23 23) u51 51) u53 53)⟩,⟨Z3677,(R Z7350 u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3741,Z7382,(R u65 Z30 65)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u23 23) u53 53),Z4787,(R (R (R u21 (R Z1064 u17 17) 21) u23 23) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u23 23) u53 53)⟩,⟨Z1996,(R Z5521 u23 23),Z1996,Z1996⟩,⟨(R Z2865 u52 52),Z6648,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z275,Z4026,(R Z7522 u98 98),Z275⟩,⟨(R u19 Z1362 19),Z4992,(R u19 Z1362 19),(R u19 Z1362 19)⟩,⟨Z2165,Z5721,Z2165,Z2165⟩,⟨(R u116 Z3098 116),(R Z6831 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u74 Z501 74),Z4254,(R Z7731 u89 89),(R u74 Z501 74)⟩,⟨(R u32 Z1532 32),Z5139,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,Z6066,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6991 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4518,(R Z7847 u118 118),(R (R Z721 u77 77) u110 110)⟩,⟨(R u50 Z1729 50),Z5271,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2476 112),(R Z6359 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,(R Z7135 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z102 1) 19),Z3828,(R Z7410 u77 77),(R u19 (R u1 Z102 1) 19)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4922,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2020,(R Z5546 u23 23),Z2020,Z2020⟩,⟨(R u50 Z2960 50),Z6715,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z321 u23 23),Z4078,(R Z7541 u118 118),(R Z321 u23 23)⟩,⟨(R Z1409 u89 89),Z5020,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2212,Z5792,Z2212,Z2212⟩,⟨Z3145,Z6849,Z3145,Z3145⟩⟩,⟨⟨Z531,Z4334,(R Z7751 u98 98),Z531⟩,⟨(R u32 Z1575 32),Z5176,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6134,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3328,(R Z7027 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z771 u77 77),Z4582,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1819,Z5308,Z1819,Z1819⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6498 u89 89),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3561,Z7168,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z186,Z3868,(R (R Z7451 u77 77) u98 98),Z186⟩,⟨(R u32 Z1221 32),Z4939,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z5610,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2998 u114 114),(R Z6738 u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z353,Z4142,Z7566,Z353⟩,⟨(R u96 Z1444 96),Z5055,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2234,Z5862,Z2234,Z2234⟩,⟨Z3180,(R Z6890 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R Z588 u10 10),(R Z4398 u23 23),Z7775,(R Z588 u10 10)⟩,⟨(R u32 Z1628 32),Z5203,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R Z6276 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R Z7068 u77 77),Z3397,Z3397⟩⟩,⟨⟨Z894,Z4650,Z894,Z894⟩,⟨(R (R Z1897 u33 33) u53 53),Z5365,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u50 Z2745 50),(R Z6534 u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3644,Z7313,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3884,(R (R Z7480 u77 77) u118 118),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z4967 u23 23),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R Z3046 u115 115),(R Z6779 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z391,Z4202,(R (R Z7707 u89 89) u118 118),Z391⟩,⟨Z1485,Z5072,Z1485,Z1485⟩,⟨(R u48 Z2259 48),(R Z5992 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3248,(R Z6944 u77 77),Z3248,Z3248⟩⟩,⟨⟨Z633,Z4466,(R Z7809 u118 118),Z633⟩,⟨(R u96 Z1652 96),Z5242,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6315 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3451,Z7093,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u19 (R Z958 u17 17) 19) u23 23) u51 51),Z4714,(R (R (R u19 (R Z958 u17 17) 19) u23 23) u51 51),(R (R (R u19 (R Z958 u17 17) 19) u23 23) u51 51)⟩,⟨Z1931,Z5453,Z1931,Z1931⟩,⟨Z2815,Z6572,Z2815,Z2815⟩,⟨Z3699,(R Z7354 u98 98),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7391 u118 118),(R u1 Z39 1)⟩,⟨Z1095,(R Z4822 u23 23),Z1095,Z1095⟩,⟨Z2004,(R Z5531 u23 23),Z2004,Z2004⟩,⟨(R u116 Z2885 116),(R Z6678 u118 118),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z283,Z4042,(R Z7527 u98 98),Z283⟩,⟨(R u19 Z1371 19),Z4996,(R u19 Z1371 19),(R u19 Z1371 19)⟩,⟨(R (R Z2183 u98 98) u110 110),Z5733,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3109,(R Z6836 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4270,(R (R Z7736 u98 98) u118 118),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),Z5143,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z6092,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6996 u98 98) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z737,Z4534,Z737,Z737⟩,⟨Z1770,Z5281,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z6368,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3521,Z7143,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R (R Z7437 u77 77) u89 89),Z146⟩,⟨Z1194,Z4926,Z1194,Z1194⟩,⟨Z2024,(R Z5561 u23 23),Z2024,Z2024⟩,⟨Z2965,(R Z6721 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z330,Z4094,(R Z7547 u118 118),Z330⟩,⟨Z1413,Z5030,Z1413,Z1413⟩,⟨Z2218,Z5807,Z2218,Z2218⟩,⟨Z3152,Z6860,Z3152,Z3152⟩⟩,⟨⟨Z544,Z4354,(R (R Z7760 u98 98) u118 118),Z544⟩,⟨(R u32 Z1582 32),Z5185,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z6152 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7053 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z775,Z4598,Z775,Z775⟩,⟨(R Z1843 u52 52),(R Z5337 u23 23),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2671 116),(R Z6506 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3575,(R (R Z7297 u77 77) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3872,(R (R Z7456 u77 77) u118 118),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z4943,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z5649,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,Z6746,Z3009,Z3009⟩⟩,⟨⟨Z359,Z4154,(R (R (R Z7692 u89 89) u98 98) u118 118),Z359⟩,⟨(R u96 Z1451 96),Z5060,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,Z5869,Z2238,Z2238⟩,⟨Z3191,Z6897,Z3191,Z3191⟩⟩,⟨⟨(R u74 Z594 74),(R Z4414 u23 23),Z7781,(R u74 Z594 74)⟩,⟨(R u32 Z1636 32),Z5213,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z6284,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3428,(R (R Z7077 u77 77) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R u50 Z899 50),Z4670,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1905,Z5379,Z1905,Z1905⟩,⟨Z2749,(R Z6542 u98 98),Z2749,Z2749⟩,⟨Z3654,Z7318,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3978,(R Z7485 u77 77),(R (R Z244 u77 77) u85 85)⟩,⟨Z1316,(R Z4971 u23 23),Z1316,Z1316⟩,⟨(R (R Z2109 u33 33) u57 57),Z5697,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z3051 u115 115),(R Z6791 u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z401,Z4214,(R Z7711 u89 89),Z401⟩,⟨(R (R Z1514 u85 85) u89 89),Z5083,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6030,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3252,Z6950,Z3252,Z3252⟩⟩,⟨⟨Z640,Z4482,Z7816,Z640⟩,⟨(R u96 Z1656 96),Z5257,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),(R Z6322 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R Z7120 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z989,Z4726,Z989,Z989⟩,⟨Z1943,Z5476,Z1943,Z1943⟩,⟨Z2823,Z6602,Z2823,Z2823⟩,⟨Z3706,(R Z7359 u98 98),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7368,(R u1 Z4 1)⟩,⟨(R u116 Z1028 116),Z4756,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5499,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2835 u115 115),Z6622,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z262,Z3998,(R Z7514 u89 89),Z262⟩,⟨(R u74 Z1347 74),(R Z4977 u23 23),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2135 u73 73),Z5706,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u116 Z3080 116),Z6799,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u1 Z420 1),Z4230,(R Z7717 u89 89),(R u1 Z420 1)⟩,⟨Z1519,(R Z5104 u23 23),Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6046,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,Z6957,Z3258,Z3258⟩⟩,⟨⟨Z680,Z4494,Z7827,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),(R Z6336 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3464,(R Z7127 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R (R Z7400 u77 77) u89 89),(R u1 Z89 1)⟩,⟨(R u21 Z1105 21),Z4900,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2013,(R Z5538 u23 23),Z2013,Z2013⟩,⟨(R u113 Z2930 113),Z6692,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z294 u66 66),Z4060,Z7532,(R Z294 u66 66)⟩,⟨Z1379,Z5002,Z1379,Z1379⟩,⟨Z2199,Z5746,Z2199,Z2199⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6841 u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z518,Z4294,(R Z7741 u98 98),Z518⟩,⟨(R u96 Z1557 96),Z5152,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,Z6108,Z2319,Z2319⟩,⟨Z3321,(R Z7004 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z742,Z4550,Z742,Z742⟩,⟨Z1796,Z5293,Z1796,Z1796⟩,⟨(R u113 Z2517 113),(R Z6384 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3530,Z7155,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z157,Z3858,(R (R Z7443 u77 77) u89 89),Z157⟩,⟨(R (R Z1200 u83 83) u85 85),Z4931,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2029,(R Z5582 u23 23),Z2029,Z2029⟩,⟨Z2985,Z6728,Z2985,Z2985⟩⟩,⟨⟨Z342,Z4118,(R Z7558 u118 118),Z342⟩,⟨(R u32 Z1424 32),Z5036,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,Z5815,Z2226,Z2226⟩,⟨Z3157,(R Z6875 u118 118),Z3157,Z3157⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z4374 u23 23),(R Z7766 u98 98),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),(R Z5194 u23 23),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R Z6252 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4618,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1863 116),Z5353,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6522 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3614,(R Z7303 u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3877,(R Z7465 u77 77),(R u1 Z199 1)⟩,⟨(R u96 Z1245 96),Z4948,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z5660,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3028,(R Z6769 u98 98),Z3028,Z3028⟩⟩,⟨⟨Z379,Z4174,(R Z7697 u89 89),Z379⟩,⟨Z1463,Z5065,Z1463,Z1463⟩,⟨(R u48 Z2243 48),Z5951,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,Z6930,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z606 74),Z4434,Z7795,(R u74 Z606 74)⟩,⟨(R u96 Z1645 96),(R Z5224 u23 23),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6290,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,(R Z7085 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R Z930 u66 66),Z4690,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1919,Z5405,Z1919,Z1919⟩,⟨Z2754,(R Z6557 u98 98),Z2754,Z2754⟩,⟨Z3666,(R Z7346 u89 89),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,Z7375,(R u1 Z12 1)⟩,⟨(R u116 Z1035 116),Z4773,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1989,Z5506,Z1989,Z1989⟩,⟨Z2840,Z6640,Z2840,Z2840⟩⟩,⟨⟨Z266,Z4014,(R Z7519 u89 89),Z266⟩,⟨(R u74 Z1353 74),Z4983,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),Z5712,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u116 Z3092 116),Z6804,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4242,(R (R Z7726 u89 89) u118 118),(R u1 Z426 1)⟩,⟨(R u32 Z1523 32),Z5133,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6060 u89 89),Z2295,Z2295⟩,⟨Z3262,(R (R Z6987 u89 89) u118 118),Z3262,Z3262⟩⟩,⟨⟨Z695,Z4510,(R Z7843 u118 118),Z695⟩,⟨(R u50 Z1726 50),Z5267,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2473 112),(R Z6346 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,(R (R Z7132 u98 98) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R Z7404 u77 77),(R u1 Z99 1)⟩,⟨(R Z1142 u85 85),Z4911,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2017,(R Z5543 u23 23),Z2017,Z2017⟩,⟨(R u50 Z2957 50),Z6704,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z299 u66 66),Z4070,Z7537,(R Z299 u66 66)⟩,⟨Z1405,Z5014,Z1405,Z1405⟩,⟨Z2208,Z5771,Z2208,Z2208⟩,⟨Z3139,(R Z6846 u98 98),Z3139,Z3139⟩⟩,⟨⟨Z525,Z4322,(R Z7746 u98 98),Z525⟩,⟨(R u96 Z1561 96),Z5164,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,(R Z6126 u89 89),Z2338,Z2338⟩,⟨Z3325,(R Z7011 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z767,Z4570,Z767,Z767⟩,⟨(R (R Z1815 u67 67) u115 115),Z5305,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6400,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3557,(R Z7164 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z161,Z3862,(R (R (R Z7448 u77 77) u98 98) u118 118),Z161⟩,⟨(R u32 Z1216 32),Z4935,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z5588,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2994 u114 114),(R Z6733 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4130,Z7563,(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),Z5051,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z5846,Z2231,Z2231⟩,⟨Z3175,Z6881,Z3175,Z3175⟩⟩,⟨⟨Z565,(R Z4386 u23 23),(R Z7771 u118 118),Z565⟩,⟨(R u96 Z1607 96),Z5198,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,Z6258,Z2401,Z2401⟩,⟨Z3393,Z7065,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4638,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,Z5360,Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R Z6526 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3618,(R Z7310 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3881,(R Z7471 u77 77),(R u1 Z207 1)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z4952 u23 23),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5666,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3037,Z6776,Z3037,Z3037⟩⟩,⟨⟨Z385,Z4190,(R Z7703 u89 89),Z385⟩,⟨(R u21 Z1480 21),Z5069,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2253 48),Z5968,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,(R Z6937 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z628,Z4450,Z7800,Z628⟩,⟨(R u96 Z1649 96),(R Z5231 u23 23),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R (R Z6311 u77 77) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,(R Z7090 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4704,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1924,(R Z5429 u23 23),Z1924,Z1924⟩,⟨(R (R (R Z2810 u23 23) u51 51) u53 53),(R Z6564 u98 98),(R (R (R Z2810 u23 23) u51 51) u53 53),(R (R (R Z2810 u23 23) u51 51) u53 53)⟩,⟨Z3680,(R Z7351 u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3756,(R Z7388 u118 118),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R (R u21 (R Z1065 u17 17) 21) u23 23) u53 53),Z4802,(R (R (R u21 (R Z1065 u17 17) 21) u23 23) u53 53),(R (R (R u21 (R Z1065 u17 17) 21) u23 23) u53 53)⟩,⟨Z1999,(R Z5524 u23 23),Z1999,Z1999⟩,⟨(R Z2866 u52 52),Z6652,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z276,Z4030,(R Z7523 u98 98),Z276⟩,⟨Z1363,Z4993,Z1363,Z1363⟩,⟨(R u74 Z2166 74),Z5723,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3101,(R Z6832 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z504 74),(R Z4258 u23 23),(R Z7732 u89 89),(R u74 Z504 74)⟩,⟨(R u32 Z1533 32),Z5140,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,Z6074,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6992 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z724,Z4522,(R Z7848 u118 118),Z724⟩,⟨(R u50 Z1731 50),Z5272,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u112 Z2481 112),(R Z6360 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,(R Z7136 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R (R (R Z7434 u77 77) u89 89) u98 98),(R u1 Z103 1)⟩,⟨(R (R Z1146 u85 85) u118 118),(R Z4923 u23 23),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2021,(R Z5548 u23 23),Z2021,Z2021⟩,⟨Z2962,(R Z6716 u77 77),Z2962,Z2962⟩⟩,⟨⟨(R Z323 u23 23),Z4080,Z7543,(R Z323 u23 23)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5021,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2214,Z5794,Z2214,Z2214⟩,⟨Z3147,(R Z6851 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z533,Z4338,(R Z7752 u98 98),Z533⟩,⟨(R u32 Z1576 32),Z5181,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6136,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3331,(R Z7029 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z772 u77 77),Z4586,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1820,Z5309,Z1820,Z1820⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6500 u89 89),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3564,Z7172,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3869,(R (R Z7452 u77 77) u98 98),Z187⟩,⟨(R u96 Z1229 96),Z4940,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z5611,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,Z6740,Z2999,Z2999⟩⟩,⟨⟨Z354,Z4146,(R (R Z7688 u89 89) u98 98),Z354⟩,⟨(R u96 Z1445 96),Z5057,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨Z3181,(R Z6891 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z590,(R Z4402 u23 23),(R Z7777 u118 118),Z590⟩,⟨(R u32 Z1629 32),Z5205,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z6278,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R (R Z7072 u77 77) u98 98),Z3399,Z3399⟩⟩,⟨⟨Z895,Z4654,Z895,Z895⟩,⟨Z1899,Z5368,Z1899,Z1899⟩,⟨(R u50 Z2746 50),(R Z6536 u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3645,(R Z7315 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3885,(R (R Z7481 u77 77) u118 118),(R u65 Z221 65)⟩,⟨Z1307,(R Z4968 u23 23),Z1307,Z1307⟩,⟨Z2084,Z5679,Z2084,Z2084⟩,⟨(R Z3047 u115 115),(R (R Z6782 u77 77) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z392,Z4206,(R Z7708 u89 89),Z392⟩,⟨(R u21 Z1486 21),(R Z5074 u23 23),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2260 48),Z5998,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,(R Z6945 u77 77),Z3249,Z3249⟩⟩,⟨⟨Z634,Z4470,(R Z7810 u118 118),Z634⟩,⟨(R u96 Z1653 96),Z5247,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z6316 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3452,Z7094,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u19 (R Z959 u17 17) 19) u23 23) u51 51),Z4718,(R (R (R u19 (R Z959 u17 17) 19) u23 23) u51 51),(R (R (R u19 (R Z959 u17 17) 19) u23 23) u51 51)⟩,⟨Z1932,Z5455,Z1932,Z1932⟩,⟨Z2817,(R Z6584 u118 118),Z2817,Z2817⟩,⟨Z3701,(R Z7355 u98 98),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3761,Z7393,(R u1 Z41 1)⟩,⟨(R u21 Z1096 21),Z4838,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2006,(R Z5533 u23 23),Z2006,Z2006⟩,⟨(R Z2890 u118 118),(R Z6680 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z287,Z4046,(R Z7528 u98 98),Z287⟩,⟨(R u19 Z1374 19),Z4997,(R u19 Z1374 19),(R u19 Z1374 19)⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨Z3115,(R Z6837 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4274,(R Z7737 u98 98),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),Z5144,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z6096,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6998 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨Z1783,Z5283,Z1783,Z1783⟩,⟨(R u112 Z2485 112),Z6369,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3522,Z7145,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z152,Z3852,(R (R (R Z7439 u77 77) u89 89) u118 118),Z152⟩,⟨(R (R Z1195 u83 83) u85 85),Z4927,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2025,(R Z5562 u23 23),Z2025,Z2025⟩,⟨(R u50 Z2966 50),Z6722,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z334,Z4098,Z7549,Z334⟩,⟨(R u32 Z1414 32),Z5031,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,Z5809,Z2219,Z2219⟩,⟨Z3153,Z6861,Z3153,Z3153⟩⟩,⟨⟨Z545,Z4358,(R (R Z7761 u98 98) u118 118),Z545⟩,⟨(R u96 Z1599 96),Z5186,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6156,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3338,Z7054,Z3338,Z3338⟩⟩,⟨⟨Z777,Z4602,Z777,Z777⟩,⟨(R u116 Z1850 116),Z5340,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2672 116),(R Z6508 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3579,(R Z7298 u77 77),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3873,(R Z7458 u77 77),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4944,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z5653,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z6747,Z3018,Z3018⟩⟩,⟨⟨Z360,Z4158,(R (R Z7693 u89 89) u98 98),Z360⟩,⟨(R u96 Z1452 96),Z5061,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,Z5870,Z2239,Z2239⟩,⟨(R Z3206 u118 118),Z6898,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u74 Z595 74),(R Z4418 u23 23),(R Z7787 u118 118),(R u74 Z595 74)⟩,⟨(R u32 Z1639 32),Z5217,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2409 48),Z6285,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,(R Z7079 u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u50 Z901 50),Z4674,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1906,Z5380,Z1906,Z1906⟩,⟨Z2750,(R Z6544 u98 98),Z2750,Z2750⟩,⟨Z3656,Z7319,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z247,Z3982,(R Z7487 u77 77),Z247⟩,⟨(R Z1328 u10 10),(R Z4972 u23 23),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2110,Z5699,Z2110,Z2110⟩,⟨Z3052,(R Z6792 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z403,Z4216,(R (R Z7713 u89 89) u118 118),Z403⟩,⟨(R (R Z1515 u77 77) u89 89),Z5091,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2274 112),Z6038,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3253,Z6951,Z3253,Z3253⟩⟩,⟨⟨Z643,Z4484,Z7817,Z643⟩,⟨(R u96 Z1657 96),Z5258,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),(R Z6324 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3458,(R Z7121 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u19 Z990 19),Z4730,(R u19 Z990 19),(R u19 Z990 19)⟩,⟨Z1950,Z5477,Z1950,Z1950⟩,⟨Z2827,(R Z6612 u118 118),Z2827,Z2827⟩,⟨Z3707,(R Z7360 u98 98),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7370,(R u1 Z5 1)⟩,⟨(R u116 Z1030 116),Z4757,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5501,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R Z2836 u115 115),Z6624,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z263,Z4002,(R Z7515 u89 89),Z263⟩,⟨(R u74 Z1349 74),(R Z4978 u23 23),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨Z3081,(R Z6801 u118 118),Z3081,Z3081⟩⟩,⟨⟨(R u1 Z421 1),Z4234,(R (R Z7723 u89 89) u118 118),(R u1 Z421 1)⟩,⟨(R u32 Z1520 32),(R Z5110 u23 23),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6048,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3259,Z6958,Z3259,Z3259⟩⟩,⟨⟨(R Z692 u10 10),Z4498,Z7828,(R Z692 u10 10)⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨(R u48 Z2467 48),(R Z6338 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,(R Z7128 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R (R Z7401 u77 77) u98 98),(R u1 Z90 1)⟩,⟨Z1121,Z4903,Z1121,Z1121⟩,⟨Z2014,(R Z5540 u23 23),Z2014,Z2014⟩,⟨(R u113 Z2933 113),Z6696,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4062,(R Z7534 u118 118),(R Z295 u66 66)⟩,⟨(R u19 Z1380 19),Z5004,(R u19 Z1380 19),(R u19 Z1380 19)⟩,⟨Z2203,Z5748,Z2203,Z2203⟩,⟨Z3133,(R (R Z6843 u98 98) u118 118),Z3133,Z3133⟩⟩,⟨⟨Z519,Z4298,(R (R Z7743 u98 98) u118 118),Z519⟩,⟨(R u96 Z1558 96),Z5158,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,(R Z6110 u77 77),Z2332,Z2332⟩,⟨Z3322,Z7005,Z3322,Z3322⟩⟩,⟨⟨Z747,Z4554,Z747,Z747⟩,⟨(R Z1812 u115 115),Z5298,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2518 113),Z6388,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3531,Z7156,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3859,(R (R Z7444 u77 77) u98 98),Z158⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨Z2030,(R Z5583 u23 23),Z2030,Z2030⟩,⟨Z2988,Z6729,Z2988,Z2988⟩⟩,⟨⟨Z346,Z4122,(R Z7559 u118 118),Z346⟩,⟨(R u32 Z1425 32),Z5042,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,Z5816,Z2228,Z2228⟩,⟨Z3158,(R Z6876 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4378 u23 23),(R Z7767 u98 98),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),Z5195,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R Z6254 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4626,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1864 116),Z5355,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6523 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3615,(R Z7305 u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3878,(R Z7466 u77 77),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1247 96),Z4949,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z5661,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,Z6770,Z3031,Z3031⟩⟩,⟨⟨Z380,Z4178,(R Z7698 u89 89),Z380⟩,⟨Z1466,Z5066,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z5954,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3222,(R Z6932 u77 77),Z3222,Z3222⟩⟩,⟨⟨Z616,Z4438,Z7796,Z616⟩,⟨(R u96 Z1646 96),(R Z5225 u23 23),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R (R Z6306 u77 77) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,Z7086,Z3437,Z3437⟩⟩,⟨⟨(R Z931 u114 114),Z4692,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1920,Z5414,Z1920,Z1920⟩,⟨Z2787,(R Z6558 u98 98),Z2787,Z2787⟩,⟨Z3668,(R (R Z7348 u89 89) u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3733,Z7376,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1036 u83 83),Z4775,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1990,Z5508,Z1990,Z1990⟩,⟨(R Z2862 u52 52),Z6642,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z267,Z4018,(R Z7520 u89 89),Z267⟩,⟨(R Z1355 u89 89),Z4985,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2160 u10 10),Z5714,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u116 Z3093 116),Z6805,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4246,(R Z7728 u89 89),(R u74 Z497 74)⟩,⟨(R u32 Z1530 32),Z5137,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R Z6062 u98 98),Z2303,Z2303⟩,⟨Z3264,(R Z6989 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z697 u10 10),Z4512,(R Z7844 u118 118),(R Z697 u10 10)⟩,⟨Z1727,Z5268,Z1727,Z1727⟩,⟨(R u112 Z2474 112),(R Z6348 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,(R Z7133 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z100 1) 19),Z3826,(R (R Z7406 u77 77) u118 118),(R u19 (R u1 Z100 1) 19)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4916,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2018,(R Z5544 u23 23),Z2018,Z2018⟩,⟨Z2958,Z6710,Z2958,Z2958⟩⟩,⟨⟨Z300,Z4072,Z7538,Z300⟩,⟨(R (R Z1407 u83 83) u89 89),Z5018,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2209,Z5776,Z2209,Z2209⟩,⟨Z3141,(R Z6847 u98 98),Z3141,Z3141⟩⟩,⟨⟨Z528,Z4326,(R Z7747 u98 98),Z528⟩,⟨Z1572,Z5167,Z1572,Z1572⟩,⟨(R Z2342 u110 110),(R Z6130 u98 98),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3326,Z7013,Z3326,Z3326⟩⟩,⟨⟨Z768,Z4574,Z768,Z768⟩,⟨(R (R Z1817 u67 67) u115 115),Z5306,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z6494 u89 89) u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3559,(R Z7165 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z184,Z3863,(R (R Z7449 u77 77) u98 98),Z184⟩,⟨(R u32 Z1218 32),Z4936,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z5597,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),Z6734,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z351 u67 67),(R Z4134 u23 23),Z7564,(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z5053,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z5849,Z2232,Z2232⟩,⟨Z3176,Z6882,Z3176,Z3176⟩⟩,⟨⟨Z574,(R Z4390 u23 23),Z7773,Z574⟩,⟨(R u96 Z1608 96),Z5199,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z6262,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7066,Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4642,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5362,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2719 113),(R Z6528 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3619,Z7311,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3882,(R Z7472 u77 77),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1278 u17 17) u57 57),Z4957,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5667,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,Z6777,Z3041,Z3041⟩⟩,⟨⟨Z386,Z4194,(R Z7704 u89 89),Z386⟩,⟨(R u21 Z1483 21),Z5070,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2254 48),(R Z5970 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3235,(R (R Z6941 u77 77) u118 118),Z3235,Z3235⟩⟩,⟨⟨Z630,Z4454,Z7801,Z630⟩,⟨(R u96 Z1650 96),(R Z5233 u23 23),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R (R Z6312 u77 77) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,Z7091,Z3447,Z3447⟩⟩,⟨⟨(R u19 Z944 19),Z4706,(R u19 Z944 19),(R u19 Z944 19)⟩,⟨Z1927,(R Z5430 u23 23),Z1927,Z1927⟩,⟨(R (R Z2812 u23 23) u51 51),(R Z6566 u98 98),(R (R Z2812 u23 23) u51 51),(R (R Z2812 u23 23) u51 51)⟩,⟨Z3684,(R Z7352 u89 89),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3758,(R Z7389 u118 118),(R u1 Z36 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4804,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2001,(R Z5526 u23 23),Z2001,Z2001⟩,⟨(R u116 Z2872 116),(R Z6674 u118 118),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z281,Z4034,(R Z7524 u98 98),Z281⟩,⟨(R u19 Z1368 19),Z4994,(R u19 Z1368 19),(R u19 Z1368 19)⟩,⟨(R u74 Z2172 74),Z5727,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3105,(R (R Z6834 u89 89) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4262,(R Z7733 u98 98),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5141,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,Z6076,Z2310,Z2310⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6993 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z735,Z4526,Z735,Z735⟩,⟨(R u50 Z1732 50),Z5274,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u112 Z2482 112),(R Z6362 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,Z7137,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z104 1) 19),Z3830,(R (R Z7435 u77 77) u89 89),(R u19 (R u1 Z104 1) 19)⟩,⟨(R Z1147 u118 118),Z4924,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2022,(R Z5551 u23 23),Z2022,Z2022⟩,⟨(R u50 Z2963 50),Z6717,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R Z326 u23 23),Z4082,Z7544,(R Z326 u23 23)⟩,⟨(R Z1411 u83 83),Z5028,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2215,Z5800,Z2215,Z2215⟩,⟨Z3150,Z6852,Z3150,Z3150⟩⟩,⟨⟨Z534,Z4346,(R Z7753 u98 98),Z534⟩,⟨(R u32 Z1578 32),Z5183,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6140,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3333,Z7032,Z3333,Z3333⟩⟩,⟨⟨(R Z773 u77 77),Z4590,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1822,(R Z5327 u23 23),Z1822,Z1822⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6502 u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3566,(R Z7293 u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3870,(R Z7453 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z4941,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z5612,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R Z6743 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z356,Z4148,(R (R Z7689 u89 89) u98 98),Z356⟩,⟨(R u96 Z1446 96),Z5058,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨Z3182,Z6892,Z3182,Z3182⟩⟩,⟨⟨(R Z591 u10 10),(R Z4406 u23 23),Z7779,(R Z591 u10 10)⟩,⟨(R u32 Z1630 32),Z5211,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),Z6280,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R Z7074 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u50 Z896 50),Z4662,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1900,Z5375,Z1900,Z1900⟩,⟨(R u50 Z2747 50),(R Z6538 u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3649,Z7316,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R (R Z7482 u77 77) u118 118),(R u65 Z227 65)⟩,⟨Z1312,(R Z4969 u23 23),Z1312,Z1312⟩,⟨(R (R Z2107 u33 33) u57 57),Z5686,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z3049 u115 115),(R (R Z6783 u77 77) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z398,Z4210,(R Z7709 u89 89),Z398⟩,⟨Z1489,Z5077,Z1489,Z1489⟩,⟨(R u48 Z2261 48),(R Z6012 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R Z6948 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z637,Z4474,(R Z7811 u118 118),Z637⟩,⟨(R u96 Z1654 96),Z5249,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2453,(R Z6318 u77 77),Z2453,Z2453⟩,⟨Z3454,(R (R Z7118 u89 89) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R (R u19 (R Z960 u17 17) 19) u51 51),Z4720,(R (R u19 (R Z960 u17 17) 19) u51 51),(R (R u19 (R Z960 u17 17) 19) u51 51)⟩,⟨Z1934,Z5459,Z1934,Z1934⟩,⟨Z2821,Z6588,Z2821,Z2821⟩,⟨Z3703,(R (R Z7357 u98 98) u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3762,Z7394,(R u1 Z42 1)⟩,⟨(R u21 Z1100 21),Z4848,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2007,(R Z5534 u23 23),Z2007,Z2007⟩,⟨(R u113 Z2921 113),(R Z6684 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z288,Z4054,(R Z7529 u98 98),Z288⟩,⟨(R u19 Z1375 19),Z4999,(R u19 Z1375 19),(R u19 Z1375 19)⟩,⟨Z2191,Z5743,Z2191,Z2191⟩,⟨Z3121,(R Z6838 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4278,(R Z7738 u98 98),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1548 96),Z5145,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z6098,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6999 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z739,Z4538,Z739,Z739⟩,⟨(R (R Z1788 u33 33) u51 51),Z5284,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6371,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3524,(R Z7147 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z153,Z3854,(R (R Z7440 u77 77) u89 89),Z153⟩,⟨(R (R Z1196 u83 83) u85 85),Z4928,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2026,(R Z5564 u23 23),Z2026,Z2026⟩,⟨Z2978,Z6723,Z2978,Z2978⟩⟩,⟨⟨Z335,Z4102,Z7550,Z335⟩,⟨(R u32 Z1418 32),Z5033,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,Z5811,Z2223,Z2223⟩,⟨Z3154,Z6862,Z3154,Z3154⟩⟩,⟨⟨Z548,Z4362,(R (R Z7762 u98 98) u118 118),Z548⟩,⟨(R u96 Z1600 96),Z5189,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6160,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R Z7057 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,Z5342,Z1851,Z1851⟩,⟨(R u116 Z2673 116),(R (R Z6516 u89 89) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3589,(R Z7299 u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3874,(R Z7459 u77 77),(R Z193 u66 66)⟩,⟨(R u96 Z1241 96),Z4945,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z5657,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6764 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z372,Z4166,(R (R Z7694 u89 89) u98 98),Z372⟩,⟨(R u96 Z1456 96),Z5062,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,Z5871,Z2240,Z2240⟩,⟨(R Z3207 u110 110),Z6899,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z599,Z4422,(R Z7788 u118 118),Z599⟩,⟨(R u32 Z1642 32),Z5218,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6286,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3432,(R Z7080 u77 77),Z3432,Z3432⟩⟩,⟨⟨(R u50 Z902 50),Z4678,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1911,Z5394,Z1911,Z1911⟩,⟨(R u50 Z2751 50),(R (R Z6550 u98 98) u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3660,(R (R Z7343 u89 89) u98 98),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z250,Z3986,(R Z7488 u77 77),Z250⟩,⟨Z1329,(R Z4973 u23 23),Z1329,Z1329⟩,⟨(R Z2131 u73 73),Z5700,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3075,(R Z6795 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z404,Z4218,(R Z7714 u89 89),Z404⟩,⟨(R (R Z1516 u77 77) u85 85),Z5093,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2275 112),Z6040,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3254,(R Z6954 u118 118),Z3254,Z3254⟩⟩,⟨⟨Z644,Z4486,(R Z7824 u118 118),Z644⟩,⟨(R u96 Z1658 96),Z5259,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),(R (R Z6330 u77 77) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3460,(R (R Z7123 u89 89) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u19 Z992 19),Z4732,(R u19 Z992 19),(R u19 Z992 19)⟩,⟨Z1954,Z5478,Z1954,Z1954⟩,⟨Z2829,Z6614,Z2829,Z2829⟩,⟨Z3708,(R Z7361 u98 98),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,(R Z7372 u118 118),(R u1 Z8 1)⟩,⟨(R u116 Z1031 116),Z4763,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1977,Z5503,Z1977,Z1977⟩,⟨(R Z2838 u115 115),Z6628,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z264,Z4006,(R (R Z7517 u89 89) u118 118),Z264⟩,⟨(R u74 Z1350 74),Z4979,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2144,Z5710,Z2144,Z2144⟩,⟨(R u116 Z3086 116),Z6802,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4236,(R (R Z7724 u89 89) u118 118),(R u1 Z423 1)⟩,⟨(R u32 Z1521 32),Z5122,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z6058 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,(R (R Z6982 u89 89) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z693 u10 10),Z4502,Z7831,(R Z693 u10 10)⟩,⟨(R u50 Z1724 50),Z5265,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2469 48),(R Z6340 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3467,(R Z7129 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z91 1) 19),Z3823,(R Z7402 u77 77),(R u19 (R u1 Z91 1) 19)⟩,⟨Z1133,Z4904,Z1133,Z1133⟩,⟨Z2015,(R Z5541 u23 23),Z2015,Z2015⟩,⟨(R u113 Z2936 113),Z6698,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4066 u23 23),Z7535,(R Z296 u66 66)⟩,⟨Z1383,Z5006,Z1383,Z1383⟩,⟨Z2204,Z5749,Z2204,Z2204⟩,⟨Z3134,(R Z6844 u98 98),Z3134,Z3134⟩⟩,⟨⟨Z522,Z4310,(R Z7744 u98 98),Z522⟩,⟨(R u96 Z1559 96),Z5161,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,(R Z6111 u77 77),Z2333,Z2333⟩,⟨Z3323,Z7006,Z3323,Z3323⟩⟩,⟨⟨Z748,Z4556,Z748,Z748⟩,⟨(R Z1813 u67 67),Z5303,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2519 113),Z6397,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3533,Z7157,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R (R Z7445 u77 77) u98 98),Z159⟩,⟨(R u32 Z1212 32),Z4933,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R Z5584 u23 23),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,Z6730,Z2991,Z2991⟩⟩,⟨⟨(R Z347 u67 67),Z4124,(R Z7560 u118 118),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z5044,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨Z3163,(R Z6877 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R Z563 u67 67),(R Z4382 u23 23),(R Z7768 u98 98),(R Z563 u67 67)⟩,⟨(R u96 Z1605 96),Z5196,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R Z6255 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3388,(R Z7063 u118 118),Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4630,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1866 u98 98),Z5356,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6524 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3616,(R Z7306 u77 77),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3879,(R Z7467 u77 77),(R u1 Z205 1)⟩,⟨Z1250,Z4950,Z1250,Z1250⟩,⟨(R u112 Z2071 112),Z5662,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,Z6771,Z3032,Z3032⟩⟩,⟨⟨Z382,Z4182,(R (R Z7700 u89 89) u118 118),Z382⟩,⟨(R u21 Z1474 21),Z5067,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2248 48),Z5956,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3228,(R (R Z6935 u77 77) u89 89),Z3228,Z3228⟩⟩,⟨⟨Z621,Z4442,(R Z7798 u118 118),Z621⟩,⟨(R u96 Z1647 96),(R Z5227 u23 23),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R (R Z6308 u77 77) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,Z7087,Z3439,Z3439⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4698,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1922,(R Z5423 u23 23),Z1922,Z1922⟩,⟨Z2795,(R Z6560 u98 98),Z2795,Z2795⟩,⟨Z3670,(R Z7349 u89 89),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z7381,(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1063 u17 17) 21) u23 23),Z4779,(R (R u21 (R Z1063 u17 17) 21) u23 23),(R (R u21 (R Z1063 u17 17) 21) u23 23)⟩,⟨Z1993,(R Z5511 u23 23),Z1993,Z1993⟩,⟨Z2864,Z6644,Z2864,Z2864⟩⟩,⟨⟨Z270,Z4022,(R Z7521 u89 89),Z270⟩,⟨Z1360,Z4991,Z1360,Z1360⟩,⟨(R Z2162 u10 10),Z5720,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3094,(R (R Z6829 u89 89) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u74 Z498 74),Z4250,(R Z7730 u89 89),(R u74 Z498 74)⟩,⟨(R u32 Z1531 32),Z5138,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,(R Z6064 u98 98),Z2304,Z2304⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6990 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z714 74),Z4514,(R Z7846 u118 118),(R u74 Z714 74)⟩,⟨(R u50 Z1728 50),Z5270,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2475 112),(R Z6358 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,(R Z7134 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R Z7409 u77 77),(R u1 Z101 1)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4921,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2019,(R Z5545 u23 23),Z2019,Z2019⟩,⟨Z2959,Z6713,Z2959,Z2959⟩⟩,⟨⟨Z309,Z4074,Z7539,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),Z5019,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2211,Z5785,Z2211,Z2211⟩,⟨Z3143,Z6848,Z3143,Z3143⟩⟩,⟨⟨Z529,Z4330,(R (R Z7749 u98 98) u118 118),Z529⟩,⟨(R u32 Z1573 32),Z5173,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2343 u77 77) u110 110),(R Z6132 u98 98),(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,⟨Z3327,(R Z7017 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z769,Z4578,Z769,Z769⟩,⟨Z1818,Z5307,Z1818,Z1818⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z6496 u89 89) u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3560,Z7167,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z185,Z3864,(R (R Z7450 u77 77) u98 98),Z185⟩,⟨(R u32 Z1219 32),(R Z4938 u23 23),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),Z5603,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2997 u114 114),(R Z6737 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z352 u67 67),Z4138,Z7565,(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),Z5054,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨Z3179,Z6887,Z3179,Z3179⟩⟩,⟨⟨(R Z586 u10 10),(R Z4394 u23 23),Z7774,(R Z586 u10 10)⟩,⟨Z1624,Z5201,Z1624,Z1624⟩,⟨(R u48 Z2403 48),(R Z6274 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7067,Z3395,Z3395⟩⟩,⟨⟨Z883,Z4646,Z883,Z883⟩,⟨(R (R Z1896 u33 33) u53 53),Z5363,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2724 113),(R Z6532 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3620,Z7312,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3883,(R Z7473 u77 77),(R u1 Z212 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z4966 u23 23),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2079,Z5669,Z2079,Z2079⟩,⟨Z3044,Z6778,Z3044,Z3044⟩⟩,⟨⟨Z389,(R Z4198 u23 23),(R Z7705 u89 89),Z389⟩,⟨(R u21 Z1484 21),Z5071,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2255 48),(R Z5986 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3236,(R Z6943 u77 77),Z3236,Z3236⟩⟩,⟨⟨Z631,Z4458,(R Z7808 u118 118),Z631⟩,⟨(R u96 Z1651 96),Z5237,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z6314 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3449,Z7092,Z3449,Z3449⟩⟩,⟨⟨(R (R u19 (R Z957 u17 17) 19) u23 23),Z4710,(R (R u19 (R Z957 u17 17) 19) u23 23),(R (R u19 (R Z957 u17 17) 19) u23 23)⟩,⟨Z1930,Z5445,Z1930,Z1930⟩,⟨(R (R (R Z2813 u23 23) u51 51) u53 53),(R Z6568 u98 98),(R (R (R Z2813 u23 23) u51 51) u53 53),(R (R (R Z2813 u23 23) u51 51) u53 53)⟩,⟨Z3688,(R Z7353 u98 98),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7390 u118 118),(R u1 Z38 1)⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u23 23) u53 53),(R Z4818 u23 23),(R (R (R u21 (R Z1068 u17 17) 21) u23 23) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u23 23) u53 53)⟩,⟨Z2002,(R Z5528 u23 23),Z2002,Z2002⟩,⟨(R u116 Z2873 116),(R Z6676 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z282,Z4038,(R (R Z7526 u98 98) u118 118),Z282⟩,⟨(R u19 Z1369 19),Z4995,(R u19 Z1369 19),(R u19 Z1369 19)⟩,⟨(R u74 Z2178 74),Z5730,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3108,(R Z6835 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4266,(R Z7734 u98 98),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),Z5142,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,(R Z6084 u118 118),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6994 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z736,Z4530,Z736,Z736⟩,⟨Z1765,Z5275,Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z6364 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3519,(R Z7140 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R (R Z7436 u77 77) u89 89),Z141⟩,⟨Z1184,Z4925,Z1184,Z1184⟩,⟨Z2023,(R Z5555 u23 23),Z2023,Z2023⟩,⟨(R u50 Z2964 50),(R Z6720 u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z328,Z4090,Z7545,Z328⟩,⟨(R (R Z1412 u83 83) u89 89),Z5029,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2217,Z5801,Z2217,Z2217⟩,⟨Z3151,(R Z6858 u118 118),Z3151,Z3151⟩⟩,⟨⟨Z538,Z4350,(R (R Z7759 u98 98) u118 118),Z538⟩,⟨(R u32 Z1579 32),Z5184,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z6142,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7035,Z3335,Z3335⟩⟩,⟨⟨(R Z774 u77 77),Z4594,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1840,(R Z5330 u23 23),Z1840,Z1840⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6504 u89 89),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3572,(R (R Z7296 u77 77) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3871,(R Z7454 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z4942,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z5624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,Z6745,Z3006,Z3006⟩⟩,⟨⟨Z357,Z4150,(R (R Z7690 u89 89) u98 98),Z357⟩,⟨(R u96 Z1450 96),(R Z5059 u23 23),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,Z5866,Z2237,Z2237⟩,⟨Z3184,(R Z6896 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z593 74),(R Z4410 u23 23),Z7780,(R u74 Z593 74)⟩,⟨(R u32 Z1632 32),Z5212,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z6282,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,(R Z7075 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u50 Z898 50),Z4666,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1901,Z5376,Z1901,Z1901⟩,⟨Z2748,(R Z6540 u98 98),Z2748,Z2748⟩,⟨Z3651,Z7317,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3974,(R Z7484 u77 77),(R u65 Z233 65)⟩,⟨Z1314,(R Z4970 u23 23),Z1314,Z1314⟩,⟨(R (R Z2108 u33 33) u57 57),Z5692,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z3050 u115 115),(R (R Z6788 u77 77) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z400,Z4212,(R Z7710 u89 89),Z400⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5078,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6026,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3251,(R Z6949 u98 98),Z3251,Z3251⟩⟩,⟨⟨Z639,Z4478,Z7813,Z639⟩,⟨(R u96 Z1655 96),Z5253,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R Z6320 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,(R Z7119 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R (R u19 (R Z962 u17 17) 19) u23 23) u51 51),Z4722,(R (R (R u19 (R Z962 u17 17) 19) u23 23) u51 51),(R (R (R u19 (R Z962 u17 17) 19) u23 23) u51 51)⟩,⟨Z1937,Z5473,Z1937,Z1937⟩,⟨Z2822,Z6596,Z2822,Z2822⟩,⟨Z3704,(R Z7358 u98 98),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3763,Z7395,(R u1 Z45 1)⟩,⟨(R u21 Z1101 21),Z4854,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2009,(R Z5536 u23 23),Z2009,Z2009⟩,⟨(R u113 Z2924 113),(R Z6686 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z289,Z4056,(R Z7530 u98 98),Z289⟩,⟨Z1376,Z5000,Z1376,Z1376⟩,⟨Z2197,Z5744,Z2197,Z2197⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6839 u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z512,Z4282,(R Z7739 u98 98),Z512⟩,⟨(R u96 Z1549 96),Z5146,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z6100,Z2315,Z2315⟩,⟨Z3319,(R Z7000 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z740,Z4542,Z740,Z740⟩,⟨(R (R Z1789 u33 33) u51 51),Z5287,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2515 113),Z6374,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3525,Z7151,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z154,Z3855,(R (R Z7441 u77 77) u89 89),Z154⟩,⟨(R (R Z1197 u83 83) u85 85),Z4929,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2027,(R Z5565 u23 23),Z2027,Z2027⟩,⟨Z2982,(R Z6726 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z336,Z4106,Z7551,Z336⟩,⟨(R u32 Z1419 32),Z5034,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,Z5813,Z2224,Z2224⟩,⟨Z3155,(R Z6864 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z557,Z4366,(R Z7763 u98 98),Z557⟩,⟨(R u96 Z1601 96),Z5192,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6168,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,(R Z7058 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4610,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1852 116),Z5344,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2674 116),(R Z6518 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3591,(R Z7300 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z7460 u77 77),Z194⟩,⟨(R u96 Z1242 96),Z4946,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z5658,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6765,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4170,(R (R Z7695 u89 89) u98 98),Z377⟩,⟨(R u96 Z1457 96),Z5063,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,Z5872,Z2241,Z2241⟩,⟨(R (R Z3208 u110 110) u118 118),Z6918,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z600,Z4426,(R Z7789 u118 118),Z600⟩,⟨(R u96 Z1643 96),Z5220,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6287,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,(R Z7081 u77 77),Z3433,Z3433⟩⟩,⟨⟨(R u50 Z903 50),Z4682,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1912,Z5397,Z1912,Z1912⟩,⟨(R u50 Z2752 50),(R (R Z6552 u98 98) u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3663,(R Z7344 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z260,Z3990,(R (R Z7512 u89 89) u98 98),Z260⟩,⟨(R Z1330 u10 10),(R Z4974 u23 23),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2133 u73 73),Z5702,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3077 u52 52),(R Z6796 u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z405,Z4222,(R Z7715 u89 89),Z405⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5097,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6042 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3255,Z6955,Z3255,Z3255⟩⟩,⟨⟨Z671,Z4490,(R Z7825 u118 118),Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5260,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z6332 u77 77) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3462,(R Z7124 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R Z1015 u52 52),Z4739,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5479,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2833,Z6616,Z2833,Z2833⟩,⟨Z3710,Z7363,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37257 ok37257)
