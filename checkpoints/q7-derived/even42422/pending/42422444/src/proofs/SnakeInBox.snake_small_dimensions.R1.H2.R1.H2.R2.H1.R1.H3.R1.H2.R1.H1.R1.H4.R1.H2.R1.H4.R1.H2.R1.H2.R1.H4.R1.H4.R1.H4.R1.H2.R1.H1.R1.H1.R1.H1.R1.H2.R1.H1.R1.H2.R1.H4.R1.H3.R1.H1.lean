import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s29399 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 12819226791) (lf 8855256902879259574312) (lf 12819226791) (lf 12819226791)) (node (lf 122609439694991) (lf 1157562554194542628) (lf 122609439694991) (lf 122609439694991)) (node (lf 1990867) (lf 7748380198661611896868) (lf 1990867) (lf 1990867))) (node (node (lf 43433863667727) (lf 900805692213452828) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639127) (lf 9371864822732938641460) (lf 12416639127) (lf 12416639127)) (node (lf 14564384979) (lf 9224119709167897591816) (lf 14564384979) (lf 14564384979)) (lf 68727731871803)) (node (node (lf 972878685320454294) (lf 1144026463994478659) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341807) (lf 9298239990318203011150) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 8559964868217642598414) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 1035927981531660455) (lf 9297915701458217795608) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14362984648) (lf 882794047180668942) (lf 14362984648) (lf 14362984648)) (node (lf 66528037642281) (lf 1098989367538040852) (lf 66528037642281) (lf 66528037642281)) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 8855392010868080934952) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 945866977925742625) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513108) (lf 9224254833649393369126) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82208726765350394861289480) (lf 783718698635870248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639465) (lf 9150666024534118629430) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 909804095509004300) (lf 8120901717) (lf 8120901717)) (lf 1144052310303523002)) (node (node (lf 52228882882575) (lf 1080983764853276707) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9372026973210245202010) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 9002749776382260445198) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 97318121824393) (lf 7379409283991684235292) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638143177) (lf 134151224066068) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 7453367393773962166294) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244363))) (node (node (node (lf 900812294652559497) (lf 702640711203520528) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16308986039) (lf 9150566939844758159404) (lf 16308986039) (lf 16308986039)) (node (lf 120410953375891) (lf 1157560360539963508) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672231) (lf 9224317903835385970762) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 46732801187861) (lf 918829986596020270) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 9298239979323086733370) (lf 1531963) (lf 1531963)) (node (lf 9150562459341049888920) (lf 134149814779916) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2105473)) (node (node (lf 1319071) (lf 7895918111459421437968) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 1157515273314795528) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 9224281842053018107918) (lf 1810593) (lf 1810593)) (lf 3326245)) (node (node (lf 8560118009301034107016) (lf 9150566931048665137180) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119860593524939) (lf 17248337958) (lf 119860593524939) (lf 119860593524939)) (node (lf 131956697825452) (lf 134151425392676) (lf 131956697825452) (lf 131956697825452)) (lf 3342675))) (node (node (node (lf 95118293082253) (lf 810731500307120152) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622757) (lf 8855364992568851546158) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771155) (lf 82472499068936) (lf 134704738771155) (lf 134704738771155)) (lf 113643749955258445950812216)) (node (node (lf 118208171532435) (lf 954863182198259747) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 9298276015816687157320) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967399051474) (lf 7748542315054057996300) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3285391)) (node (node (lf 99517413499013) (lf 8043708236831480463376) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 1157516373094875148) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 15570108436) (lf 15638241477) (lf 15638241477)) (lf 3440943)) (node (node (lf 12684992677) (lf 9298275992726942973982) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849485) (lf 17249026170) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 115462277578826) (lf 1974385) (lf 1974385)) (lf 3162467)))) (node (node (node (node (lf 1196164) (lf 3178869) (lf 1196164) (lf 1196164)) (node (lf 1450033) (lf 8043618178033072422952) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1044926383820439590) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 9224119724561060380708) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198713999) (lf 1116978477548462108) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292311) (lf 9150566944242804670516) (lf 12819292311) (lf 12819292311)) (node (lf 122609976631447) (lf 9002920909869565952008) (lf 122609976631447) (lf 122609976631447)) (lf 13946306041455445884986)) (node (node (lf 33537050976269) (lf 1080977167783411747) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 9150566961834990714964) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 91268994875406) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 1384489) (lf 7379517368183718068248) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1157552657113350158) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 1099005860212703252) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686289) (lf 9150566937645734903848) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1044946175029739594) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 9002956955159259398182) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 79724190736521) (lf 981877083783626787) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 8043681238323460374586) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 7231799293808627335180) (lf 8120901657) (lf 8120901657)) (lf 16980599029)) (node (node (lf 10551960982613844549646) (lf 1144034160575987747) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 96718788214909369626001440) (lf 9298276037806919712880) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 7748380186566983991310) (lf 17114587295) (lf 17114587295)) (lf 3375389)) (node (node (lf 97318121808009) (lf 9297915703657241051164) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 10805755926) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007723) (lf 9002920917566147346454) (lf 1007723) (lf 1007723)) (lf 3375437))) (node (node (node (lf 1155085) (lf 954842291477176336) (lf 1155085) (lf 1155085)) (node (lf 133053390700724) (lf 9372080991117006307372) (lf 133053390700724) (lf 133053390700724)) (node (lf 1089990970819895442) (lf 5534653800828964536328) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204310323415) (lf 9224480033421971603530) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650343447) (lf 981880382318559267) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414197357364871227) (lf 8855365006862502707272) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626341195859) (lf 7453223273088327909388) (lf 67626341195859) (lf 67626341195859)) (lf 1056881)) (node (node (lf 303139) (lf 8855193839290336739344) (lf 303139) (lf 303139)) (node (lf 9445588753034933305504) (lf 1157532865501102088) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 9076842997451894620174) (lf 2105553) (lf 2105553)) (lf 3260711)) (node (node (lf 1425580) (lf 9372080982320913285148) (lf 1425580) (lf 1425580)) (node (lf 1679437) (lf 13557309514) (lf 1679437) (lf 1679437)) (node (lf 7584178255) (lf 111061815083046) (lf 7584178255) (lf 7584178255)) (lf 3293529))) (node (node (node (lf 112711552966797) (lf 954846689523687448) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154597) (lf 9150539919346505515054) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206597) (lf 111059801817096) (lf 134705007206597) (lf 134705007206597)) (lf 136905775456441)) (node (node (lf 963870386017198226) (lf 954865381221548067) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 8043735291414593568844) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 8560235083095773691916) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 9372026932528314974224) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907840311429) (lf 1157559254048997388) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876133) (lf 747687700647411732) (lf 1876133) (lf 1876133)) (lf 3359031)) (node (node (lf 1548461) (lf 7379481348182792060968) (lf 1548461) (lf 1548461)) (node (lf 14832738501) (lf 1157516374705487908) (lf 14832738501) (lf 14832738501)) (node (lf 16175145137) (lf 137452510462026) (lf 16175145137) (lf 16175145137)) (lf 3309923)))) (node (node (node (node (lf 11074117765) (lf 3162487) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 9371783751342576058408) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 1157562554328760358) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 8560199067492894195748) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113261375783055) (lf 819741998096760862) (lf 113261375783055) (lf 113261375783055)) (node (lf 16577388695) (lf 9298276004821570879540) (lf 16577388695) (lf 16577388695)) (node (lf 16577716439) (lf 78074720927756) (lf 16577716439) (lf 16577716439)) (lf 140204713140411)) (node (node (lf 10478164998020239958028) (lf 981901273039798307) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325111) (lf 9298276022413756923988) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 127552879132686) (lf 6376087583) (lf 6376087583)) (lf 3490065)) (node (node (lf 57727112224777) (lf 9371846792941266337816) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098593321028) (lf 1157562552718147598) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 136904835915977) (lf 111060741341206) (lf 136904835915977) (lf 136904835915977)) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 3277179) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686353) (lf 9298239969427482083368) (lf 16174686353) (lf 16174686353)) (node (lf 1522263958689046594) (lf 1157562556744679498) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827109511223) (lf 8560199085085080240196) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850312) (lf 1144006672784883747) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 9371846811632964010042) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 9076473701182937939980) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 999903581619609750) (lf 1144046255204073539) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564833) (lf 1319041) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 9224119712466432475150) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 128104447385737) (lf 9371765730346996776988) (lf 128104447385737) (lf 128104447385737)) (node (lf 58829979623499) (lf 1157552657650221078) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517037) (lf 9224317875248083648534) (lf 16980517037) (lf 16980517037)) (lf 3490125))) (node (node (node (lf 24740957921293) (lf 981863889644314640) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 9150404811357684154414) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 7748263089678137262088) (lf 64327135158341) (lf 64327135158341)) (lf 9372063017957968363702)) (node (node (lf 1252047979033067543) (lf 1116988373153112110) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845889723) (lf 8855401035659521736776) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439179) (lf 9002758782482003574796) (lf 121510733439179) (lf 121510733439179)) (lf 2105585)) (node (node (lf 1315075283132653602) (lf 8855220860888101011472) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1613893) (lf 1157559253780561928) (lf 1613893) (lf 1613893)) (node (lf 876579) (lf 9224480000436622770190) (lf 876579) (lf 876579)) (lf 3424553)) (node (node (lf 26941055082509) (lf 7822176178857304195102) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493409292) (lf 17248698450) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7583948847) (lf 135251071254566) (lf 7583948847) (lf 7583948847)) (lf 3539291))) (node (node (node (lf 918828892453732493) (lf 1080947480969371672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 9150548926545760272430) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 135249057988616) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445854497302006923448)) (node (node (lf 48929945329673) (lf 981894675969933347) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 9372026965513663807564) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 9224470992137856385036) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 30239724216359) (lf 7379400274593406222360) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878649892996) (lf 141296773791758) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 882796790993436692) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 11611185293) (lf 8855220874082240544808) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1157536165915082788) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 137453047332946) (lf 16846332147) (lf 16846332147)) (lf 3260777)))) (node (node (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 9371846801737359360040) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 1157552660737228868) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205973) (lf 7453367402570055188518) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26939175854093) (lf 1116979577060089886) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 9371846809433940754486) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 675616911396077580) (lf 1777753) (lf 1777753)) (lf 1144052860663513306)) (node (node (lf 120958896832669) (lf 1135023662652096547) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819292335) (lf 9372026971011221946454) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 6125057700878335901710) (lf 14967070927) (lf 14967070927)) (lf 3293461)) (node (node (lf 97318121824421) (lf 9298239960631389061144) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270277) (lf 141300398063636) (lf 14564270277) (lf 14564270277)) (node (lf 132506789159081) (lf 135249997512726) (lf 132506789159081) (lf 132506789159081)) (lf 3490121))) (node (node (node (lf 756688309946753156) (lf 3359103) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12550840467) (lf 9372080988917983051816) (lf 12550840467) (lf 12550840467)) (node (lf 133605092925651) (lf 1157562557281550418) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537923153974) (lf 9224317900536851087428) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1728659) (lf 981879282806915107) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 9298113878533520130106) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 107761535320076) (lf 14564368537) (lf 14564368537)) (lf 1153061709118619838)) (node (node (lf 270367) (lf 6420151563962208682000) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 141296371138568) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 9224254820455253835790) (lf 1826977) (lf 1826977)) (lf 3195173)) (node (node (lf 8560118009301034123428) (lf 9371873816738053865500) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99740291179273090748661770) (lf 11007172644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369609389) (lf 107763145932836) (lf 15369609389) (lf 15369609389)) (lf 3195219))) (node (node (node (lf 9887797112474236461066) (lf 1143993478645571600) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987297813) (lf 9150485876150976970798) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 7453124191697502322696) (lf 64327135043605) (lf 64327135043605)) (lf 66528440393833)) (node (node (lf 118207768879251) (lf 954862082686615587) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 9298140907827865796680) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 7748515293456293724172) (lf 138003676356819) (lf 138003676356819)) (lf 3219847)) (node (node (lf 95119098552453) (lf 7822320286348798918672) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463588810818) (lf 10805673996) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1990887) (lf 11140382740) (lf 1990887) (lf 1990887)) (lf 3457325)) (node (node (lf 11068316686594672459788) (lf 8855220868584682405918) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849541) (lf 17248977012) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740367212622) (lf 127556503011396) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3473761))) (node (node (node (lf 17043571204107) (lf 1143997876692082712) (lf 17043571204107) (lf 17043571204107)) (node (lf 11437260579666835849238) (lf 9150666020136072118318) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426915254355) (lf 7231871349203642138632) (lf 65426915254355) (lf 65426915254355)) (lf 69827377979483)) (node (node (lf 119307280507017) (lf 1144024264971190339) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 9371909873022863589454) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 945833992576466958) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 100617059377319) (lf 6420223625954293252120) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503843529) (lf 17248141326) (lf 15503843529) (lf 15503843529)) (node (lf 16577781927) (lf 1125991174495322132) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 3154436111) (lf 8043591156435308150824) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 1157552658589745188) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 135256305746036) (lf 16577880275) (lf 16577880275)) (lf 3244399))))) (node (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (node (lf 11745419407) (lf 9150404808059149271080) (lf 11745419407) (lf 11745419407)) (node (lf 14966972559) (lf 1157532867514368038) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 9961593097067841052682) (lf 954848888546943004) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16577405111) (lf 8855392017465150701620) (lf 16577405111) (lf 16577405111)) (node (lf 16577667287) (lf 7453367386077380771848) (lf 16577667287) (lf 16577667287)) (lf 69827243630651)) (node (node (lf 7969822190145161576584) (lf 954876376337989667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 9372062995410194464846) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 9002686725987477143566) (lf 16980353237) (lf 16980353237)) (lf 3195149)) (node (node (lf 126455515512999) (lf 7379472332187444281368) (lf 126455515512999) (lf 126455515512999)) (node (lf 15436726472) (lf 1157532865903755278) (lf 15436726472) (lf 15436726472)) (node (lf 62129453998121) (lf 1107996566926999572) (lf 62129453998121) (lf 62129453998121)) (lf 3506497))) (node (node (node (lf 1188989886728896521) (lf 3449251) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702673) (lf 8855401018067335692328) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 945866983227408458) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 7748542329347709157414) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82209907429036952849072140) (lf 900812289283219496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 9372026953419035902006) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 945832893064839180) (lf 5973385241) (lf 5973385241)) (lf 2072701)) (node (node (lf 10551816850933027094542) (lf 1117012562409111587) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 17114325151) (lf 9298276025712291807322) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 9076536752677232869390) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 101716168335497) (lf 6641584557038233780252) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270217) (lf 141303619682324) (lf 14564270217) (lf 14564270217)) (node (lf 9150634525732254580904) (lf 9224254824853300346902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260747))) (node (node (node (lf 1006739467) (lf 756683906732064784) (lf 1006739467) (lf 1006739467)) (node (lf 16308953235) (lf 9298239971626505338924) (lf 16308953235) (lf 16308953235)) (node (lf 1089990970954121427) (lf 1157562559563251828) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775440055) (lf 9003056054142271029322) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1243039680132481045) (lf 927837185984806947) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 172627486801979) (lf 9372026955618059157562) (lf 172627486801979) (lf 172627486801979)) (node (lf 1794139) (lf 135249326424076) (lf 1794139) (lf 1794139)) (lf 1056895)) (node (node (lf 1319069) (lf 6420223621556246741008) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 747686057956655112) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 8560235084195285319694) (lf 1777873) (lf 1777873)) (lf 3162407)) (node (node (lf 12550791341) (lf 9298239962830412316700) (lf 12550791341) (lf 12550791341)) (node (lf 13826097355) (lf 13154656324) (lf 13826097355) (lf 13826097355)) (node (lf 138554572898476) (lf 135250937036836) (lf 138554572898476) (lf 138554572898476)) (lf 3391829))) (node (node (node (lf 112711552868493) (lf 900803493190197272) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443187381) (lf 9150512897748741242926) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785989) (lf 90169080578056) (lf 121510330785989) (lf 121510330785989)) (lf 113643749955258445145505848)) (node (node (lf 118209782210711) (lf 981884780365135907) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 9372062992111659581512) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051466) (lf 8560199054298754662412) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3293443)) (node (node (lf 125906229502117) (lf 9371873810140984098832) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 945844441829752844) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 16375513108) (lf 15638241445) (lf 15638241445)) (lf 3457327)) (node (node (lf 11611185293) (lf 9372080983420424912926) (lf 11611185293) (lf 11611185293)) (node (lf 13758980237) (lf 747687700647411745) (lf 13758980237) (lf 13758980237)) (node (lf 7584161873) (lf 127556905664586) (lf 7584161873) (lf 7584161873)) (lf 3195235)))) (node (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 3288719405) (lf 8855274917277769089064) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 1157552658723962918) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 7453367401470543560740) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 1134992876326117404) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577454263) (lf 9371927873127721943092) (lf 16577454263) (lf 16577454263)) (node (lf 16577650899) (lf 9076707886164538376200) (lf 16577650899) (lf 16577650899)) (lf 13946306040904549089338)) (node (node (lf 51129237020685) (lf 1117005965339246659) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 9150666041026793046100) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 107761669537806) (lf 16980353181) (lf 16980353181)) (lf 3326223)) (node (node (lf 22542605918217) (lf 9371765728147973521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 1098966829294845966) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551554600) (lf 90170020102166) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 3195259) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686381) (lf 9298140890235679752232) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 1157552661139882058) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298276040562678857908) (lf 9224317884044176670758) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6493974569610265067656) (lf 1080956277062393896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 8855337977568157040698) (lf 8120639513) (lf 8120639513)) (node (lf 103972048106303450790821912) (lf 7453160222693544607756) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16980549853)) (node (node (lf 86441664369572614550765582) (lf 1144034160575987779) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 9372063014101892137072) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 8560036925811680657422) (lf 778329) (lf 778329)) (lf 3391773)) (node (node (lf 128104984289445) (lf 7379472334386467536924) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 1157515274254319638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 876619) (lf 9076707893861119770646) (lf 876619) (lf 876619)) (lf 3391821))) (node (node (node (lf 24740957888523) (lf 954842291477438480) (lf 24740957888523) (lf 24740957888523)) (node (lf 133053122248850) (lf 7822230230848925761582) (lf 133053122248850) (lf 133053122248850)) (node (lf 1089990970954113170) (lf 76974940848136) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 140204310323383)) (node (node (lf 47830836387863) (lf 981880382318731310) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548475) (lf 9371873840927309676616) (lf 1548475) (lf 1548475)) (node (lf 67626072694859) (lf 7231871351402665394188) (lf 67626072694859) (lf 67626072694859)) (lf 2105599)) (node (node (lf 319523) (lf 9371702673355143708688) (lf 319523) (lf 319523)) (node (lf 565315) (lf 945844441561317384) (lf 565315) (lf 565315)) (node (lf 1712289) (lf 9224416950041839468558) (lf 1712289) (lf 1712289)) (lf 3309863)) (node (node (lf 1523884) (lf 6420223629252828135454) (lf 1523884) (lf 1523884)) (node (lf 42336231399437) (lf 13557047370) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584178223) (lf 115459861659686) (lf 7584178223) (lf 7584178223)) (lf 3359067))) (node (node (node (lf 774704907479523460) (lf 954846689523949592) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702591025317) (lf 9298113871936450363438) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 115457848393736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854497302812360920)) (node (node (lf 963870386419851410) (lf 981886979388424227) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 8855392030659290234956) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 9002956940865608237068) (lf 6241869909) (lf 6241869909)) (lf 3416479)) (node (node (lf 1026919682362613892) (lf 9372062961325334003728) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377182341) (lf 1157560353560641548) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 882795691481792532) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 1417357) (lf 7600842277067709333544) (lf 1417357) (lf 1417357)) (node (lf 121509793800333) (lf 882795697723179044) (lf 121509793800333) (lf 121509793800333)) (node (lf 16174948529) (lf 127557442535506) (lf 16174948529) (lf 16174948529)) (lf 3342691)))) (node (node (node (node (lf 13221601413) (lf 3211639) (lf 13221601413) (lf 13221601413)) (node (lf 3288703017) (lf 7600959370658021179432) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 1157536168062566468) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 9002920925262728740900) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113261375897743) (lf 837756396002107422) (lf 113261375897743) (lf 113261375897743)) (node (lf 105015642742935) (lf 9372080995515052818484) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 7231763265011608305676) (lf 14967038103) (lf 14967038103)) (lf 139105067229371)) (node (node (lf 85837127663781805736230924) (lf 1080980466318344227) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 9372062998708729348180) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 134149948997646) (lf 6376054815) (lf 6376054815)) (lf 3522833)) (node (node (lf 89462576903014139050622984) (lf 7822338305145354944536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12101532535098593320968) (lf 1318932) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136904835899593) (lf 115458787917846) (lf 136904835899593) (lf 136904835899593)) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550856885) (lf 9372026945722454507560) (lf 12550856885) (lf 12550856885)) (node (lf 1522266157712302146) (lf 1157552661676752978) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528440148023) (lf 9002920942854914785348) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252833928) (lf 1144006672785104936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 7822338323837052616762) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 9224047653772882788364) (lf 14564384921) (lf 14564384921)) (lf 8523833463)) (node (node (lf 999903581619609742) (lf 1144050653250650147) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105535) (lf 1157502079175065608) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 7453367389375915655182) (lf 1827033) (lf 1827033)) (lf 3408159)) (node (node (lf 128104984289417) (lf 7527172387765978988572) (lf 128104984289417) (lf 128104984289417)) (node (lf 50032947060747) (lf 1157560354231730198) (lf 50032947060747) (lf 50032947060747)) (node (lf 16174915757) (lf 9076897045045469675542) (lf 16174915757) (lf 16174915757)) (lf 3359055))) (node (node (node (lf 42333143965709) (lf 1080943082922860560) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 9371783754641110941742) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 9002641686692668473352) (lf 46734814781461) (lf 46734814781461)) (lf 9150697582724241866934)) (node (node (lf 1252047979033116695) (lf 1135002771931029550) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845889723) (lf 9150548940839411433544) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 9076545758776975998988) (lf 138003542139091) (lf 138003542139091)) (lf 3162371)) (node (node (lf 1315079681179164706) (lf 7379508356586416799760) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 11953868503918762827842) (lf 1157560353292206088) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 194620672196642) (lf 10066509844) (lf 194620672196642) (lf 194620672196642)) (lf 3457321)) (node (node (lf 11068316686594672459788) (lf 7895963155152276619294) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082885) (lf 15570575464) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523702351) (lf 137450094542886) (lf 8523702351) (lf 8523702351)) (lf 3318163))) (node (node (node (lf 918828892453707908) (lf 1116976278525206552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 9371909855430677545006) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 137448081276936) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854496202495295672)) (node (node (lf 84628054252200188107210772) (lf 1080973869248479299) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 9372062994310682837068) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 9529622542) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 1324083581899038754) (lf 6198817661073102192664) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1026937276696404100) (lf 725162012908371982) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1908967) (lf 945847186716147732) (lf 1908967) (lf 1908967)) (lf 3391803)) (node (node (lf 1433647) (lf 9150368779262130241576) (lf 1433647) (lf 1433647)) (node (lf 5302214671) (lf 945846092506480676) (lf 5302214671) (lf 5302214671)) (node (lf 16443662547) (lf 134155988795496) (lf 16443662547) (lf 16443662547)) (lf 3309929)))) (node (node (node (node (lf 22541666230281) (lf 3342711) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 8855364989270316662824) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 1157559257807093828) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 7748515307749944885286) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898509) (lf 1134993975837745182) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655849) (lf 9371900852629469298742) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 9395404812) (lf 5973401685) (lf 5973401685)) (lf 1144052860663513274)) (node (node (lf 990895282853224588) (lf 1144030862041055267) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 9372081014206750490710) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 7453223274187839537166) (lf 17114587355) (lf 17114587355)) (lf 3326229)) (node (node (lf 101716168335525) (lf 9372026936926361485336) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012101) (lf 141300800765972) (lf 15638012101) (lf 15638012101)) (node (lf 136904835670185) (lf 137449020801046) (lf 136904835670185) (lf 136904835670185)) (lf 3539273))) (node (node (node (lf 900803498022609028) (lf 3383707) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16308986037) (lf 7527172396562072010796) (lf 16308986037) (lf 16308986037)) (node (lf 118211795902611) (lf 1157559260223012968) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684412239320891446) (lf 8560235117180634153034) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 29139004497941) (lf 1144008871808172067) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 8855419042361449857082) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 111060070252556) (lf 16711885001) (lf 16711885001)) (lf 9445881521099733975230)) (node (node (lf 270365) (lf 7379382255796850196496) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 1157507576733286408) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 7748542316153569624078) (lf 1810649) (lf 1810649)) (lf 3227941)) (node (node (lf 8560081976655523119240) (lf 8855392004271011168284) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99740291233316286277107722) (lf 11006910500) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980222125) (lf 111061680865316) (lf 16980222125) (lf 16980222125)) (lf 3227987))) (node (node (node (lf 9887797121270329483274) (lf 702645109250031640) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11363464596172608667668) (lf 9371846805035894243374) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 102762974726248130400632900) (lf 8559928836122088685576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528440295513)) (node (node (lf 100615985504407) (lf 981883680853491747) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124077) (lf 9371927884122838220872) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 9002893890470824935436) (lf 138003407855819) (lf 138003407855819)) (lf 3227907)) (node (node (lf 125905692598437) (lf 9150485859658302554128) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857246274) (lf 17248124940) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16242229476) (lf 13153894420) (lf 16242229476) (lf 16242229476)) (lf 3506477)) (node (node (lf 11879686309) (lf 7822338308443889827870) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 16510099574) (lf 13758980293) (lf 13758980293)) (node (lf 1648386740367212590) (lf 134153572876356) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3490145))) (node (node (node (lf 25840603766799) (lf 711654507528044572) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544570728486) (lf 9372026949020989390894) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 48934106587159) (lf 7453232278088559411208) (lf 48934106587159) (lf 48934106587159)) (lf 69827377979451)) (node (node (lf 119309428007049) (lf 981896874993221667) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091053) (lf 9298140911126400680014) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1098956382188765198) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 127005875314855) (lf 6715371531134182948888) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503909065) (lf 1157515273717448718) (lf 15503909065) (lf 15503909065)) (node (lf 1892519) (lf 909834881834975252) (lf 1892519) (lf 1892519)) (lf 3375425)) (node (node (lf 11142112670088899641358) (lf 9297969753449839362088) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448463) (lf 1157559255659610148) (lf 14027448463) (lf 14027448463)) (node (lf 2023667) (lf 137455329034356) (lf 2023667) (lf 2023667)) (lf 3260783))))) (node (node (node (node (node (lf 141841429446666) (lf 3457393) (lf 141841429446666) (lf 141841429446666)) (node (lf 12819226767) (lf 9371765736944066543656) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378728590) (lf 1157536166049300518) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867093) (lf 9002758795676143108132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593105863934074890) (lf 981870486713819164) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 101717107859607) (lf 9150539922645040398388) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384919) (lf 7748542312855034740744) (lf 14564384919) (lf 14564384919)) (lf 69827243499579)) (node (node (lf 972878685320454280) (lf 963883575726948419) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 9372081009808703979598) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 9224047654872394416142) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 126456052383911) (lf 7379481339386699038744) (lf 126456052383911) (lf 126456052383911)) (node (lf 15436792008) (lf 1157540562485264398) (lf 15436792008) (lf 15436792008)) (node (lf 66527500509225) (lf 1126010965704917012) (lf 66527500509225) (lf 66527500509225)) (lf 3522881))) (node (node (node (lf 1188989886728962057) (lf 3473785) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686383) (lf 9150548923247225389096) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 945866981079924810) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618382004) (lf 8560199068592405823526) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907429036952849072136) (lf 918826688061136936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 9372062982216054931510) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 1098955282677137420) (lf 8120901705) (lf 8120901705)) (lf 114852675792889672658288700)) (node (node (lf 10551960966121102950414) (lf 1117012562409111619) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 516145) (lf 9372063002007264231514) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 9224110705267177717774) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 128105521160359) (lf 7379454319987958022172) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012041) (lf 141303753916436) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579047833768) (lf 7748542320551616135190) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293515))) (node (node (node (lf 5033271307) (lf 900799095143686160) (lf 5033271307) (lf 5033271307)) (node (lf 16308986003) (lf 9372026947921477763116) (lf 16308986003) (lf 16308986003)) (node (lf 981902380739747986) (lf 1157562559697469558) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775308983) (lf 9076897073632771997770) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243039680132513813) (lf 927837185984978990) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1414197357364871227) (lf 9298276008120105762874) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 51133398278219) (lf 137448349712396) (lf 51133398278219) (lf 51133398278219)) (lf 1056893)) (node (node (lf 1319065) (lf 6641584550441164013584) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 1157516372826439688) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 9002956941965119864846) (lf 2105561) (lf 2105561)) (lf 3211559)) (node (node (lf 12483674284) (lf 9372026939125384740892) (lf 12483674284) (lf 12483674284)) (node (lf 14631403723) (lf 17248583748) (lf 14631403723) (lf 14631403723)) (node (lf 138553767592108) (lf 137449960325156) (lf 138553767592108) (lf 138553767592108)) (lf 3424597))) (node (node (node (lf 95118293049477) (lf 918817891968114712) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685058213) (lf 9298086850338686091310) (lf 12685058213) (lf 12685058213)) (node (lf 134704470319301) (lf 91268592222216) (lf 134704470319301) (lf 134704470319301)) (lf 113643749955257345633878072)) (node (node (lf 819742003801809042) (lf 1144014369366392867) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 9372081006510169096264) (lf 8389107765) (lf 8389107765)) (node (lf 1126020867820241098) (lf 9002920912068589207564) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3318163)) (node (node (lf 810742502202318980) (lf 8855391997673941401616) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907571875973) (lf 1044923633632083980) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007269) (lf 16509747220) (lf 2007269) (lf 2007269)) (lf 3506479)) (node (node (lf 1417381) (lf 8043555127638289121320) (lf 1417381) (lf 1417381)) (node (lf 14027432133) (lf 747687708901818404) (lf 14027432133) (lf 14027432133)) (node (lf 7584161841) (lf 134153975529546) (lf 7584161841) (lf 7584161841)) (lf 3228003)))) (node (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 3288719401) (lf 9150422822457658785832) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 1157559255793827878) (lf 5436448841) (lf 5436448841)) (node (lf 1675407239156768852) (lf 9002893903664964468772) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 95668115996815) (lf 1144000075715338268) (lf 95668115996815) (lf 95668115996815)) (node (lf 12282290327) (lf 9298239976024551850036) (lf 12282290327) (lf 12282290327)) (node (lf 14430134423) (lf 8560235080896750436360) (lf 14430134423) (lf 14430134423)) (lf 140204713140467)) (node (node (lf 10478020867438799912972) (lf 1144027563506122787) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8523341871) (lf 9298239993616737894484) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 111060204470286) (lf 1826911) (lf 1826911)) (lf 3440913)) (node (node (lf 57727112241189) (lf 7379535382582227583000) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1157559254183215118) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621361843598065704) (lf 91269531746326) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653521) (lf 9371927866530652176424) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 1157559258209747018) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9224416963235979001894) (lf 2023543) (lf 2023543))) (node (node (lf 7674566190327676371080) (lf 1116985074618007587) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 9150485882748046737466) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 7748308127873434304524) (lf 14564384981) (lf 14564384981)) (lf 16980549821)) (node (node (lf 855771900802154638) (lf 1117024657037197379) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564857) (lf 9372081028500401651824) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 9002758783581515202574) (lf 761937) (lf 761937)) (lf 3440925)) (node (node (lf 101716168319113) (lf 7379481341585722294300) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 1157516373765963798) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 9224281846451064619030) (lf 8255266891) (lf 8255266891)) (lf 3440973))) (node (node (node (lf 42333143932939) (lf 963849490866397200) (lf 42333143932939) (lf 42333143932939)) (node (lf 133053390684306) (lf 9371756733043346669614) (lf 133053390684306) (lf 133053390684306)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (lf 140204310192311)) (node (node (lf 47832447000599) (lf 1080959575597105187) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845873339) (lf 8855392028460266979400) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608357357961290) (lf 7453232280287582666764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105597)) (node (node (lf 1351717) (lf 7379472327789397770256) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1044923633363648520) (lf 614467) (lf 614467)) (node (lf 9445732885817342951584) (lf 9076897040647423164430) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326247)) (node (node (lf 1523886) (lf 6715371534432717832222) (lf 1523886) (lf 1523886)) (node (lf 12249052440094493458500) (lf 17248632906) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8523751503) (lf 127554489745446) (lf 8523751503) (lf 8523751503)) (lf 3440987))) (node (node (node (lf 918820095555379332) (lf 981868287690563608) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702859460773) (lf 9371900848231422787630) (lf 134702859460773) (lf 134702859460773)) (node (lf 990910679573217476) (lf 127552476479496) (lf 990910679573217476) (lf 990910679573217476)) (lf 9445854497302812360888)) (node (node (lf 1253401) (lf 1144016568389681187) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 9150539935839179931724) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 9076743917160580661260) (lf 6241869901) (lf 6241869901)) (lf 3449251)) (node (node (lf 1026919682631049348) (lf 9372080975723843518480) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276964864197) (lf 1157562552583929868) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547813) (lf 909817289648668692) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 11879686309) (lf 7822203205952626606120) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 1157532867380150308) (lf 13758931085) (lf 13758931085)) (node (lf 1153054011328954544) (lf 134154512400466) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3178857)))) (node (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 3288702993) (lf 7822320299542938452008) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 945863684692525124) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 9076707901557701165092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 954849988058570782) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 8855337975369133785142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 7453124193896525578252) (lf 16577650839) (lf 16577650839)) (lf 139105067032763)) (node (node (lf 103364831715468) (lf 1117009263874179107) (lf 103364831715468) (lf 103364831715468)) (node (lf 12819325087) (lf 9372081013107238862932) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 135249460641806) (lf 8523603999) (lf 8523603999)) (lf 3178773)) (node (node (lf 89464347826477860678582308) (lf 8855419023669752184856) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99135754527527676485861384) (lf 2105364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 127553416003606) (lf 128108474212521) (lf 128108474212521)) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 12282405011) (lf 9298275998224501112872) (lf 12282405011) (lf 12282405011)) (node (lf 1522266157846519874) (lf 1157559258746617938) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69826975031351) (lf 9076707919149887209540) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237139) (lf 819749694678155308) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 8043708259921224646714) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 90169349013516) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843072142) (lf 1144050653250650179) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548473) (lf 725157614459142152) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 7748515294555805351950) (lf 1827025) (lf 1827025)) (lf 3490079)) (node (node (lf 128105521160329) (lf 7822338307344378200092) (lf 128105521160329) (lf 128105521160329)) (node (lf 58829040082955) (lf 1157562553255018518) (lf 58829040082955) (lf 58829040082955)) (node (lf 16980418765) (lf 9224480004834669281302) (lf 16980418765) (lf 16980418765)) (lf 3457359))) (node (node (node (lf 42334217707533) (lf 1116971880478695440) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 7600959373956556062766) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 9076428662987640897544) (lf 64327135158293) (lf 64327135158293)) (lf 9372058511608756486326)) (node (node (lf 87421443301523) (lf 1144009971319816227) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056379) (lf 8855419050058031251528) (lf 2056379) (lf 2056379)) (node (lf 138003542139083) (lf 9224119711366920847372) (lf 138003542139083) (lf 138003542139083)) (lf 3187075)) (node (node (lf 1315079681447600162) (lf 9371765723749927010320) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 11953868503918762827842) (lf 141296639574028) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1892581) (lf 747680004065902612) (lf 1892581) (lf 1892581)) (lf 3375405)) (node (node (lf 1351112876781576228) (lf 8855193846986918133790) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 14027432139) (lf 17248878696) (lf 14027432139) (lf 14027432139)) (node (lf 8523702319) (lf 111063828348996) (lf 8523702319) (lf 8523702319)) (lf 3408225))) (node (node (node (lf 7527046286980976582788) (lf 1134990677302861848) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65425170161703) (lf 8855419035764380090414) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716100) (lf 6125057697579801018376) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2056315)) (node (node (lf 84628054252200188107210760) (lf 1117002666804314147) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 9372081008709192351820) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 738668406630416398) (lf 6241755165) (lf 6241755165)) (lf 3383707)) (node (node (lf 1324087979945549858) (lf 7379409281792660979736) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1026937276964839556) (lf 1157507577135939598) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257831) (lf 1098969576328445972) (lf 15638257831) (lf 15638257831)) (lf 3473723)) (node (node (lf 3288719399) (lf 9297942731852075089960) (lf 3288719399) (lf 3288719399)) (node (lf 12322848423588720623630) (lf 1157540563961659428) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 2007283) (lf 135255500439656) (lf 2007283) (lf 2007283)) (lf 3342697)))) (node (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 9150512894450206359592) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1157560357318737988) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 9002893904764476096550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854089) (lf 1144001175226703902) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 8043744286519220420662) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 747674506507747340) (lf 8120901719) (lf 8120901719)) (lf 1144052860663316666)) (node (node (lf 990895282853224588) (lf 1144030862041055299) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325175) (lf 9150666044325327929434) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 7748371179367729233934) (lf 14967070879) (lf 14967070879)) (lf 3211543)) (node (node (lf 92919941079177) (lf 9298275989428408090648) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 141301337702420) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579048063176) (lf 6125057705276382412822) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162443))) (node (node (node (lf 900812294115631236) (lf 684626310546522128) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16308936851) (lf 8043708252224643252268) (lf 16308936851) (lf 16308936851)) (node (lf 133605361361107) (lf 1157560359734657128) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537855774774) (lf 9002956974950468698186) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46731190542357) (lf 819750794189783086) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 9150566947541339553850) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 115458116829196) (lf 14564270233) (lf 14564270233)) (lf 1153061709118423230)) (node (node (lf 270361) (lf 7822104113566684741648) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 10805641224) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 8560199055398266290190) (lf 1810641) (lf 1810641)) (lf 3260709)) (node (node (lf 8560118005452542083208) (lf 9371900838335818137628) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99740291233317385788735498) (lf 17248321572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573095116) (lf 115459727441956) (lf 138554573095116) (lf 138554573095116)) (lf 3277139))) (node (node (node (lf 95117487743109) (lf 756688304778575896) (lf 95117487743109) (lf 95117487743109)) (node (lf 11363716799950966136868) (lf 7896134300734210031662) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762089264516544363790356) (lf 9126969352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306077785)) (node (node (lf 118208171548823) (lf 1116991671687872547) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124061) (lf 9298239987019668127816) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 9076680866765797359628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3252619)) (node (node (lf 99517145063557) (lf 9298059812248247402512) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 738678858970333196) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908965) (lf 13556596756) (lf 1908965) (lf 1908965)) (lf 3359023)) (node (node (lf 11879686285) (lf 9150566932148176764958) (lf 11879686285) (lf 11879686285)) (node (lf 112713566560397) (lf 17248993398) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043382935598) (lf 135253084520516) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3514795))) (node (node (node (lf 43432789811215) (lf 756690503801831452) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544503480342) (lf 9372062977818008420398) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426781003799) (lf 7748380183268449107976) (lf 65426781003799) (lf 65426781003799)) (lf 68727732002907)) (node (node (lf 828750302635278472) (lf 1117004865827602499) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091037) (lf 9371927887421373104206) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 1125977980355641358) (lf 16980353243) (lf 16980353243)) (lf 3260681)) (node (node (lf 127005875364007) (lf 7895963151853741735960) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909071) (lf 747675612126429198) (lf 15503909071) (lf 15503909071)) (node (lf 1908841) (lf 945866977925742612) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 11879702695) (lf 7379517376979811090472) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1157560355171254308) (lf 14966972619) (lf 14966972619)) (node (lf 16846315731) (lf 137455463252086) (lf 16846315731) (lf 16846315731)) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 855780697969049742) (lf 7379535391378320605224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 1157540564095877158) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 9076545771971115532324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124972175) (lf 1080949679992627228) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292327) (lf 8855419039062914973748) (lf 12819292327) (lf 12819292327)) (node (lf 14967038163) (lf 8560199052099731406856) (lf 14967038163) (lf 14967038163)) (lf 13946306041455445885018)) (node (node (lf 1286173) (lf 981897974504865827) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 8855419056655101018196) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 90169483231246) (lf 16980353229) (lf 16980353229)) (lf 3211535)) (node (node (lf 126456052433063) (lf 7379508360984463310872) (lf 126456052433063) (lf 126456052433063)) (node (lf 15436792014) (lf 1044923633766301710) (lf 15436792014) (lf 15436792014)) (node (lf 1621361844068098120) (lf 1044950569250865172) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686313) (lf 8855419032465845207080) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 1157540566511796298) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 8560235097389424853030) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82209907429036952849055752) (lf 927833887450095656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 9372080996614564446262) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 1107962482066096140) (lf 5973286937) (lf 5973286937)) (lf 14020102025498824769596)) (node (node (lf 10551960982613844549654) (lf 1135026961187029027) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 466993) (lf 9372081016405773746266) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 7453232281387094294542) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 128104447402121) (lf 8043537106642709839900) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 141304022384660) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 8560199059796312801302) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342667))) (node (node (node (lf 5033287691) (lf 918813493921603600) (lf 5033287691) (lf 5033287691)) (node (lf 102266796671122) (lf 9298276000423524368428) (lf 102266796671122) (lf 102266796671122)) (node (lf 1089988771796639890) (lf 630578715964833800) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805995245751) (lf 9224471026222716846154) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 963865983540813870) (lf 1237015) (lf 1237015)) (node (lf 1414197357364871227) (lf 9372062984415078187066) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626206978131) (lf 6125057699778824273932) (lf 67626206978131) (lf 67626206978131)) (lf 1056889)) (node (node (lf 1319057) (lf 8043537100045640073232) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 882794046778015752) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 9224317870850037137422) (lf 1777825) (lf 1777825)) (lf 3227943)) (node (node (lf 12483674284) (lf 9298275991627431346204) (lf 12483674284) (lf 12483674284)) (node (lf 14631420107) (lf 13556596769) (lf 14631420107) (lf 14631420107)) (node (lf 8523751531) (lf 107763280150566) (lf 8523751531) (lf 8523751531)) (lf 3424599))) (node (node (node (lf 112711552835717) (lf 927825091357073432) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220149) (lf 9371873826633658515502) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771141) (lf 107761266884616) (lf 134704738771141) (lf 134704738771141)) (lf 136905775554793)) (node (node (lf 963857191877664914) (lf 1144014369366499382) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 8043708269816829296716) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967331868874) (lf 9076707888363561631756) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326211)) (node (node (lf 1026919682631073957) (lf 9371900831738748370960) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747289221) (lf 1157552656979132428) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876165) (lf 16778215444) (lf 1876165) (lf 1876165)) (lf 3391797)) (node (node (lf 12684992653) (lf 9297933724652820332584) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 747687706754334756) (lf 14027432077) (lf 14027432077)) (node (lf 13577380161131920359472) (lf 135253487173706) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3260771)))) (node (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 3288719377) (lf 9297996775047603634216) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1157560355305472038) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 7748542328248197529636) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113260302041231) (lf 783713201077731358) (lf 113260302041231) (lf 113260302041231)) (node (lf 16577388711) (lf 9372026952319524274228) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164759) (lf 9224317867551502254088) (lf 135804116164759) (lf 135804116164759)) (lf 140204713140443)) (node (node (lf 10478164998020239958036) (lf 1144027563506122819) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341855) (lf 9372026969911710318676) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 115458251046926) (lf 6376087631) (lf 6376087631)) (lf 3457297)) (node (node (lf 57727112241161) (lf 7822320290746845429784) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1157560353694859278) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 107762206408726) (lf 132506789404841) (lf 132506789404841)) (lf 3260741))) (node (node (node (lf 110512261111941) (lf 3244411) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686377) (lf 9150666016837537234984) (lf 16174686377) (lf 16174686377)) (node (lf 12470404365078758056002) (lf 1157560357721391178) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827109511255) (lf 7748542345840383574084) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850316) (lf 1116985074618228776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9298059835337991585850) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 9002686724887965515788) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345000124)) (node (node (lf 999887088878010510) (lf 1144046255204073507) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564849) (lf 9372081032898448162936) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9076545759876487626766) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490077)) (node (node (lf 128105521160357) (lf 7379517370382741323804) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 882794047717539862) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980517069) (lf 8560235088593331830806) (lf 16980517069) (lf 16980517069)) (lf 3457357))) (node (node (node (lf 42334217674763) (lf 981863889644052496) (lf 42334217674763) (lf 42334217674763)) (node (lf 133053390700690) (lf 7896026214343152943150) (lf 133053390700690) (lf 133053390700690)) (node (lf 48933972369477) (lf 7453115184498247565320) (lf 48933972369477) (lf 48933972369477)) (lf 9372063017957968363734)) (node (node (lf 47832447049751) (lf 1080959575597277230) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564859) (lf 9150539933640156676168) (lf 1564859) (lf 1564859)) (node (lf 12765570287955625001034) (lf 7748380185467472363532) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 2105593)) (node (node (lf 10773132750418941878306) (lf 7379481334988652527632) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 680003) (lf 1157552656710696968) (lf 680003) (lf 680003)) (node (lf 876611) (lf 9224470993237368012814) (lf 876611) (lf 876611)) (lf 3375401)) (node (node (lf 1417261) (lf 7600815249972386922526) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 14094180434) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523751471) (lf 134151559610406) (lf 8523751471) (lf 8523751471)) (lf 3473755))) (node (node (node (lf 918828891648401540) (lf 981868287690825752) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675520925860) (lf 8855401021365870575662) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 134149546344456) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445854497302812229816)) (node (node (lf 13745439023113) (lf 918844280247222339) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 9371900864724097204300) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 9076897039547911536652) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 1368103) (lf 5829873772398985314328) (lf 1368103) (lf 1368103)) (node (lf 954875284611965060) (lf 88520215658510) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15369543845) (lf 1098968476816801812) (lf 15369543845) (lf 15369543845)) (lf 3473719)) (node (node (lf 12684992677) (lf 8043564134837543878696) (lf 12684992677) (lf 12684992677)) (node (lf 8117504253868195217548) (lf 909817295487451172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 135254024044626) (lf 16577896691) (lf 16577896691)) (lf 3211625)))) (node (node (node (node (lf 882795696314450053) (lf 3277175) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7583703085) (lf 7896107275837910876200) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 1157540566109143108) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 9224281854147646013476) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 981871586225446942) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 9150485880549023481910) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 7748272099076415275020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578660539)) (node (node (lf 120957017759884) (lf 1117009263874179139) (lf 120957017759884) (lf 120957017759884)) (node (lf 17114325179) (lf 9150666042126304673878) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 137448483930126) (lf 14967070935) (lf 14967070935)) (lf 3277077)) (node (node (lf 89464347790445215167578120) (lf 9150566928849641881624) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 14027399365) (lf 90170758299668) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 134150485868566) (lf 136905372803241) (lf 136905372803241)) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 16308953269) (lf 9372062974519473537064) (lf 16308953269) (lf 16308953269)) (node (lf 120410953392339) (lf 1157560358258262098) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923154006) (lf 9224281871739832057924) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14161207443) (lf 954857684640038947) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 9150539925943575281722) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 91268860657676) (lf 16711885013) (lf 16711885013)) (lf 1153061709118619870)) (node (node (lf 1318945) (lf 5756068777307456864272) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 88519813005320) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9076680867865308987406) (lf 2105567) (lf 2105567)) (lf 3178789)) (node (node (lf 6789194545579406164104) (lf 8043708243428550230044) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 58829979607051) (lf 11006148641) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980418733) (lf 91270471270436) (lf 16980418733) (lf 16980418733)) (lf 3162451))) (node (node (node (lf 42334217805837) (lf 1134986279256612880) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299813) (lf 8855337970971087274030) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995510293) (lf 6051171642093026263048) (lf 51132995510293) (lf 51132995510293)) (lf 2039929)) (node (node (lf 100615582834835) (lf 1144009971319988270) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548349) (lf 9150566955237920948296) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 7453367388276404027404) (lf 122610245066955) (lf 122610245066955)) (lf 3195139)) (node (node (lf 99517413531813) (lf 7527172381168909221904) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299714) (lf 1157507577001721868) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1990885) (lf 11006148628) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 1351112876781576204) (lf 9371702681051725103134) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912724082829) (lf 16375881844) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523472943) (lf 115461874925636) (lf 8523472943) (lf 8523472943)) (lf 3440993))) (node (node (node (lf 1171471) (lf 1134990677303123992) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 9371927869829187059758) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 7453223270889304653832) (lf 1761367) (lf 1761367)) (lf 69827377979499)) (node (node (lf 84628054252200188107194376) (lf 1117002666804314179) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 8855401038958056620110) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 747675606019375118) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 1324087980348203042) (lf 8043492068447412797464) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14430101705) (lf 10805690382) (lf 14430101705) (lf 14430101705)) (node (lf 2023655) (lf 1107976775717404692) (lf 2023655) (lf 2023655)) (lf 3506491)) (node (node (lf 4228243495) (lf 9371729708147047514152) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1044925284308811812) (lf 14027448523) (lf 14027448523)) (node (lf 16846348531) (lf 137454523727976) (lf 16846348531) (lf 16846348531)) (lf 3211631)))) (node (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 9371873823335123632168) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1157562556342026308) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 9076680881059448520742) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 1144001175226966046) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 9371909859828724056118) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 882782497342128140) (lf 5973385289) (lf 5973385289)) (lf 1135045111048782010)) (node (node (lf 34636696838159) (lf 981902372551442467) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 9298239996915272777818) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 8560027918612425900046) (lf 14967038159) (lf 14967038159)) (lf 3277079)) (node (node (lf 128104447402149) (lf 9372080980121890029592) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399305) (lf 141302814277652) (lf 14027399305) (lf 14027399305)) (node (lf 9150666052579048063144) (lf 7453223278585886048278) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195211))) (node (node (node (lf 900812294652502148) (lf 684626312694005776) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12550856851) (lf 8855419034664868462636) (lf 12550856851) (lf 12550856851)) (node (lf 133605361377491) (lf 1157562558757945448) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775538391) (lf 9076743951245441122378) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 46732801155093) (lf 900815587818102830) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 9150666026733141884986) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 127552744914956) (lf 16711884953) (lf 16711884953)) (lf 1153061708849987774)) (node (node (lf 270353) (lf 7379400270195359711248) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 738678858701897736) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 9002920913168100835342) (lf 2105565) (lf 2105565)) (lf 3309861)) (node (node (lf 8560118009301034123400) (lf 8855419025868775440412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410416455883) (lf 11141390374) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573095084) (lf 127554355527716) (lf 138554573095084) (lf 138554573095084)) (lf 3293523))) (node (node (node (lf 112709673787525) (lf 783709902542848024) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363716799950966136852) (lf 8043708253324154880046) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311307530437) (lf 747672307484491784) (lf 119311307530437) (lf 119311307530437)) (lf 66528306077753)) (node (node (lf 118209782161559) (lf 1135006070465789987) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107771) (lf 9372026963314640552008) (lf 8389107771) (lf 8389107771)) (node (lf 999920078253867210) (lf 9224254819355742208012) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260675)) (node (node (lf 125906229469349) (lf 7822338300747308433424) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 1157515273583230988) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 14093533204) (lf 16443580645) (lf 16443580645)) (lf 3408175)) (node (node (lf 1450157) (lf 9372026940224896368670) (lf 1450157) (lf 1450157)) (node (lf 14832738507) (lf 16778535034) (lf 14832738507) (lf 14832738507)) (node (lf 1648386739964330030) (lf 137452107808836) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3539297))) (node (node (node (lf 43433863553039) (lf 783712101566103580) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 9371765743541136310324) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151126) (lf 9002758780282980319240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732002875)) (node (node (lf 972865490711134344) (lf 1144026463994478627) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341815) (lf 9150666037728258162766) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 82472901722126) (lf 14832853149) (lf 14832853149)) (lf 3293449)) (node (node (lf 100067236446375) (lf 8043537104443686584344) (lf 100067236446375) (lf 100067236446375)) (node (lf 126458200178888) (lf 1157516373229092878) (lf 126458200178888) (lf 126458200178888)) (node (lf 66528037642313) (lf 1044946171204288532) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 11879702671) (lf 7896026211044618059816) (lf 11879702671) (lf 11879702671)) (node (lf 13893197967) (lf 1125990077601628196) (lf 13893197967) (lf 13893197967)) (node (lf 2056435) (lf 7231871364596804927524) (lf 2056435) (lf 2056435)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p29399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f42df86cb0a7e0d1c19d86d5064e01a44d843279e3a1b2c3678aa50da22a8c3668aa70d8215141a3834109ee0bac353852d10660c9c15482ab0dd628144c58801020a179c01b841115311b5636586cf154a1b3455385450a7e180c3028eae8a5b0bac27b86650d4e10ee40f88351065018e36886cd0b7a16fc78e86cb0d9e2a945518aa70d8214fc1a3833b0daa2814154821b0dca10ec332881f10421bac37688331006179c29684150d4e255417580631e1d10ee36586cf154a15141a38341093a128425284a9153e2a6c54c898b0876041401680088dcb1b3436586cf154a2a9c1a0833b0c06181c53f8e9104dd1b862a48347068a018c05946d98db20d6a1a9c3530db31e4c3f381548dab1b4436685bd079216fc0e78f1d0d96239447386cf03121ba42f986210c46156c226846504a2055c05c824f05821b842ba85710daa0d141a0833b06662fa45fe8e870db22ffa36ac14f0e6e1cfc36a86e50e861e441ad817518051b865fc8c190dc2053a3a2c73f0e831f4c3c846e98d961b4436685bf06820cec7938f2b14fd1b863a086e906b51b660ba85a90e8a1d2436c86e11056205c345863d098611dc2254f278d961b3c55286cd154e181c5ec4f238c02156a78ec6cb0d9e2a943688aa30d9a15f42c08a051e463c742b285f31e4216fa78ecf230d961b4455186cf154a15fc54c8581140a15f41a0833b0c0202e41258f1d0ad209ba78ec6d10d9a0d141a085bf02ae3c740e04f238d961b4455186cf154a15fc54c86cd1e463ca42df85bd1e4e0d7436686cb154e1b3c5528a9b0c0a2f62793c6cb0da22a8c3678aa50b0228141a0833b1e4e3cae0ab826e9e533c8c36586cf154a1b3455385450a7e159c2358a9b0c0a30d47928c1a9e4f1b2c3678aa50d9a2a9c53f8607186a151429f846b18362a6c792c45317453c8e36586d115461b3c5528581140a15f436685650b7e17d4790c6cf0d9a0d141a0855b0c4615ec0ab81b89e3f17d43104f1d805e002278dcc3f1856132c6194f19974a19645cf4f1786ae1e262a987891e2b20a43f04f138ad216fa788c53f068e0cec08e4f0f823a26c2738c34d008e0ee23dec56d0bea39c236fc0050f7a1ff436f4f0d8a921514009800b07551bde3a188290ded3c2e24683869e1309640aa4f078da21b342de4f058d9614942a64f03866614dc09947c38f8614ba780c14302313bfe28c8ef91de53bf625a83749df70d7428083ee9df313e427d83749def1df41944ef5849a18042fa846e9de710641cc854c9de306dc0e08575030d3bbe0ab81c08fb717ec12646f38de61f7a397c6ed10410436397810c8eaf0ca40e9877d106a1d5a08dc1430a1201a6034811a8f871f5441a87c28de31bc43ed852e83b313cc0ec83d10eb61ec63ee87b0907320ec41c4eed906a1d9a775c4bb0ce12fae5f68beb06913ba62b083728b37166c3394ee7844e0bd40ab8b5f96be2d741a44bff97fe30041a44ee58bee156a771c5750ab53b862ae855a9dbf0bd4113834881fb051407e412d828204b275ac4b5083e0d741d5472f8e5e0ca4378878292e705040a289728e3b3ad438e4edd86be156a76dc145097a040a76cc14502053b5e0a0831502593b563d087ba9da71d1c384c8150e111dc641d8770879f0b540e643af875e0f3a768c6c509ee0ca4089877d106a1caa767c7bb1d9b20544174ecb83c601aa764c5fb0ab53b1e2fd86528f6720ec3d94ec59d1605ca3f1c7e30aa52c163a4871f8ffa1c7a580c6d10d9a1b2c58285cf16013b0e29f8537068e0ccc27080b70261283629f853701721382505c549068e0d1403180ae940f1b443678a0d140e15fc5054ec19cee1d0a58bc6d10d9e2c5a374c6e90f253afe374874c8e0f20b43834ebd891a03aa75dc6df00093ae6007800895431b4436785830b0a2a8258bc5830b0a2c5a75bc0b700113ad641687b88f4320543d04eb386b63ac63c486d50da71b4c0024eaf88de2a6a756c6cd0d963ab42ab8e848fcf1ba43a04433831a0d3c36786cd0aa61f843f386d50dc21cdc3de81530866094422686249d5b3a9c755c5ff0ab53aa62b38ea49d4f1b3436585591d093a9636886cd15713a8e00983dd06e93a861a784329d3f399c3db4e918da21b347484e5b800a396c0aa471590521c5274ec1e502d13a260a58e888f7f1f4c3df4e979d2e154a74dc34f0c163a662a984331d2f1f9c74ac7fd0f793a4e0e185be9d2307942df4e8f840e0732746c39b0b393a2e2a98745105a1f8a55cc3db0b792ade36786cd156e181c55c4e8983f205da743c6cd0d9617f4742c2d50d353a0e0c681749d03004c0044e7f817e2e8a73ec5450a7e005423a4e7b88ca188273cc7e70aa539de41487369ceb07ac2df4e739ca61e8231ac63514f939c636786cd04d2188a734ce6907791e963e987a49cdf2fc40c68c2a9cdb2fb40c68c189cd72fec0c68c3a945f1b4436786cb146e28bc2e789f28dbb0eec3d086dd0db71b6c0024e699cae1e823cec79d1ccf20a43c44e658d9e1b2c245864e9cc702e41274e61869a154a72cce590e89397e2a987e90dc71b94371800494eb0d3436886cb14ea29dc2e683bc9cbb02d40044e5b8e6e20a43694e598db21b5e36b80049caf1b7472ac7e50aa5394e40a87e49ca320b43a24e4f829605da726c5790ca110be1a7842e9c970d141a081790371) (ReplayFast.packedGroup 6 0x15241a38345054a044c4cd80d70a5612742528b1915be3ce406e80df13be018c1838329025601dc0578969013a1b44365854506820c9410c8099146604ac01b89df01ba3b6204ec6cb0da21b3c59580d7094a2b7c24e8b190a561c8c089899b054a1df439986cd165a0bac09d805d0d822d5c06e80df13be018c18383290256086404e8a33006e2cca092c0310066286206dc7d50e661b3436586d1165a13dc09d805d0d9e2cac3608549068e0d14319806301b6277c289852f024a01dc04d80af12d1035e36586cf0da22cac15286cd165a181c360881f0cc219943918113133615141a38341020a040411a800901b2035c58c863300c508d6016802b1431044e152813b095202ec079405d8d9a1b2c3688b2d0d9e2cac0248f3b133604f425482ab046a2a3c02e8113060314fc1a3833b023102862b5862280bb1b443658f3b13360c044ef80cb1632031c02e80a10a8a14dc3ab8af1092d08d636586d100ba3cec4cd80a10eae002405a80b9046a2cec3768062903b2bc4237480597aa19645ee47699e322e8a3abc6cf0d9615e414785fb0ca11d4e40387528deb04f479b46ed8d961b3c3688b2b0a8a14dc5d984971e5107d636786cd08ca17cc310405d8d961b3c3688b2b1e76266c008801303ea180c15584a90d820d140058341100a07042be866510421bb43bf881d0dea1da42af8aa30602277c050816f00ba018c064830704f107d636686cb0da22cb43678b2b0a8a14fc1a0833b03e90c0636586d10dca002400980111e76266c3668b2d0d9e2cac2a2853f06820cec18081f48dcb14dc1a38333016a04c2180c7570bea1ef430186cb0d9e1b445958f3b13360aac25486cd0d82151429f8537068e0d141a08333000e002c0098805038215f42af86650c42208423686ed0efe0174372813080bb028436586cf0da22cac79d899b055604f43668b2d0d8208cc0bc8ac314f60b7c1808329041e082c4b4805d148920160058f3b0da21b3c78e8f0d0ae6157c2cf47578bea1ef479d86cf0d9a151429f834506821894311855f0ad611b405c800900163c340e08f1c8227271427b80bb0226201407940a18eae397436586d11e76266c050875700121b3459686cf165614fc1a3833b16762a3c3038b75174602ec08c89c496eb3cec05086cb0da2266c3ab800916761b3c36685450a7e18945ba86230ad602e42364b758da21b2c2a2853706820ccc2f785f3052a125c7a04b3b8da21b2c29b8347066608d403181310192277a3abc6cb0da23cec4cd86cd165a1b3c59585450a7e0d141a0833b0022002c00981b71e3a3c342b9859f0abe07d623a826f161e39fc54740a1868a0ccc0fa80a1040d07de2b0859c81431b2c36786d116563cec4cd82ab095204f40248345068201dc0fb8019001602a407a8969007200ec39283a50dda06e438681e30142085452241f797563d2459d8bad0da21b2c1a28341176206fc7a541f5975a1b2c36786d116563cec4cd82ab027a01243668b2d0d8229ec0fc81f703ea2dd47a38bab029a078c52282e90ead3d2e0c78a329e93158c7484f4780ee1b2c36786d116563cec4cd82ab095204f40248019015203d44b48725041e1bb438680a097572cec5d686d10d960d141a081b71756062c5194f4584662a3a7a1c13d01ee029c39288230e193d0658c80cd00c53cfe2b1859c9e773ce405a8f3b00113cf641d87689e7715141a383410016041279cc347068215140804f2d8b063cb2089c2eb02250c9e30383269e630a943324a198da21b2c50c857f1e61286636886cb14322b7a777c34506823bba552c58115491cc641d87309e6f03dc4028112902720b44094f358ada188a0a7c34b029e1d141ac4f33816625a2798c58514653cbe2b6816a9433160450c4f2d803e2d3a795c6cd0d961b3c59786d1165a15242a283ab15ca15fc00e8b4e9e5318cc58c4f27852a092a78ec6d10d9e16943658b2b133628cc56f858500422d3a73fc6071cfd1d9e3b38835103d3c3e61684cb18853abe1d483709ce70d6c3a2815295e711b4578c0b900112a9e2fa855a954b006c5a74aa38d9e1b342a2853f0c4618942f9846c953f1f842a94a81893a199247fc0450db3154c73983b882c72a6c54082510d9a1b442e181cf0d9623fc48086cf15e62bd457885450a7e058c3028aef153e3c1c2aa85570aba159c23586d90cb215fc7328c1d06a62ff236ccbf90db2306254fc6cd0da207942e1416395021b3436885c30d9623fc48086cf15e62bc454f81630b792a0636686d10b861b2c47f89010d9e2bcc57a8af115022a6c30381e5153f1b3436885c3039e2fec783855d0ace30ec60d857f0b020d5c3a2815095371b4436685650b79201639588350e451bbe37788049533180c137479786820cec13745a78da21b3c61d8bfb036216962d385550b4918ae3328395104a201c3cb46258c56155c3124a7f8ab2092a4d8c0110011262e00580088f2b1e54411880292ab003c0e048e5868a0d04415c1b9037e200600680088f2306c40b446e98a8a0d1c1a08e5d02011b9624680e88dab0d7423a40698a8a0d1c1a0810480c71b2c3678aa50d9a2a9c2a2853f1e3a018c2b3855d0aca30ec30284751535018e36586cf154a1b4436685450a7e16f403180690942129454d8a9906ba11b2296c21d082a179a193c2e50d4d01a603186d10d9a)) (q (ReplayFast.packedGroup 6 0x12a4419857f0b022b9451c802f006a10ec4b68049043a10547a180bd15e62c52419c3d10f7a02e44c5843a81af00641e886cd0d96272409d86030d9e2cbc02e86c1068e15141a0899f0202035c0198037087625b451c8049043a10542c082a9014e1ef4388848d0fba2c6c4138a8081af0d1c1a085450d961b344cf810107a2180c3678b2f00ba1b0457284110afe12943de80b701ae28e410d82a90cca208441188030bcd035e36586cd01ae267a3dec6cd0d96151429f846d0f7a2c521e8c6cb0d9a0f44572805d0d9a1b2c3678b2f0afe2f521e8c6cb0d9a18ac54989c90d9e2cbc02e83470a8a0d041ce8105133e10ec009883300e63bbc1e88a38906707d42b286cf0d9a1b2c29f853706ba0f7458a8621017a17c45ce8ba7173613742658b268c571b3436589c90aca180c3678b2f00ba1b041a38545068209441528aa30c4a0d444b4899f020a006441984110afe129431549698aca1b3c3668251154618943658b2f00ba02ec5cf857f10672b941ae8a9a903f073c03947bd973e30642298c328efb17bc2af85710ab51cce7968ae48e5712340734723801e0e741b841f58ad607d2376c5490a8a1bae1c383810ae60eaa36ac6d10d9e15cc2cf46a5873a00fa331c5ef0ab5191e2bd8aa68a571b4436685550b7d127636886cd0b8510ee54d809d0f7a2ef40a485f50d9e1b34365834506820f241a985550af615cc3118621178206e45ea8251047211340c6800911660d9c7398bc4881f15ac2ad43538aca156a04ec5f5081e0d4c36786cd068a0ccc0e581cd0aca18842ad857b0ae6081c79081d90a7e0d1c2a4834515360fbc77d83670dd200fc059809d14322f52207c6cd0d9617c434d43538aca14fc29b84e309c217cc0e58a9b077e073c36786cd0c4618840fa855b04a2113421b857b0ae60e040f2838906a50f462c08bd486a72f545de8bc1178a05240c6814e864f05241a943258af6081a11ac029016507661ff83c682c71b34365869c824b1b4436685650b7d048e1ce803c8227017436786cb158e1604508409d80ba1b3c3658ae312d63cb451b405d8da21b2c29f83470676017404e811d1389043e0078af0813b0274063805d0da21b343658537068e0ccc09889df02262c842888b5b024a266c0648063021e02ec547812317c208cc34e41238d9a1b2c3688b2d0d0208cc561410f8d961b3c3688b2b055612a43668b2d05d613dc09d805d0d8215241a38345021e1cac37587230faa03dc2978019013e3cca089c09d018e1b2c3688545068e0d0409186cb0da20ccc29b809d018e0d1c09889df0d9a151429f80cb01922c64031811302c62c3c21b84e1092e191c34d41138d961b440898b0f02c702f45ca4125813a031c79c41238202266a089c6cb0da20ccc29b809d018e0d1c09889df0d9a2cb43678b2b0d82151429f84a90556032c0648b1900c610dc24b84e10c5a19d408986071e89044e17584f70d4a10ec33040d585aa138204ec6cd0d961b4459682eb09ee1b3c59586c106820cec04e86eb1066035419386a715322a3a06ac6cd0da215a42de86d10d961b3459686cf16560bac04e86eb106613dc36086a70c0a2c3c30180d50a8a14fc36a40dd9d6e11b206ac09d0dd620cc36686cb0da22cb417584f70d9e2cac36080d501ba2c3a06dc56f06e5035606a86d10d961b3c5958a190b4a2f5206ac0d5013a1bac41986cd0d961b4459682eb09ee1b040ce81b101b6180c35340db8a8a14fc23780b911c9035604e86eb0d961b44092860301b6048c36586d1013a1bac08980d5161d036e36886cb02262c3c2a48345068e017405989690f561b3459684f70a8a14fc06d847506a20d740b18053081e0f42092c6d10d96027437588330d9a2cb417584f70d821a9a06dc6cb0da20d1c1a08545020a266c05d8a8f0a920d1402e80b312d22b7c78e80db02ae0144522412395be1b2c3688549068a0d1c02e80b312d215141a08105167200744cd41138d961b4441986cd165a0bac27b86cf16561b0406ec6050d4d036e36586d10a920d141a3805d016625a42a2834116660074082899a81ab1b2c3688549068a0d1c02e80b312d20274375872b0d9a2cb417584f7027603541ae816300a6044206ac5450a7e1ef423a409d8d9a1b2c3688b2d05d604ec02e86cf16561b042a485450a7e0d1c1a28723103e027454780d5133612a415580f501e6006405e80b3161e25a400d801d14662b7c06e814d02ae291402881130756036c23a4113842a0d441ae8163081e076206ec6c1068a0d0419d826f0382036e301857d0cc903562a283470682040440f805d0d961b3c3688b2b0d8215241a3834501ba2c6424e80d512d202cc0928031006628cc2d282a916ce036c33140d58d961b3c3688b2b01ba2c6408982a901aa28ca089c6cb0da2027454780dd16321b2c36886c1103e1b3c595849d0a8a0d1c1a0833b020a1ba4006823504de180c33240d5868e0d042a281050d961b3c3688b2b093a1f543668b2d09ee04ec360803700562b7c209852f0a26277c06a800881bb1b2c368877d0d9a2cb4175813b0d9e2cac36080dd01b2037c4ef8063053e0c1c19486cb0da21ccc09d805d0a9215141a38345068204140898969015e01dc09141138da21b2c10c8a3301af00ac004409d8efa1ccc39186cd0d961b4459682eb027601743678b2b0d82) (ReplayFast.packedGroup 6 0x187c28186ae823b050c08e45958bf60e5605c844a843b003c2b08eae8207037c158807481ef159c1b840f58ace0dd2079c4af0a3e10642a640d7867a0cb4192407589660402034c33b068214fc2a283470d961b3406b80f500d201d44cf8475043a03cc58a811d13920304549826f001a1ba203ac07501e701a407a80d7072a2e8c004800d13bd01d607a80d70d9a1b2c1a385450a7e0cec23a821d01ed01a607a80d70d9a1b2c3678b2f068e15242a2853f068a0cec10e80b312da04fc03a80c700d2267c15584a90b4e208c39280f308ea03de08e870e80eb1b2c3668549068a0d1c10e80b312da04fc07a86cf165e1b042a283410206267c15584a91e5615f42d3882310421c94332807515ca00745a4899b01ed01d636586cd068e0d042a28103133e169c41187250a920d1410e80b312da03d479586cf165e12a4155813f0da215cc03a8a390b3e006c2b18a4501ed01d636586cd0a920d141a3821d016625b407a83410a8a040c4cf8f2b00ea1b3c59786c109520aac2be85a71046208433285950e661c9c38947338a920d141a380b30a7e0d040db820301220ffc1f78f068e4f035c36686cb0d9e2cbc0ae8e7d1389169e36586cd0a920d141a3821d016625b407a8f2b0afa01743608802843b1b34365821d060227242d38008843b03d4005801104391c4e0048f111392169e07a80d70d9a1b2c2a2853f08ea2c541ca80bd12d10e5636686cb01ae151407a853f08ea2c545d18b9908a202e45ce40f583ee03d208cc56706e503d607a800901ea017436686cb0d9e2cbc08c8ae50afe035c2a2853f01720e5423780da81eb003c00a80f487a3080c0e641198d961b343678b2f00ba0f442c08a39073a03d400a80d7068e151429f833b0b4e02e4374846f0e6604644cf870f962a02f44e445a7873a03d400a800887a30e7407a8015169e1b3436583470a8a0d045cf8105133e03bc72e8bb081eb1b3436586cf165e01741a28341038228e42c0839480eb1b3436586cf165e01741a2834100ea03d41e881f7171215fc2c08ae5147212861ce81c083ef1b443678573073607da1e8c0d701ea2e3403a89de81eb01d407a83d1074a0e6c10ec0d70d9a1b2c1a385450a7e0d0419d826f020a277c23a8a93133e08745d143d181ea01d406b86cd0d961b3c597805d0a8a14fc1a28341067609bc1ca8a930b0228e40e081b9073a00dc53d8475133e087605f8b1481eb01d436686cb0d9e2cbc02e8ae50afe03d410e839581ae30ec5fc86cd0d960d0419d89e2843b017436686cb15ca10443678b2f094a15fc1c987990fba209c03a80d70da21b041a0833b0ae616742b0826f13be3cc454940f58d9a1b2c57283470a920d1400c80b112da025c1ca40dd8ad23a4203ac14d01ae1b3436586cf165e017436883470a92151429f834500ea25b4058800d01ba2b942bf85a701ea1da42b98f3e81eb207406d40dd81ae1b3436586cf165e01741ce83a5006a1da451c8581187501d606b86cd0d961b3c597805d068e151429f833b00ea003406e811d139203d41ce83a508ea1da458a8c3b17462da4060858100a22a4c51c8157149103d636686cb00ea003402e80950d9e2cbc572803d0afe06c45ea40dd8032017420a821d027e1b3436586cf165e012405387130e1e1e1c40387df0f361c9c06e8ae50afe12941c940dd8032035c36686cb0d9e2cbc02e86c1068e151429f853706660e741d28475162a12841e88769171a30ec60d858108ae28e42978037133e0374155896b01e91da636686cb0d9e2cbc06b85450a7e11d458a83d108aa266c60b8c190cb2307424ec6010aee39921e8cba317321da4228857707a22e7203ac0d70d9a1b2c1a385450a7e0d04082899f093a0124008839515ca01d459c8ba3003628e4399839b08ea2e6458a845115e22e72399c0d70d9a1b2c3678b2f068a0d043b48757037d0f462fc8e6480eb1b343658049072a2b941a383410a8a04144cf809501ae1b3c597805d0a7e0c044e480bd162a11d41cd807507a10e5636586cd068e0d042a28105133e035c3678b2f00ba00741ca8b5113362ce224ec6cb0d9a0d1c1a08545020a267c0a680d700ba14fc19d811d151e272405e80bb162a2a4c23a856f093a01440298a4915ea055c1ae8a390daa1cca24ec3510d9a1b2c3678b2f00ba0d041998b33072a006c5728a3906ba3b9c24e4a8f96aa2ce404b8b70872b12a420a821d027e15fc00e80a7072a2a0638987870f3501d606b86cd0d960d0419d89c9017a02ec58a8a9306ba09bc0ab807494f7035c36686cb0d9e2cbc3ab8768948b035c36686cb068e14fc1a0833b023a09bc4e480bb152528460e785c293c72e7c13782591525266e06b86cd0d96151429f835108b2266a4efc0d70d9a1b2c3678b2f0a8a14fc1a0833b04de11d44e2ca930c122c524cdc47516291c463ee87108147087420a80a292d704d409089e292d31ba44cf4803900614b2419c48d08d9037636586cd133e0d1c2a2853f067604644e480bd01ba2c5206bc0d70f7b15cc315c565154d035e1a3853f0676046406b43af89da0eba1e8caa51471035e36586cd0c562a4c3678b2f00ba0d1c2a48545068a0d041e880d7020a0eac4cf8ae50afe2e7c3de8b4f004203bc51c8bb1038202dc0ae800881af0f4436586cd13921b3c597805d0a8a14fc00c80d70556))) (q (q (ReplayFast.packedGroup 6 0x20bc1f98c2b186230bc3598a530dc103666058c0f180e301460884cb0d661b82040c05f00ee15ec1998345040e07242b983470a920d041bc8081037206fc0f18159015e1ba401d408180be01dc2bd8333068a081c04084770aee15cc06c814b03f208d461e863504e205dc753874d187e1de42d486b30fd6200a06ccc0b181e271435983cf1821020602f80770af60ccc1a282070aee15cc1a385490a8a14dc1a081c90e6e10cc0dc81bf03c6056405780090ed203641f880808ed30d1c78144338e6e0fc402f80770af60ccc1a282070ae61da41bd87df07e608d461583c71d4e10ca3b4c73700be01dc2bd8333068a081c36886cb0fbe239239bc7690e6d03661bd849701b200ea3b4c3450af615cc513473780be01dc2bd8333068a081c2bb85730d961cdc4b6837b0ed2302c61e81f914ce1acc7568c3e8ed31da436886cf12d6271239bc05f00ee15ec1998345040e15dc2b986cb06f20df439b8c0b187a07e453986b31d4e30fa4b5c9c913be266a4a0c02b038102064b5807f0102250211ac6cf0469277e2e78a4493931b4436789c892d71b443658a5d11cb29bc2e68a72905f14dc29f84e10da21b3c5308a6314be27ac5298581187d08d611a89ef13e615fc4f447378d9e1cdc3678a13162e25aa39dc5551d49017e2bd805e8e6f284c5698581142d05760aa814f8aa63c5439b409d829239ca02fc5590d9a1b2c742809d0aee15cc2ac85550da21b3c36685490a8a14fc29b834506820cec199815d0866138c417873b1722304461f83ff00be052c00483c311ca0a542468447070211341b383890756307c00685bf029e2ffa417c15d0a7e14dc04e84e3086615dc2b985590aaa1b4436786cd0a9215141a08333171e30f460783ff00be052c00483c311ca0a542468447070211341b383890756307400c85bf13c6053e23a81cf031a053c12886228e7716a40ae853f0a6e02742718433098615cc1a283330d66277c5bf82071712052c0e481cd039e0b0434580dd105e2dec40a818d0e7605424efc5770ae615642a2853f06820ccc1ff805f00120f0c4728295091a111c1c083671e1a10ec23a48e58ab2155436886cd1d26093a219c53f0a6e13820aec09d0aee15cc2ac8341066610cc225837b091a002414a824f049605744ef8c11187e31144728bb493bf1564225837b091a15dc1a08333052a0df42b9855500c62e3c52b8a1a80c71acc03189c5181609dc5d8415d868a0d040ae81b891cb09dc4ef443388660f1c1ff8b7888672f842bb8bdd0d6602742b98a5311ca10cc3708c3288671acc2d485730d96152429f83410676239400486e1145a302c2198a710466072c0b08bf903162d3c005800f04de0fbc54d4a718d9624a403485590aaa1b3c366862315163a6c61d44338d961acc49585a90ab2093c03182c10866280a529cbd109962f32370c6cf0d9601745928581145914ae29f853709c510ce36786cb0d6618cc592409d96f228345e081d90ae614ac5ea8577141a02d405c855906820ccc14a82490a6e151424b86e1013a31145da8a53187102762ac857706820ccc05a8295049203743cb80b90ab216a40e5814b0aee07ac04e86b3186e10cc5fe47278da21b3402e8b1f0cf62aea370c577039615cc2ac85550dc23c845f0868102261b963598bdc8dc303743cb452b8172156436685550d9e08e431185450a7e11bc372852b0386024c04683790aaa1b4436685490a7e16f40f587270dc1296600a816894af1b443668e92944b27142e78a57144905c64e289df02e22f0252bc5cf0cf225445ea47698da21b2c3b44a55902a1fe2529c27708fa2a72528c8290e6e0542527ce510f152926359868a948b161457f4a398d16395c4174a378fd616a42a94a318fee1ee2513c3411445289636886cf15aa2c742c28a26846b1b443678234944703740dc4a1d9606298c2e78afe92db1b44365896d14b9284e3688a12943700242b98559068e15242a285370666024c0488131091a111c1c0802906c60eaa50cc9c50da21b3c4a8867b140e2afc2c28aaa92a31b4436786cd12a105c636886cd02e2173c5188679144d284e5118b1715a1271636786cb00ba28644e2858315c5280e3458ecf086927d62bf8a5a93df16042c18a588d071b3436589f713ea19e44f7423594f227c42c28a5680bf0d1c2a4853f0a6e0d1419983ff078e0f0c048809309c204c4761848d00120e0402f82348cff19fc341806893fb3a5c21a49df8da21b3c4ef8aa1152a160454b49e397fa00345a949df8da21b3c5008a030afe27f24ecce8b02e9272650d8a1d0afe284a4e2c6cf0d96286451b499f8d66177a31ac6cf0d9618d24cdc6d10d9e298c530857f14a925b657c85cf15ed18d631a896d0c6218bc527496d8d961b3c31a80630c6629ca3fbc82d0fed25ae2bf8a2492d31fac2a94951965228c42c28adc8d031a143408068904f1554410c01306e12076365806914ee1a0452948038d96235c2a947e58b9a254403e89d88fbf175c2e8805c8f371f94730479982963b123b4ca551596173c564461d8a7e151423a8341067609bc3678b9b185630bc6098bf1185a096422c86591509185630a861d0ab51cce17c811c8bcf1b2410d85830bcd1c9e1f7800f02311c9628d86be8c6b294431a8a708e27176c2c086388e1f10a411880b08b4f107c27d854c8b3f) (ReplayFast.packedGroup 6 0x4ca01bc037057604125c1c4b5095a0dfa5c0cb81170615322c4c6590b112ec6049808f175b088c0594bab816a09325d1c74b02e52e6e23e8430971f1134261844896eb09dc0ba4b578262024a5aac2f5043e0d22307c6a30c1d2d4e5e88bcf06912d4622886128c1f19643074b49873a06fa59dc4511ae92ce625c810096671fac3a44b2b8aea2caa069c47d01a52cb620d83829657067c0c14b27856a06fa58dc26904952c661358f2e962f130c7504b1588ee10c2587c43116070e2423b8384960315541c14aff8ae60e0a57cc25919392a3e1d48a8e95ef1234785838508320e143dd83a109b12bd634f869b063a1c92579c00b007d2b96159866e95bf02e41264add83e6393a56bc4c3089211341ad4ad5831e05d2569c56107360dc2568c56b08ca0dd2565ca1b0891136626984d90a992b2613b89de958739dc5494abf88ca111c50dc00706e91eee2fe844a86ab10c43dd87b70f42399c1dc8a1b06a92aae2ba8aaa95773ac41ab4aab834a0a140c2479b87721e843cd4aa5877a3b547504aa38a86125a550c4550861034e13b80d2953b113454cc00f073a0dca54bc39707052a562b9839b07052a4e0c58150951f003c7744a8b882e0dc253ac57314e92a1613b8e4e86531cd419447e98fd61fa253dc823103109d62ff8a6e84e709d413986f294eb0e6c1c24a73896219ba538c4c3086929be2b0855a8f3b1e741dc4a6384e206240c24a5f8cb2184252ec8230aa51c7e07780d10e3e3aea40ac56f10291a36346855a94af142c17e811c87d70fac1ba4a5188a211546b54a459c1a114c6b74a3983220542513c18902a1288e23b83f1070d287e3df873e94370e241f88382942f114c405440f8be2103a509c8130c75280e2288430907715bc1ba483584e218ea416c56f002a0dd2414c34f0009208e3df8430902b00540b6480b8862202674f835a900f0e7401d47fd87721e741aa47ef8bfe02d412747ed84a205523f4c63d086a1ac426186a082770d3c501410d827604323eec5ab14e91f6601683528fa704ec76846a5801e1a92091c00f02451de615a8ede8b371b3c2cd435b86960d6a332c6c70cc9044609d81108d6b1b0c35a435586960d521acc34b06b10d5e1a583568cc31b1c3304151829205420a9c14902a5029e09f80a68d4f1b1435343b9869a0ee21ddc34d07750ef61a683bc8e6b1f7439a40058ef20012390c7790e411c6e3bc871a8e031de438044ab8fa612aa38cc7d30e311bfe3e986fe8f6b201c3da47af900e1eba3b1c8070ec51d6640387588f8f208c3e347c590461f123b6c8230ed91eae41a87aa8ee720d43b947cb90761f2a3ebc7fd10151c5e3fe87168e0b205438247d5905a1fba37cc82d0df11f2641488088f0720a43f645538fd2154a297c7d90a5d1e063eb852e8e671f5429744ab8f9212aa194c78306511b9e3c08328800b1b9c0024431869e10c221ac34f0869049e09c8126825304e409440a5827e02920bac14b02e905ce0a58172825704e409545e78822179a032c0650e651c9636587248b3f1b342cf4a0b8d9e3baa03ac14500e9036e00a80da814704fc051452d8d9214b2503c1491e1127ce20f8efa93df004476549e38fbe2c02059c147016502b60a380ac8157051c05540b1828e02c2057c147015d045e0a18116822b050c08a4135828204d2098c141026117b636885ec820b051408240ff828a03fa080c145020119ce36786728d7f1b2c35f46718d9e19c2337c6cf0cdd19b6367866c8cd71b3c335412f828204ba099c14102651af636586bc8d771b2c35d46b98d961ae235bc6cb0d6d1abe36686ae8e1f051c3874103828a040a08dc2f902351dfe194877f0ea3208c3a847858d461a7a379c3290a5e1bcc3c247e18aa629443f0477b8ef60ca23c3c3290f0e1e124efc14b1d051fe62a98e530ff1272605c85450a7e14dc23a84e30891267e2fe8ee0933716a44cf496d83e607324b5c6011dc11d7641d875c91cb13841e348318aba1672417c20301250d1e0f581ca804f00b41a38537068a0d04199820310560724004828d02b604c40e080270119019e03380089057080c0c347e58482061a39dc20703911c2e2d486b314711bb62c18a068c6b09c41254433805a3c8a0bbc26f049905763bc870a810305240ae402d8af6020405c802d068a0d042b9882a80bf1b3c3668ae10cf22b5a016c57b00be01dc1a28333040e00b2031c6590c7500b602f80770da21b3c3658347039200b42b98577181e30f40fc823506f21cdc1f98c2f0786282c78187e5086500b60408177005a3a1c031402d8c5a0d041998295010212340e6805f00ee15641a380b91e061bb401640638ae6020431a837b091a08d40318c3e8ddb020405c805f00ee15642aa86cf0d9a15242a2853f0a6e10141be84470c6a08cc39d86ec902f181453641778ae605da376c62308e905de316805f1d4e1bb46058c1102ee1acc1bc89c48ddb07e402f402d81ce00241c08447005a0d8c37648038d9a1b2c26d86988fd71ff440b4155829205523a6c7fd10611cde36886cf13d6298c2c08a608dd31b3c3658c0b181e3044359843380ba29f42c089f6810315ec1a285730682288c04041778d9e1b2c3ef81f91816303c60886b300ba2c0c2c08a1e8103020402f80770af60ccc1a282070aee15cc29f85371d4e13841e380d903f2)) (q (ReplayFast.packedGroup 6 0x6340c18c068fbb1efc3a0845101b21cde5818358846b1f9c0a483cf146e30e206cc451085d009e08c802d0ab603842ae80dd01b20d041a2802d030607040e6802d0306061c2ad85490a6e08d4202823f004d08d60168383005e08fc00440e183d6072206cc23501ba0464016855b0aba15942b386d10d9a152429f853707de170c0e780d9080a1f744f180e103f22de2070cc03180a2fa4606834b0b56181c04040d98fbe0384756802d0d961b3c327853f0a6e205c27183950a7e14dc27189eb02920d141a081b901b218741a68a9f17aa39dc5104683802e0022070c0e1068a0d040dc853f0a6e3ab44e484e317aa151429f84750d0628942ce8c1e81c315242a2853706660eac1bb809301c2024211ac119005a156c2b285670aba03742a48537068a0ccc46281c9039e07ac11a83f1012602441c1838701660386014800901c204c211ac345068206e411a8c2b1832302c4aa8b66846b00b436786cb046a1cdc1c483770c9e27ac4fa8c2f180a30b432c818d145d27d60a48a1d1cee27d46018a21831a054250ec5ab13ef0d3454f49f59cee399c0a88357031a0f2c5b049eb868a0d0419d833317d62fc45f48b5f12ab16ac0a5804507961e6a462c345068206e401685490a6e10141c18389118a2fc45bd8bf907e61cda462c9550fba1b4436686cb029227ac462873714ce29945308c191876171c30289f18f120d624f5c9eb031a30141f98b7e93d730ac1f98b8892ab1b4436589f713e217344f548ff8ad2156a472c00702c2093240ecb030b191f7653c86d10d9e1b2c50e423b899610d20b8c7eb1cf104660168119030e09040e64119847605c436886cd0aae16fc2de85490a8a14fc29b8119180607ac0fc83ef17020ffc47241198232155c36686d10b7a1b3c365853f0a6e0f6c0fb85fb0bfe180426e88170fba303c6058c051822301c32c86b309962c9240bc5ab0b5230c23eec1f70aae1b3436885bd07b61f740a586d10d9a155c2df81cf184e0d3c0f28a9f1cde394c5f847dd869a155c36686d10b7a0fb411d87df0792052c2a987a5077201145ad46d9869a23fa08cc5f504761f7c0b885570d9a1b442de83c9005a306c1ed81f707da30b45b4834d0b5601141dc879f0f461e843ea8e950db2173c3748c0d0fba060c08c8385089a11dc21c843118691f7601681f718760e240c181890b151ba60a58e548db3155c36686d10b7a05c460d83db185a08ec3ef83c90b560fb45b4804507721e941a6802d0db21ba40c18c0d0296154a374cc1b073a07dc1a283411cad1b660fb8c3b005a151429f89c5023220741c2423b8da21b342ab85bd005a1b3c365823b030e1ba40fb83ed0fba01740348a7d08761b6461d881713e91f763ee85fb0bfe17d4743481d887211ba08cc3450682036c4aa8118902f1ba40fb802d0476060c1a28341073a395a3eec5fb0aae1b3436885bd0dd200b411d81870d9e151429b85ff0c0208dc1468e6b092e0e141ae8ba508aa292a374c1710dd217ec60e86b30bfe307a374c02d0476061c0b886d10d9a155c2df86cf0d9601a453e86d9183607ac21d46d98c0e08dc526423b82e2155c36686d10b7a1b3c36585450a7e1b640348a7d0bfe08ec24e85ef0dd21b2c29f853707b607dc26e8a771e3607dc36786cb14fa01741a28341102d08ee36786cb0db229f402e8171068a0d0411d8c1d03ee205c61e423b8bfe1b640b885570d9a1b442de87dd07b607dc11d48178b0215fc4fb8b4914b508ee365853f0a6e17d430084dd14ee08ec7878c3484771b3c3658a7d00d2181c32c8a4d187e08ec40e47dd8d9e1b2c53e80690a8a14fc2fa86010dd3306c23588168db317fc0b885570d9a1b442de83c90bf617d43008e6b069e1ba460f8c11188a310c1ed81f707da052c6188c3f16da16ac32c804514f21b62374c5fb0c0239ac1a781710aae1b3436885bd0a7e14dc2d486b3183a303c1ed83ed029630bc26e8b6b099601142a987a50fb91b562a48545068a0d040f281b70daa0eac3418c0b03f22e22341c6d10d9e27142e78b0b14421614566459d864e3c9461a432788a211645ce41718aae1b3436885bd1cea17d42df81cf079200b42fd85ff0c023a141df83ff03ca0734120823b030e167436a8683064e05c40fc8c0b144a30420b8cb9102e22e22193c34b07122f040fc8b8516f62e345b8845104b20c9a2cec02d030e1b443678345068206e477883a50b391a0e29f83510a8a11ac36786cd0daa1ba453686831cd61144525ca6914d6181c5254e6b986e1acc61c4683988639ac3414a6d8d9601a452689f714da182c7354e8798861acc6204e859cea239630085370bfe14fc4724e7586a2155c36686d10b7a152429f8e7507dd2e965d386b317493a0e2e385529cff054473ec7391ca205d2739c1eb07dd39963f18e618faa163272bc0dd0381394e73b81509c1b06740c14a798fbe1b4436786cb14f2173453e4d6f87c60f0a5a7cd6f169e06345a24d6f831606446054d6b801600f25e8c14d005a06247358c0d03062f44101802d0306053436886cd0792170c3658341067635ac61685bd0aae070c34d83c51ade001c0bb4d6f941a00226b5c5490a6e0eb42024bd18da21b341e485c3078630b45e881eb16d11b562ae86d497a30f241e58c1b0ace3c1a5e6c2b30ce12f1627c84e2976b00541b84bb3863e) (ReplayFast.packedGroup 6 0x16044f2478d8da21b3458f858114551c9e1748727134e27e44bf84f70dcb0a9437247278b020aa44df8995150e13dc372c4a901761bd233bc6d10d9e1b3458e8b23145227744e08a41132e2a2410d830f05ce0a8c05d87d282c701a433a852b0afa0d1c372816288771b4436786cd08761a0433c8ac1158a1604507443b8d9a1c9c21d8581145619ec504443b8d9e1b34591867b1579058e21d8163100a2f620b1c6cf0d962c943408ac680bf1d5c3ee8069004e1b4436786cd0d96017c6098c2f0696196447a8ae115c619ec33b8aad0aa6070c3a081630b85017e3ab87dd0d9e1b2c02f8c1d0cb21acc571405f8b5a1f7433a80690d9e1b2c29f85370f1a196457184e300bd1e3606e834d0da21b345fe81490aa61d041ab83c90796170c0f58b6a8eaf159c01386d10d9a1e342df81c30ead1e362b3867500d2009c01686d10d9a14fc29b855b0b7e070c3c684dd087e0e123eec7dd17b11f7e4f685c28eaf1a0436686cb0ead1f762b2867500d2009c01686cd0d9614fc29b81250ab6070c2f984dd0f1a1a043ab478d8d9a1b2c5548adb0cf62b623abcab10cf22aba219c14913e101a606e8ea900d210cc60b834f1d5a307c2d487df17da052436886cd12d21f9c3ab85570b7e073c5038b988eaf3aa40348ead183e16a45f681490866305c1a785530f7e009c0f9802d0d9e1b2c1a283330f1a1acc60e864f08ee10d43ab84c303b2081a3c6c149069e1f8c3fb85530f7e00b42ef83f1070e11dc53883c68cff196431b44339d5201a47568c1f0b521f7c5f68149004e07cc01686cf0d96127460e86b30c0224cc2ae8c190cb224d43f187f71026266c511863680d31f7c016834b086615a43c6806907060e1c1e183c7071211dc1e484c306ae1e3c3a08e9501b22fd40a485531d5a200a034c53f1d5215143ef86030f1a11ac21985690aba009c0f9834506660fc41ff8207143a073c2dc81c302320f142618757069600b436786cb0cfe28343ee8bf5186630dc7358659010201a43058b12941b1ffc510467f805a200c22887dd0e7e1ffc5068a0702aa2adc33f8ba6943b0d14199802707fe081c1f8853f1d5215143ef86030f1a11ac21985690aba0d2c0f986d10d9a170c1e483bf02061d5c5178a250b522872517c6030b3a0d6a512c78b0e821fdc510c5530292283250ec34b0da21b3c365834506820cec1998bff187230fc622814908a219641ad8b1316161d0474148038b5230e23c6c4330ad2155c01381f30f1a200c1a58a1d0fee2ef45f085a902921f8a50ec3f1100612745ee899b17c128365fe899b18011e362198557100612742b4834b005a0e0c1e183c707120f242dc84c306ae072c3c6874105823b345f085a90d16154c359814917f927d6014808e8867037429f8ea90a8a1f7c301843308d61b4436685bf039e16f41e4802d0ab627d4506835706b60e24228838318720efc0814a0d941a1f7c36686d10b7a0f242df81cf086614fc75485450c0611ac016855b13ea1e4c3f38a071d5a2e9a506c7df0d9a1b442de83c90b7e073c219853f1d521514301846b005a0cec1a2855b13ea0d041998bf517fe1144081835b077e1e3c1c38e95162927d61a586cb0cea16a42fd89f517ea2ff422886b306b6246c3c449f586961b3c36686cb0292154c54f87411cee0d6c0aa84510c12182c7358b2e93c71d140aa4955870e10fc1e348c587fe35ba3efcea9118a255460d802713c603745fd81490b520fc41a581f3005a39e472a8e9514aa266c620849d186a1f7c1c4838508ee167421847df9d5223144aa8c1b069603745fd85a902922a7c73b85530e821b4436687df06ae170c2de81cf0aba2f440a849e3918a25542d48ea918360d2c01689e3078527b60e7815093c70f241c1838901ba2fec0a48f16918b23144aac5f50fb124ce016855a918b3ab462147df9d52306c0b1c3c906ad046601386d10d9a1b2c2e185bd0386155c34d4103804e1b4436686cb0d32058c2ab8e9281ab11dc5014027804e3aa408c802d0a7e14dc1a2834106760ccc06e855b03921f642ae85b9078a03545f58bfb17f2040c5fe849d079e1382081c34b0986073416086cf0d9619641e78c010d6624cc38540d5804e0464016855b039216e41e283c307fe03843ec8ea90292040c5c68c1b16d20d2c02180d48dab1d3434540d581aa136c62185a91cbd03560e6853f0a6e0352081c549004e0464016855b039216e41e183ff039e157406e8ea90a8a14fc29b810318322e043ef81510e7239443ea8813046a1b546018385030e11dc1388063051e30723efc02d031239b40c18c028dab00b436786cb07120ddc2c6864f0cb2307211ac1f902e5040e1a280e10a92009c08c802d0ab607242dc83c307fe02bc1e281cf0fb20374754823509b628343ef81030a8a0464013802d0ab61574754854907560d041a280dd038207242dc83c503060e145a784370da9040e1a581490a8a14fc1a0833b04de11d4125844702060ddc020818902a21f9c51b8be08fbf11645ca4235804e0464016855b039216e41e2855d0fb23aa42a2853f08d608d236ac34501ba0d040db8027023200b42ad81c90b720f0c1ff8ea90daa27b211ac34b0292130c0e481cf005a08d422887dd0e7e055412887df0aa617542e5805c8fbf1b3c3668a4a846b30cc1a581c9039e00b411a81510312)))) (q (q (q (ReplayFast.packedGroup 6 0x19ca3c6c56302cd1e2626d83c48ef30fb4410476983920c4c0e5475789f61404224472780e601b411480b0804f009c5aa4707804e2bda26cc02709b1169e01385a681e7009c07946f5804e3bfa376c0270ef11b960138ef28a9b009c2a64349804e0d22370c5ed044a1b760ef81c88db33ac41ac46d180861b8a367c74110191b363098ea10d971efc40646c1943e3a82340c3590e8a054a33bc34b1cbd18de228880a8c3b145418786f2894312841ad4549815200ea2a2c3b31cbd14fe0c4858c8a6f1f54409858d14c618ea250c1490f1112760a589d8887f063c0b943b9869a3a621c9c9cd13fe032c4bd4345891a112a1a0c70701090cee14680e486672a041c943278ff2266a0fbc38906b105c62288358805b05c401641f5915a39920b1c74106b104ee0f981c8824b09340e787ec8233052c7458e8882071acc09d40dd88fa27f2034c3dd0785017e0f1801102d1017600681f6806717f42ad402d8d6618da013c6d10d9a152429f802700d200cc1c481f5005a30ac7568c3100ba16f42df81eb03860fbc25089c50cee286433d86ec80bb00b40348ead186207d461580330d9e1b3436585450a7e159c2b28c13185a017c613846b08a2037402e857f162219e4589405d8da21b3402e86791619037601680690ace304c2b28c2d00be309c228853f0a8a11ac756853709ba07d461580330da21b3c584857f160d017e034802d03ea159c06e8565093a1872016c5ab0206159c01680330712009c1c2832700d214dc1f881f50da21b3429f80dd09423c1c2ad85bf07920fb40e18163023204945fc805f087e1372092c549064e01a429b8405004e040c36886cd0ace16fc0e781f50406022425081230b562d3c0a4834d0fc104661a2834106760ccc5ff8b6d02921b62081c5ab01ba152419380690a6e1014013820302060464019834506820cec1998beb071e049208cc549064e01a429b8405004e080c081834d03e6052408c896918063afc086412583ea0d141a081b900660e2401383270a9201a429b840501120fc45a0803d001627aa08cc0270a920c9c0348537080a080c0fa810300660e3c06e8345068206e433b8389138a0fc41a686d10d9a052472a89690f423afc09283b9077a0f241e586790b8604640f58b6c824b009c2a4832700d214dc202820303ea040c06e8345068206e40448033071207cc022810d16c235ac5a2410d831a05ca081c125069a07d46058c19020630ec0a5810d0aa61d041ad8459173d19de1c486cf0d9a25442c1857f14690c9e0198389005a0e0a0fbc19d02d107d60198389005a1b44367883080670c9c0fb8032829f09640a9403380660c9c0a781f5186601a4615834d0ace00b406e8f07081e2fe41e483ed187e05245b385ad0996011436e414f806630ec034803318560d3419385670da21b3406e85bf17f2073c0a485ab029e281c5cf432780d21b4436685490a7e0c9c2ae86770b7d049603486d10d9a152429f8565024a19de73985bc864f00cc06e8bf9183204341ab8e670206052403489f7185504360348c2b0da21b341e483cb0b8607ac5b3410380d216ac615403380d2009c01686d10d9e1b3436585490a7e15f401980dd093a1a04081810d068e0c9c33b83ef0b7a155c327865108ee392c02f8c311872307c5b6845107960d5c74f84308cef00cc016859d8ace3b22250c0dd00d2009c01685490a6e0d141a081b90382080c1ce8676864f04341a3806900661a0408180dd0afa00b42a4853f068a0d0419383ef0ace156c2f78c430eae128402f43278afa009c01686d10d9e1b3436585bd1536155c62186511c96017a086c033093a03742be8027005a1b4436786cd0d96151429f81c3024a16fc2ab85670ca211ac725823f021a1b042ce8c1b064e305c22a8b988d831b443678acf142a16045664681893a14fc29b84de80673ab40194677880a0e0a295c18d02a205de760817282273afc3fa4033806631140898c430cb201a440b852b085a05dc1a68027005a15242a2853701ba30040a487e30faa16340c4818d1822080c0c28405051a125c1c3411380d200cc40b8177069a00b42a4853f0aca03740928f071802073c0f583c902922db41f780450f3602041f8825102260e0a295c0331d5a30e42958c430be61f62295c0331d5a180c61c8069005a18042ad856713910c061a686dc82ef01a40bb8033186215f40168301184e17f447f855b0aca1872277c271087709441254301885a01a429f853709be040a0bbc03300d230c40b1c6cd0d96058c2ff869a82c71b4436685670b7e070c01341138d9e1b3454d835d0c49017e21d81128067017c2be80690da21b342a4853f06820cec06e8033021a0d1c004816307de16f42ab8a9b02ed058e2b383611e0d044e08986810dc1043603480270da21b342a485450a7e070c2e185bf06be0eac4c583ee8067037402f86750afa01a401386d10d9a15242a2853f000e14ac0b181c30b8604942df835f0f2e0eac1f7830100d602a401a876900661b8405c8a528067012400c86d10d9e1b34360806b006a00cc33b867909de28d45488a471652271c4f0899d04360b84150830f01760432277c6cd0e4e1bd44d4898113f613bc17386e48deb1b44366858105522a344cc89c305c212a405d84ef0de91c9e36886cd13ce160452146778da219dc3c68727147e) (ReplayFast.packedGroup 6 0xffc047412982520b1e5e482c70a7215041a382d509c50b1e0228b58855705040a280b70e5504460a1814703d601aa03cc547028e050c2a0814516ce2d64008800b00f224fc49d8b93017a02ec4ac895308ea186c30f860312b6257415584a905d613dc0888bc3167a2ee43968a150e5e06443324129828e15041f189fc80f32e4c5b48b5900222ee45ac800b167a05140a0883312ea2d9c5ac86d900f2051c5bb82c702520d643c586f9004a062c4d58bbe8253051c0a08145106625d40a1897116ce2d6436c807916ee02340478007089a13c422c80c108a62f5c4c38bcf0be611241198989060e04a408882e70386260a094c145028225d419887290e6204a428a89910d2e288a163c145028225d40a18971000e263418182dd10c61134278845908a604445eb8bcf0e5217cc4cb87310ee2093c09482c70a2a19d4326899090c7151c2a08145131e0d643c9871b0186094477a46d980222f0c0a2814312e2218c5dc883d1342030436c49a1907a1b4c73b814702862aec0aa83c9039e01c2419cb59001600445b38007028205144d08b4701de006c5d780e706762d1c0778baf0a8e0cfc0a18541068606dc4d280bd106526b60468b349343001c5ac80110016268400d8b3c8e1b1cbc38649a186962ee441e833f0282050c1a18145142a2db44d089a5036e07042ba89ad02f203944d780c90da601e44158b72938f17d412549ad828605044d08147011a26b403d8b3501de271a5b6ce671cee0d6405f815296d715ec0c24a15817a02ec3404833906628525b4cbc316cf004c5ac4b6187c6170c34a83c496bf0ac40c24909883a24225adc2b5055a06125aac459162b0e3c32c8359162a16325a7c4ff02392d261d28382968b0abc1108179037d2d061558660965f14a409a40e381721804071824f1dae0c540998489165d038e30080b90636038c0998b2f8a3a112a596c4b5095a0e12594c57b09ca138c28c8487070d2c8e2ab823d02d92c7e298853d080907be0f781ed06912c762188e9f06b1167e17b859e962b1d043f94b1387fe0f0a588c425165a17b2586c57b12f60e1c25783aa961708944bf842512f52c2610f8348960f15e47724b03896219aa149c293030d2bde38d879295c7142c7804ae18ade05aa56dc1e303952b662578496959f0eac1c24acd864614a40994ac78ad2059a02fc56900bd29f60fe81c314f92b160e581cd03c2076c561c201069129f60cf81c90396294c3c68201055a29f2497c1e3125d2b060f285690b812af62b1800d03623a7255bc5f711fd198e2b68662925f07240e587690f3924261118089015d2356228899c8d0b19ec3428926919b07940e548c391aa230c46685d71211230e2e785cd11852436190831703992356486892f0ba22352558c4bb096e036a4e2c31913892abe1908a3e955b00542b78a788f971f2c267483b878600542b7883b078a2ed425a851909f210642a64aa987862a6e1e38383070e283628b8a0c95230abc0b34a8d83ca15a42e24a898a462eca543c1e5039129963b482068f3b00440f1805f14ca1e740b64a7d85da0d2253cc1cb039205a40b68a6d05da29f23cec2ed14f10006000855107961e741ad4a818396072453ec31314f308841a44a718a120472536c16d056a05a2535c6cb14bd29a600681ad02d5299e1c7835694cb078c008805f056a05b2212c4250bd92986006819d14c1298e280854c94c305a417a816a94b712540744a53833e15d40c24a4d83c2072a3bac2ed039507560ea87590ee9292e20b8404948f1c043c94a4389161952520c1eb00dd28fe29286be946f0aec0724a35834605fa517c57b030d28ae0778024806f12f401b417b82f6072451289c904520d22512c1cd05de0722511c5250d79288617c81ca943b05240a5801b054e1dfe3bf81929433038405747f18fd61fc2507c6b30c79283625785a694131acc49449ff87de170244ec1e9059a072a44dc89b0cf622724fec1eb068e01c44fdc2f11e0127e61ec83990a9927b62bd89ec93ef072418889f1855e27724f6c183055e073418889e193c20732071c31b01c6148c09a49eb8636149c20281350af61064071838493cf08040e649e59dda09724f0c1c913bb089c177834893b311641ac49cd833e15d42d149c982fe271618881cc9387076c0e4483d8296270c05a8bbf1752052441e8bb89383051c0a289c09387270c4e2814b177e0cec5d449c786762dca4e2c14b177e20f60a1814713de05144df883d138300344e0483d828e05145c98b3d16ee2d6407780971079270e0a48bb8867705040a2833a9383067401c49bf828e05044d5499d933a0d6a4d5c20301191bc62bb86f093530f241ad499d9d3e3a824ccc18b02e62b0c3a149978c02111a4cac5bf0b820bdc4c0c5070d5d25fe20d82250bd925ee2bd838292a316fc210c4210bd92536291812e926712b4381c51f0a99016e02d80230df21c0a47ac5ff049922b618a851d026120c61348248904302cc11181c88c8b19145724817896219c2402c4ad086e125a401c2f505de2b7c24b448f816e123c2fc84468b370af42cd47f985fe0a6477b464d8a420c7432686ba8fdb0f6c1e147e1897e0afc08247dd8fba014c02b894c8fbb26ac02a893e8fb308c40594113831e163408981748fa712fc08046f1892a0e1a04dc7350de2026c0944797897e)) (q (ReplayFast.packedGroup 6 0xf125cac3e10a991b2e36586109693116467c4b45817233e422c8d44968314cc2704b2f87860f1c1e484c313392c8e4b884a115fb130c1e483c4903f03145038107103d2bee228845319f507d645781f48c3b1b0c30e4329827a0ca20bdc14702f529761a78a5c805b16a40164abb86962aea4afc2af12bd287609f8a1c8e0f15cc38349b98ad226e21d5c013075526962b689a48ff30b643fc479d86261e724fcc39713f125562ac895495db0524371409d869602724b1c41712c5263e1ed898e939308044e44821972220824f6c9ed145d2afe0fe89c28a93002c2a449938ad62afa1d7c409075d1e7e2b38992872b185c3cf41bd8c020e520ddc1bd067a06ea574c007164512a62548b40868b02dc1a249838bea260a402c51710090cee05a833a939b158c4e648318bea20c24a2c0b512891a3618b868c95cf12dc5ca4adf8af60e1a561c573169127c619189f0956b0c8c5974ab38af60e122cdc4bb0b351e5e15f87968c8b12c432247d988521f623bcc5670ef1265e05c89968fa70afc3e94a3f8c02398a51ec56f1769276e3008ade80cb141403249b983ca059c0b68007001a07245a2824a936f0e3c1ac4199830a061c0cd8199158526d616582650491269e15d810093471074057499387b61c8a136c56d04da059a4b1c53d0a8610641b8836f0ad611ba4b0c2cb135d257e2ac831904420a541a480b50596093437681ca89cf02d412544e589ce14c4272494788aa25c24a2c5fb0522092a3fbc5f50c4d1e7e17b82b90d5e14ec339472b89fa1aba353c2f30d261aba151c13d05463bda2c7c22f0b1e2db234bc41907851a3634b851b0d7916d62d58e5e8a6f152c1a185ec89ef12541c244c58bee3b82235c4f70d4d0ef60f281c68137026c1a38b58843b05040a2800701cd026e1de821d013617fc2da409b828208741de8b7b17ae151c19f83390a820d0c19881450fee15642ab85fd0bee2d4c5ed809b0e5611ac262847708fa2ea4073800708de03d2262c38908621ee4262839b17a5131632c853688d711545c9409b867e151c1de8b7b0282050c3468bc90fee17dc337833106720d0c2fe8b5317ae19d45988147026e15040a28bc308d60f2c3cf8ab315d2257c4da89db13262bb416e8511098a12a404d47f7877a1a8429c83310d7e0ef43468bc9043a2dec5eb85790ab623fc2d5856717722f0c1e5879f09411a361e283bd06621fda2dac69f0d4214e41988ba70b6a1a323fbc3c7039616ec3c0c69f0d3a17dc51f421d877a08740e583c50b761e0434e479f88b22e4a10ecbc90f3e072c0a18bbf077a2dec10e8bd3069a20f419f81470686073c0f28bb9037206340a88e77153e0ec44d38053128d08765eb83c907962f0c5df833f028e050c19c8343043a2cf40e581e5177206dc5c9826f031609644a2805313451e7e5e48045107a16ac3cd814702820fc44db45dd8f9220421dec3bd0bba2efa1dec96d07a2050c5bb853906620ef435d8bdb068e2d645ef81470a9616a4359879f13361ffc3d287f717921014738896300a626e23fbc3bd17b62f7c2d4883d171a2f0c1a583268f3f0fc41f983c7179117760a081470bba2ddc3cf83f1011d1e7e5ef83bd17b607340f9879f03b22f223cfc5a9107a0d3419345dd80ee05bc19883431d1d0ef60e583bd17920f142dc85958aee3b221dec53906621af42ca896107e22f7c2d481cd03e60d1c5ac883d069a01141de879f0f4a1fdc2ef8e830bb925860a0834716b22f7c0a383c7179225844dbc3f3011e2dda4b0c1470286258457e8ab5136e19ec028805315f628f42dd8ae68b2b0cc45ef833f06720d0c5ec8b7703b22f242658b53091616525ecc331039a0d0c03b82070af22f625f0c5f90916112a5eecb59012e2cf25ecc33f067217ec1478249170223fc13747c78af6156a3bbc3e307890b26134846e81370c0c04d8777059118fe31f855a8f0314e419886bf0d7a17dc34f447f8f021f1c23f432981920a74194812a8c331864339406987ba004c03483c50dea0dc25eac2ad05292f4626d8789088614045e0cb2d0a992ef6060835a975f0c841038ba78af21afa528c383070e0e2423b8b1c948b29445224ba5816a149c098832b065a0c6c18a826f04911b7e36f8ea0973f0b2c0e54acf97122b3a5cec2b7097204125ccc20303052bce0578af301612e5615c861b0ce52e4611480b288d3119c234854c971b0f6c1e24a158b56011c50a4b89870a10641c34b8581fe12cc25c8442970317bc1a94b7f878a105c1e34b7b8be21aa434f4b79801e0dba5b8c7d50e712db620d85ec96d317cc47f4b67873a0e1250ac34d07e639a24f8c5290d7526be10281ff06910fae00983ea8dd714cc29a86ea934b0c440b689f11e5d24ce20b85fd0eae17f43dd8933089126862298ea093231c5c39e44a1869612824c7c7ed0a320f124c6c57114dd26262f886a9130f1a7c34d83210e49260e141897584c609224b8c34f1d3125762b9839b0ac216824adc1551d82393a4acc1f31335040e23e810292a709a4797493f808200ec00681b8875715042a585390a8e2e04024800b07562cd41c780789277081c1e7486396ee010c5ac41038b52040a419c45313391dc60c485a28e5f15c4396c5fb1dc11cae2a3854108de0db2163c1470282023a094c129058e1ca65ac804316ee1b660a381410c9b) (ReplayFast.packedGroup 6 0x34a6c4c4511b11392e12881529ad703b40614d4d937e35162aa820313ef20ac5cc89f707a134fe0c480389a5b060c0c382af038134ae0c6814e97e306445f84d2984b211544c84c3595da30d2693ca1f029d26460618991029d347e3f3814e9a3712cc07f4d018aba361a62dc2d50395269e4d3803c98af001c0f5834701c20b2c04483b895ef096422c80c315ee0d6a619cb45029d3076147882a982f114c523c19101de0e3c4db8a470049207e0038259103d2fae047831f02612ed62298b2e8e4f39445f583ce8a130f8c03943b980d601bc2848f0083bb077439383b8974f14645e247278aaa2d6c3ba826e87730774128834b077202e46198c17089a2ed45d387270292155c223848d0916157469e8d491a0209dc60e8c3f8b5625a260bc1dd077230cc05c8251187e305c4c58c5698b312341c24c57829215741a58c58982f05242ae8251069634b46958c331876305c6934c3f877202e42ae8d191a3e30cc68d8c3f1316315a1dccb490771316662d868102a639dc54f85ab1a7a0e3c62c4c17953e16b460b8d30987f052c1a58c3f136d316e0c6818b18b50f5e1eb854d07ee0f0a367c6cf0c2134861e383c30a2e13ec2704d1d857219ca681c38f03221a0267cc143028e01aa618c449089630462568474968b1bfc39f4afb8786146427049e3851e060241ac55504722d6c0e582f504dd1dd617a87748e4f06340a98c310e71110618c802687cf278c1ad41dd906a07746088b4908820d441f38afb168911062ae855507c635bc3bb84d107ee0ff467c854d000e110455983a30e4e3c0417e82f9066e2e5658885c287af0f5c5ca4b2387fa121c37541dd906a07745914b0d86222c325c3c5570aaa2e1a586c313145d07762ae81eb068e1da40ee43e78aba0384585834703d600240058d0307ce150c29984051619340e29e8b1f16190f9e2ab8c2f090e157467c847507ce11242e18cf78d2a33da67dc5c300e60eae1798ae283bb155c05c824b04fe00241d581dc99f3155c2aa8009075615345c3c481165a111a1d5c3ab170d33de17986ae946f064458a4703878e2dfc3814285850a28dc0c24cf58a7a150c23a4c4585620402617c447185e112a621c31f0269310611180b0985f13e423a41dd859607740fe834883bb0b2c0e481dd0691306605c8c18964720d46838b231a8a052467c8c2f0aba31042d58d3a988335bc1fb85a9188a351a5c5c7d70c212c8e6838c4102920d2c5918d3f0b56154c52e874108ee0d641c48ab2964715745c581490eee2c8c2d48d4f13da07ac1a38695188531160f583470dc22d82620cd0706a211c46204c4387c62c2c2e14c4182920d2c2ab85550aba310c62087930f1e1d043f38e950fae154c0a984311d42184c308818908ee130c351867d0306061456f897f051e2a0c55785810d32352a621c25919e531062aa835b06b20f241c48ab3070611dc62087b7086131062aa8e770f92054c0aa86130312073c351818312fe170a61fc741187b16ac2a94c3b9cee399c3e4815306b216143084c2b8e821efc60fc35b15fa3a8260cc28f04952ffe14684e6906b20d4689845919e52ff60a489690fce2ff25dacbb51a4120d61dc8c33106a16ac2d48c0d1a8120d61dc8c331a0e20d40a4834b0aaa154c3a0835907122ffc69f8385091612346a68c1f1a052ffe1dc8c331a0e20d41a5814912d23afc5ff8beb01c12ffe1dc8c331a0e20d41a581490aa61d042ae8359071215541c2848b091a352460c8d0097fb062c5498c030f3120d60a4834b1a5a349c2d5855d1a56154c3a08bfd091620d469749338172092a1dccbff029630cc1dc89331a8a34ec2d58c2a926724cc2d585a9182e3502499c14b12651cde2a98a5d0e821cda1dcc14b0696347468d85ab0767154c4b4874107720d6c1d98828985f09641a58e790aa625a43eb87410fce18441ac8c2f029d30e626a83c4986f0e842428384986b1cfc0a94c2b869639e42a989690fae1d043f38359185618440a98c2f8b0a30ba619c55d1ade0fdc3bb83e3068e07ac07086e10ed2081c2e18b61066e1caa618c0e11ca22faa617c55d1a8530ae12c8cf893530d2c2a9874112e2130c4d44bff9a3234a45ff8d270b5605244994bff9a5230ac5ff4c2d89f214041e24c2b8b5234c41a381eb01c20b4c5b08225040d309e0c68c12983f15740a4834b04ee30744b485ad181a353a60cc149069609dc60c855d183a1e4c3fa880f12d20d6c2d683c9183e063432c81750b1218343a185e10d4639dc3ef4c1f981a352a60ecebf02ea306e0c68d10983309dc2ae8d3d031a304c0ba84770e961d045fe48358cb205241a585571cf2154c3f5874117fa11dc05c88350495305e16a8346982709dc0ba8b3300c530465c5845916dd2d265a48afb1a892d262288b48981f130c1e247018e021fd2606c2d513b5302e0e481f302e5301e0058e5c980b062c54981731807073c09d4bff82922c8a499c34b0aa61d045ff8bfc89b7136c3c48933078d2e9e5d38d2c980313e42a641f78e8207da2a2c149069612842a2897097ff11dc52e4bfd8aaa0d641c4838497f70e941c24bf98f4e0eea239c35b07663a82238c4730a7611c25fac1f301c12fc60a986090b192fb616583488dbf0ec41da86de97d707cc0864be982962f6626585ad12e12ed622c8cf4974f116467b49a99352))) (q (q (ReplayFast.packedGroup 6 0x14da74dc98903993a6611681b8949316a452446ad8d5a18924e0c5a913813a4e000873b94f21b6439d480988a60ffc58983c70792130c4044e918d5218a239dca7903ca0cc41a1873a9cb33964744480990122682742c4cb141e3b5421a49ff81de0342349c6930b8914de0008a790a6e00041a8800714f207944ff4e7589be026a4ffc5410a9633e44ff4b618bde2d8270bc5a91c2d39ae1e2809b07be1532706c5a9198938162d48d169b1316a46fd4d758b5616a46f44d139bca011c6894aa5954a29421f0c25107c2189a587c451161d29e600381e514f1351622889709a7f16a46bc4d118e8226da680c5a90b5636b2552c4cb07e22a9267dc6bf0d3133ae75f87e702b926a622989a898af148435e4c0388a6307a5b0c66716c2188c281846c92b30fc44ac4bd19d6e193a5dbc14b1ab1270673c87eb141d01764e0805c974b02d46cd4b618cce189a597c0b51b212bde077825101852a6e2298eca950711f44114a619a420e1a522c4511d812646333864e8e6f114c1a5873680bb2984706819d00ba06140b5821f0632244e5ad8348903f2d6c013480b862e1afa3ffc92f03c633e233bc9bf040627b230ec5350a86125c1c045e38c52188415c88168487090c57481e103310bc6616844280030004178847b816a354a178c47b000215547438453016a2d8474d825905e23b140c4818d101a363452f8eac85e311ec0a787e705e111ee000856908e702d46c543558aae155424a865285e3114c76840018172000212acd1d0ca502a6178811480e70e3c55d40018ad201cc0008dbc80e7178c23d800100e60d5405c8255008a357c6878e7504b21164054847318d509560a4834b0dc609547298d008bc7000403980b9179e343c6a28dca88f7000423d4355800202e403983551a1d15462b28cea80e700042a880730f5d154600080b91abe011c12a8e8480e702e46af847b04aa010c0398e7488f702e474240a9800e02a423d83c9148111ee22c8259000e2bdc04e80ed1a7d11ce0c580ef13210d565a487ae84ab116412c814906961b8c3698e5b1d661cfc38a83c9018a207c02b8e7483ef03bc06141dd871e28aa085c40307f61532025c555070e2e242ab83fd17a1000602585690002042c1a58d571b6e3b140a58c3c8217012c239810b08a209540a4834b1879042e08580010aba1594025855503ba01146f98dcf1a26358c660845318ae394c0fb8382821711ec22883550096011c00085690216052c6db410b8696042c759447b8ad215941aa80011c0a052c025804706a20d2c0028a451da10d5602580470696052400287c106aa11447508eb3076215121aac04b008e07760a4834b0dc60014000855d0aca3b442298d891ca635d2000c569009605bc0ee8001008e39aa000c1dd009611ec228855d0ad215540038bb914a2178c1f88551000227b41aa8cb516160f241a381eb19f511ee0ee85650ad237020eec5650ad2012c23d8047008a35340ee447b88f605242f1c34b1db111ee2b2804b08a211cc0238d4d1a2511ce0a4804b06962bb461e42558e821efc239410b800a1b7c4b44109829219da025c5690212012c6dd81090096042c7688ebf0fce15746f18e9102bb0634601404b9692341c0ae8b4918563b4439f871b0aca15740a4834b1a2633cc68881dd04b2055461d80c500961b4a0aec4530aca2a6a084c1091b7604240ae81490696155476887e7000a357474c8e9700863b140a78e53197606246e48347047e06120aec109021711442298e9282132a0c216807314420d44757855d0aca3ba41a58557165e3b441f883f702ba1b845dc8d571b822edc6df8cb51d8a010c3ff80050aa2052c5d28913110636dc2f285e3021604244f6883503e6236404285df04aa014c30e847b10153ba61a8856514892a0e2168ee90aca15740398351085a3abc0a4834b165e30ac76883f70e7e203400286e1008632fc64d8cc11ca609640a78cb70c22160441a8a829dd3114422985651ac50c9e2d483269dcf316c1e78ee5839e3b7e0f9852a83bb07746484ba18e9605d25a4c5551d9d2a6e216855508a22d245d08a9a9db3001476847fd86963aca1aac35508ee0e141c3838907e21ff253dca7b00c53b563df88189da31554765448389060e8c1c24ecf87fe1b645544ecb8f821e4c5874ec588a61554761c7410f7e2c3e58783589d8311f452e4ebb878e28341e14eb78ca60c745114a0d877e25ec5068ade9d630e84241838495372c4c1ff8a9a9d5f15546168b2d08d93ab60c2828f1b3139f62b38e7c9d5311547504ea7862a04c2752c0b51b1d3a1e05c8e868f5f02e46f0452f8f5e14ba74fc45114b93a6e2ae8d949d3315946f24e978aba378a749c5651b013a466868d4d1b913a2e2b48e8a9d1f15b42b58db89d17159c6dc4beb97d60242743c0b51b253a162b28dec9d07149c0984e7d8aca376a715c5a91c5533662b38cd89ceb02e465e4e6f8086341a736cdc10ade376a510c11505e22882735cdb71a9a341a6c4c4531b1139a6229845119492c5e759800507921f0458b83c49ccb159c6544b618aca365a039c55d1ade1ddc0f5834701c214644bf807316c213825d2c895174a240a731c18b0f0b39f40a943e18cae1632039c00707c20f1427f80728c27130c3c286129caf06340a94e53831a1cfc3a58c0382a2300c08640d3960a) (ReplayFast.packedGroup 6 0x9e413e824f053e0a7431685f5124621b425f866e80ff074c035883d02960b2c1678ed7069204cc06382970502149c471890704f201fc3b7876303f5074e186830b12522b3444b419780d6065a093c06b079e23240938921032f10a450c41278b9e17444948907121a288a06fc2dd058501ae06f884f0462248403588c9065e173c2e88929120e0f3c51140df80d6232419b82090296037c4548227045e22e44908127112e01ec18581fb0eca1c44051804900a201544428a7111f5037e19780df032e04d455a8ef31251065e19e80df03a6062403588c9041205240a5889700f60c2c0fd87650ec21c443a882db1a3202940cb81930306104c2be82a90af223c4505892283a7006c0e9886c85b701ac464814b0412225c03d830b03f61d7409f833703b622e455f8b7d05b6238c14d82e90ef50b6e45c806b1192052c104889700f60c2c0fd875d027e2df416d823311b60b84150877a85b701ac0e240df831201ac4648337041205240a5812b05b634640ed88b9024e225c5be80de85b701ac464807b024e225a095c28d02fd037e17480de824f01ac464832f159a04cc49485270bae241a06fc0c7027e052c03d830b03f6029c3b2875d10da1cd43bd812b0536144c47180df123d01ae197821f00d6049c4948c5b0d79049e197806b043e088c42782211152089449086c90266225c18788b9024e031c1dc886d0192287447182e105b6105446d43b9843e088c42782211152089449086c9027e22e419e833704120ba40e983b905521f4c49143b98292052c3bf41d38032007c76d88f0824f0cdc45c8209109e0c3c053886d05d20cf409388851e02045429d83b900160412093c515061e052402881d30eaa1cc40934415846623aa174c2e905ce0a9e4938ae31109029e0a4814b00360a9c50e819305c20b6c3a788db11d63cf4119827911c501ae29985310446213c1128921082a0884454821f03fa0cf419b80a71e02213c0a4814b13de01ac0058ef518e9029e2998531117222a419e83370412052408e888500a20b9c0e9875b0e22029c00c8ef5803604144364ef38a4e241c2eb88c9044a3bc62e68920934b26941264eef8be61122775c4bb0cd53ba6242810501c93b962e085bd05f6140c3574ed18be611942234ecb8ab20f14224844b0a021c0e25687029d8b13e425685170a993ac602283cb07751a1e26585ad0d0d3ab615682b30c453a6e28c854c9d27147c2024e8f81d203ac25c85270a99298e1b98371095a298a1eec3dd06e139660a580431cb139b62af8aa68cc715dc3314329860e0ca2121c559048530fe1a68c3e987b0d3461e495f82fa257a50ec219143936361d68d749b133a3c7364829829620a230ec55f0c3929e62b48a78890715dc2414d418ae63ac260cc5f91831201e0078806932717cc4c94c378ae630da5fdc57317f513de2bb84f69a2717c42b287c695b3145c56c4c2b8aee2e0260fc6a90d31307656a8bb7949e26da5b6c57918391ffe0c68e7e802300443ff41a78aea069c0c249bf8aea26fa353c1e5039617042df83df0d4d2c5e35485c4955f02d46c64a9b816a3652528c1e518b526fe4df820307a22e640e482d3034a27724d4c6a31351285e3e0879308a2307a4d4c1cf0b890ece1a583b29013195c2d14737895a194a30fc5ab1a8118762f786670c4115162298b1688f713841e243b1885a1cdc2a28c5b079e087c16a847b08a615642bd857707623a4c5da880906f20df41fe83f7155e081c06b86a10d360cac19889c50986135412489a10a9a094413787b70c2e187c38a8d6b0981151605a842d0e6e15ec2bb847b076200045da83fd0a8a26a41e4861c9353285c6e8847d1b19151621683b10e6e11ec5da83fd016a00040a589a914a218741e48a1708fa151230ec3c50c3a13f42704a51885a1cdc1d8847b029626a42bb85a91bf915162d48ba48a6f1aa42de447b8e6e15ec1d885770ae611ea0aece511cee057223dc34b1aca356423d8bb704ee11f47498d571382359c62d83cf1dca35821d8c7370af615dc2b983b114a2114c29b80b51db215146f38d911aea3b022a2cd750a8a11cc7628dc28b6b05242da4a519ace35946ac847b1aba291623e8eac87631cdc2b985770af602d462d82d5079e073c0f98a450a6e3a6c76c845314a22a6c3e083b1086211f46f34a9b8fce3afc7748a0702a2373c530c18d1be529465978ed10fce0ec2522c2d51aca11ec6ae8bb70b563a6c52243b188a60d2c3e0879312d226841d8835a8e6f00041a88b6d1d56294476587370ab629841fe85f507e21adc238800108a63aac54d8aa58292246c6e186b31b892a6e54d87e70002156c12281cd03e6072c0e785f508a63aac1a58aa5140e30ac6c48552954b370c1938dc48e6f294476580011d56156c12283470bea2a6c0e581cf0e6e1f9c2298d13140e32d46e28dbb008a2a92774cdc3150a36da689cde51a262a946fd47378cee35d439b8ed9829605246db4ed188e6281c6cb4ecb80020794574855a94a32db4000855b048a07340f981cb03ca17d4755834b1aca355c6b38d630292114452883f1064d3b162d58ec0962f0d2c58b4b6d80023b22552c5ad154918762b985770b8a16f4115842516da18742f64a45948a358a75bc22d01613abe29086b69d5b09dc742460d8d461964306473b88b2297a29bc0010e76)) (q (ReplayFast.packedGroup 6 0x24844278dff085226342f6407f91c601ac46d829900c200c40a4814b040608140ff8be317ce0454273824b0492367405c82c105aa01fc0e18e011c1222e41d882e11bfe040c703827b131a3cf4701877b0bca085449080df109d04560a4814b0bf617fc0e98e0714123822035c06100d600c41018ed881fb0b3c0e6406b80c200c403582b5107a073416789e080d7238c464830500ee05240a588a9041a0a6c0fd87610ea21db40c9827902fe03f415b806a81fb031c00c8149029603f4035cd6901de21b2030c8e3006201dc41e814902960184132826104d226bc46483cf060a01ac0fd87610ea21db408a88a90536064c0ca827904f600642be80c70c5a03f4336886d1246032411e411d8436225a08ac031107a099413089af02ae0722035c20d041622a40ab88b880c3238c0188077107a078403082cf00fe01ac436811d0ec2045446489af03860aec0ce4115907a052c0fd811504120d2208ec06b10da238c030807f05aa236c14c814b0eda09ec316811d057e0aa4491823d912e18c410dc9f112510476471806100fe052c46d82990eda09e4063806b10da0b3c0f0883d0692076c0ce81a901f901ae471806100fe0b3c46d829903c200c403b883d029604f403589af0692232410481db03f622e40ce875d05c208bc3bd86c9124101ae471806100fe236c14c803100ee0524035876f0ed61d8c77681151192070c45c819d05c20af412d825d124602ec30388850756249a08ac33d029607ec1068211041e22a4490884f035e037e21485ec80ff0b541678309060e24a444b85290d7901ae167814b055209e444b80c7019a04c4291891e80c3078446d88e3006220f40a58249048e065c2ab85fb000e073456d816b135e081408a82bb057a074c442886d124624a405d86311aed00c6030811d006209940f04031823a238c030803100fe01ac41e814b043623ac41882ff047a09841a4831f0642225c49481390d860a7c436829d0192037c13c429f8d8604e447188eb05fe052c1508923053e18c413d80df8ed63cf43b9877b01be0b7c15342a18fa612fc05a866f0bf6093a11ec11d0436018441e8a79048d086e08e806100fe01ac41e82cf03860d24130819d03360aec436806b107a0b3c1a48061023a01fc0e18261033a06b446d88b9029615a43ce80ab109e04544428051017632720cec16702ca155c0acc00704950476030807f00d620f418c81e706920984157811d02b223aa08ec06b00fe0c6441e806103ce0d2415989230d8e0a0408e889704c20ac443688db00620b64181819d0545079e1658a4c83c30b2c0f089b515d2091a0cbc83d0492090c123415983860904093c78d1371047618c812c8163156427340a782920b9430389e51ded0186030806b107a0474053827f06921dd40358061107a0474053827f069201fc0bc88a9051e0a3401888db054204b416588eb05ae052444b813906062eec77b877301be0b14442867505fa1ae43428928814f0474030803100fe01ac41e814911c6049c44b8139060e02c416581c3069222e414b82a90ede3cf43a980a711b60b845dd877a814f0a5c183814902960adc15c82b510da248c45480c90d8e064c0ca80a700321604427870f124102c608e812700c200c4035883d032e05641a480b116d5056647181591252074c3ba824883a717ec2ff86b882b30b5c4758897060e04e4361815911b61fe40cec773058505664758149047a0bdc34f8158832f23ac41e8149049e091c2ac85fb0bfe1ae44948b5b06920bdc0acc6851b89049e030806b107a0264093813f849e091c2ac8b5b0eea0d22093c06100fe01ac41e82cb1dae2ecc5668349155614d429389290bda3bc4483411d80c201fc0358206813302d4096406180fe080476c403180fe05240a58031109e085445c8061023a080468c809903d6331a08ec031109e0864454821511720184058806b107a0d240f381491a0e026465a40b182920cd415d82b510da236c6ab80bb017e221448885051e010186018884f042a079445c403180fe01ac41e814b024e248410b821b117222a403081e102ae05640f188db015e02ac29e8535006239740d6819d10da04bc1a4811d112e0c6444288e3017603246aa406180fe070c035883d02923b640bc8201147e1bb446d82490bea355c0308031034621b41a480bb05f22212030c0ab0162018429e8543110a11bc0608910824f01ac21480af068e1c3c0358429015e002c72e807f107a05240a582cb059e070c76b83491172225c10988a900620abc0d181ad10da238c0648d9c80ff232403f8211041e24840cb884e80ff23240e9806b107a05240a58127109e01fc44b807b03f61d843a8876d027e0b2c1678349052e0aa447182af056222a4436801b03250aa614b814b04f209ec06780c90c5a247c43682bf124618c44948521101509f628580e1023904fe464814b03a6049c427807f112e01ec0fd875f0ee61d7409f806b107a23ac06f888505520b6c49386c505be1dec14b827d06910aa617c81c684fb23240e9807f112e052c093884f00f607ec3af877311d6037c44287610eda1d7409f832b0552238c13e88eb05b6249c36282df0ef60a7c14e89230fa621b216dc50b068e0472154c8c9024e213c03f889700f605240a58287077a346203fc8c9024e213c03f81cc84fb238c0a580c7016a) (ReplayFast.packedGroup 6 0x2d42bd8159039a072c08d85bb103e288c06081930962125c2fd828f0491064e0a48dc50c4a05240c98dc082b300c426183c702ca0834058823f14460914165883d014e065405d81490ab6061c0c2800103fa0d2415e8e4d1aae36f46c48455154902c60b2883d13da00c426183c70a3e059410681990ab2096c120882b02660b2c2fd85f50aae20f41e2815903fa070c1a480b1092e061429d81a50d5e25fc2df425b82ca083401884c3078e147c0cc85fb0d7617d42ac883d078a056405380bb029207340e58061023616ec24b84b1103e03046e081931b89083616789e68333059412e820d055a0662106c165041a20f412d425d841a20f4125827f04b70d2411ec1fd13d9083616587750499066641e81650496093c3ba82cf13da15ec0c0c1fd122505fe101820d02fd05ee0c086ed03910566300815882cb02ec76c4159832a1d5c38140bb847a098412e80bb0bea3cd415e82b302b22c6205dc25d047a04fc1308031098605ec12d81e503320abc0b281670296001c2ab81cb13f630c405d419983ca08f409f825b02f60974130883d022a072c55689fb017711c405d414b802a2b8209fc199027d02ee0a5813d1232220c46c8607122a0afc43480bb1ab1096e12e823d04c200c4261814b03ca15a454681670a020f7c0cd825a84bb08f4130833504f61abc0f2856904ba066c0b3427b847a17d413081e5137209e60d78214847b20f411e88cd05960b3c1a481db157e097435785f504d208540d589b884bb00c4261814b0a0e140c1e2825b832a086a11ec1e503ce20f478981c9044a1da41a4421b9b96374c2658dc8832b180405c844882f7052c6e740a7985a1c0a018c031032a0b54053817b043608e4546817b032a0b3c165883d047a0d240ed82d500621cac5408214847b05ec053819505aa0b2c0188261047a13f439584e10ada07945488114847b05ec018819505aa029c10d8a8d047313ec1df84e2843705ec053819505aa0b3c1658031107a01ac10d834904c20454157823903862b1a11cca8702f5086e11c819502f6076c01882d50596086a11cc9c302f5086e1108225042a1cac789421584d215b40b3417b82f63b62109c68b0e9a1fea035c06b09c90836167883d056a25844f0417b814e06541678031107a05ec4568133051a080c0bf882b0ab207243768bfe82f7065416782cb107a084c10189ab041a09fc0bd8349045a2e62106c213135620bc20e8203032a0b3c165883d02fe08b41a481c9146a0832109c0a7032a0b5416782cb006220f40ce81c303fa0d2413f80d7030a2d6c0d28115162213942708a0d09fa170a058c27f016a0a1408e80b0833b20f44f640a7832a0b540188531014e135c59481950062146428d8517014e067476c420d81c22e420d6c57314dd067605c86010a660b3c165883d033a09841348349185e076c00a856f035a05a20cec0b90c0214cc16782cb107a04540f2819d055e0d240d6c221045e230a0cec1670ada15bc61740a7841a0794106819d04c2084c0d789b90a660834298883d032a0b540188aad08da06741308213057a06b414b81990a3a146c29a82cb0296155c2fa892f0e56208409e88b7112a246446c891b1092245409c86c5061e0854053419d832a0b540188519041a086c0cc85170a3a14cc2868531059e0b2c41e814b069208240ed81c9155a2a042368223033a09a411c8f0101d604f43958101116e2254441891910d22124470890305ce1b1403e832884370b3c165883d0466084c15789dd1501084e2b481e502cd066616782cb107a2afc1a4827f059e0b2c41e8abf0692066c13081990aaa1564125800702d50666165883d033108462fd828f0af21952106c0311db2146441e819505aa3aec27241fb947e2f544ed4195919a05240a581951b6d074e0138c5a832b073410081fd107a065c1a4827f041e28fc01888cd03f619d40ca872b041a09fc1078149049215640e98185057a0aec6ab8dc10326237c43a80bf1231083e2fa897483f7073410081fd107a065c1a4827f119a07ec2ff8249041b15ec5ad41fb829237120eac14903f622c445d88ed04260c0c0ea82c283f705240f041e99136224a0f0c6b31b85065e0f481ca81830524445891911be03046ab41938326182c30288dc832b13e45a0846e832723a433d891a827f098413f8196827b04f470d8e1d08aa35c209ec13d167635ca09ec45908a638a2093c83d14f1047614082b701c9037e24b84af070501fe05a813080d7138427d83c280c320f414681fd027d00c603588cd00d60184018807f059e0b2c41e828301bd040e0468e83012101fe16782cb00d600c441e807f01bf26bc4e1834880ff0b5403f88c901be0c34185811c81bf018415788a900fe232410682b110da04f415989230d8e0a5c11988db059600c403b814b03f6029c3ae89270ef609f4171888480ff01841578233048201ac0e1812680d73b640188203039a0184143827f107a0b2c1a4803116da080c1e786b91252232414685d70b9e241c49082311d0626aa030c07f145e01fc1e780610292052c03585fb039a381c167810280d70184035807f079e0924167810301bd04563008932820718b40a581491c121ae450440df91c601fc464830500d6236c14c8061006201dc0a4814b1c0e09ec2fd876f04961d8c05c81fb1c020824108820f0762))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d43a587490f7e1fac31e80510986026c16a86b317bd014621a8bce805f00bc0288b7680ef0b5404d4051822202d40288008805f05040a280b501ca09c4073847709620aac0888079067601dc4318bbf179e2f6c5ac8b93069e20a430387c1103600bc26184310c76062c04d844d08a6115432b824104662f5c6c48626822302d40048013028a0504073847705560da45e740798a16044410e800b002611dc59b8b47055601e45a5450b816a14e419f814702820ce42a08145055612c407384771cba01444318b3d100e0034285809b09c2073447a867b931209ba285c5390a820b542708369182a2d8c14283c907960f14611436997262f0c03cc453163901460a08145016a039407382ab028e152c2a082c7011a0ddc1be80790db2142c12081c300a2156c1b483ee8ceb11344cb466d8316054a305c1470286002c036429f8c160a7c604462593d2250c00e89788c17062c0c78bf68c0f0d3c2a284348bcb051c0a2803a80a3051c0a187dd1366255c0288a3a8b730f6c07b436786ce11222cdc0851da605ca2a9c5610ee1151600287c08a1714e42a08e7489cf00145fc44b18282051425842dd96e62cd416e8b6e89630a4407244a580c611063f582c2882b14e42a08331013607ec26f429d8042007c49c425d84ba0ec405c8bce84bb07940e783c9053a097404d81c3028e0504004800b011a218c16c8bb887a30d2c22c830884bb0a740e783c90252097416cc34b028e051414282d9071239dc096ca27008100be017812c877300bc74f43b3805e0eca1d5c02f0a890cce01789c0865300bc5ec4073805e01ca193c02f1d810c7e0178c3e863700bc6a240dd805e0372187c02f18790c360178e5a861300bc7594305805e251a181c02f0dbd0c060178e5e85ff00bc50a42fd805e25c217cc02f14b90ba60178326805b00bc01642e5805e0c02171c02f0e150b7e017879a85bb00bc38f42db805e1b5a16cc02f0da50b5e01786da858b00bc4b442c3805e39e2154c02f153d0a9e0178e54854300bc2a9429b805e1f8a002c02f0009097615083bf03ca09744aa82a7172d09762dc855b03ca0a7414d83c9028e05141548041005e0e2412e42a9867e0d0c2b981b8854f2ed45f9429b854216ec2dc829b077e026c0e187c70ab21f92151c6010f8d0a6e1e387c70a720a6c300806a853714e419882d51d5617fc34d829b049d0a861a8854b0a8239ca14ec1eb03ca0a7214fc191031e2f9214ec3510d050a6e32586be852f16540fd4285805e2aea13ec02f0dc509ee01787fc84bb04a455d425b8bf6092a11fcab10b360e6c68e814a847b17d458d4231897203fa0c9c19b04c2064c0b585550309084e22a8a7a841f147c24b41e9956219c20eac5791d8d074e134856d0fed04060cb81008353242402041a58af2278a0cec1850442061a0ccc2b70229065e25984b9088d064e0038a7f0309060611680b282ff158c3c8417b895a140c2a6417986320c4c196832b04de17d4127412f863603a4097417785ee1aba052c4a5003e161419980a482cb15a40b4415986220a520a4c56f02d104fe0ed81a902d104b63688ba0825717d413489a480bb15ec02e4127855a316c22083ce82371aa45bd869b0a3613e426f40fd93361acc10940c195aa063c37b81dc817717d412640b18ae6156a050c4f90a361532030c18b02ee054a018cddf1bae132c6ea402f907a00bc16a80c100620f441e789af1db2098409388f480630304017803109860b542ff86a1107a01840508249063a072c58481cc814300bc1e78061005e00c426182d50bfe1a8441e832103a50186030802f065a0cf449d4061818200bc2ff803109860b5434f86a1107a0524030820103fa0d2409f827f041e093c51f8249000e20d462d8b5b175e14c429985bb08de0dd46de8099876236e2030c3cf005f00c441e814901760594017807f00c2045451f82cf013205ec04c8061029200c405d802f00fe28fc16782cb022a059441e8180813315ec0b2406180c206740b2406182ca0a1c13f883d03fa0d241658149006202ec017807f13b605f440f84c3032a167c16b828f0d7205e40308dc503aa07a203fcdc51b7a132c6dd406182ca01fc0308287051a04b2030c16500fe02c4291883d014208040fe8099025a03a407e8559030a0aec1a482cb00c103f641e8bff049e0adc5f640a182ca01fc0588535005e028456688c301fa04b40958187045e15d42f640b182662ecc058812f059e02d41498559049d02864f58527176628ba03fc16516da27c40508527016220ac2ac83d102fe0b3c03f824a81630a1c14681308143080c41e88c3012210a411885ed0aea27da017c1650af60594106883d0062130c5bf823d01820d2413f80b101420f144f68ab300122d6c0c28361005e091c12581a5159e070c2ab85f50dc214ec35785be81830b2c0cb40a18062130c05881bd02ca08345bf83c5078e20f408d81cd039603042dd881f185a288c1088159178214cc237846d0bea028208dc031098602c40b283c5078e02ec41e8149048a156c0008ab307fa27e46dc40c18062130c0588165041a0f141e380bb107a07340e5811b0b76207c51180c10422064c0acc1590a6606643378ae5057a06120ccc5f51cda2f34124415996fe2acc25d8e6a81630594106803109860f141e380bb107a147c05380b1032a) (ReplayFast.packedGroup 6 0x7c085404b803e012a1b3c01f09b50d9600f83d68693007c4af4343803e11a2034c01f00d10cfe00f89608677007c56241ef803e07ba19cc01f135d0cc600f8a7c864b007c4f0430d803e277216ec01f15510b6600f89ec85af007c41d4027803e009a164c01f0e0d0b1e00f84d88557007c2d340f3803e03ca151c01f0de90a7e00f8f04852f007c3764253803e1b92122c01f0a99087600f83488423011c00241ed803e13e42aa854d0142146432a807706fe0acc2c9861883a3007c2aa83870a322e242238b87180106de2bd88190fe619640db85c70b12161c0c48389030a2acc0dcc27108ee018a0dbc6590af620643f9867f0c7211dc1388385030a0e2429f417387a60f0a0a3c01f07023b141e34145803e0f6c2b3836d07360e641cb898f171a153427e85bd0b8a08ac2124143802a05240a58563147a0dcc2d985a10b4a15c425b861b057219ba0a0c1ed045e052209bc34b06b6399c154411f81ce0446158810481fb007c05b800f073a12341c083850aaa15640388373068a1d5c20b845f1d3501de2bb864e80e315541bc837080cf15842b9839b06fe0efc1b840218ade296200fc071003e15bc010855b003e01c400a85ff0c020b1c1228008804301c400f833f028a051c403857b068615cc0df8110803f05140388147100e047c00f85470a720cfc1a18067092e00840db80fd026e01dc0b940218a72007c2a3811f00ce125c0a28071028e201c19f81410a960d0c4d5857b15662b7c53a81c1030a101401082c70556090476e40fd8a72007c2a38497028a01c40a38807067e0d0c1988295036e03f409bca75053e2d3459f818d168503f60b98141028a0e4a03bc077019e03344b9407782e605040a2897d0192274a033c077017218040388539067e0ce42a0806704de15ac76884650ab611241be87ed09c5019e0388601035a01dc05c8145028e201c08f801f067e05041a1833113b604541608271052a26ac2bd87c71a5a019c0f9800906d60d94224844712f6130c23b83f1026e153c08f8bdf01fa2f6a09bc863003e0b5c16e870917ba021203bc07700e2047c19f8339026e103c1378c0c826f151c19f80710c0206b4338801f06720cc42aa857b052e0a5434a81151cf609ba094c567160d04862bc8ec8823f047c2ca406d89960eea033c071002633e4033806c823f159c03840bf800e0d9a039c5650c8d01c65e181b900e20f8c5ac81730db22ddc598812906960f240a38141026e050c0a2800504fa1e4c39f8073167a0844020803b031200345dc8b9306ae0d6c0a982d9093e115c1708253017e2ef40e8896f126e048408f84130de501ce5c98bc300e20f24094807317a615cc1e88e6d17ad08460948bc300e20f2410e417f801a05fa094c1b902521ca40dcc0210a82152c03883ef028e050c4f785470a72138c1088195089a11d42b282a3177206e40388bc307920d6c3c587931ca21f9c59e8c05177d08465e48bc300e20f2419f833906860cc45ef8b9316a6132c41941b98a96150403883ef03722f0a094c3e300e101b60a3814300d9026e2b28b1680e3008404d8147028601c45ac409b813604a40228bc88253026c5e1812907962f22094c34b067e0ce41a1833102522f245ef8b530b5a132c27341298a7215042718195089a09ea04dc6d917860d2c04d85390a820cc45bb8bdf078a130c27086010d7a04a45df8e5902e609c413b8bdb0aee290a094c21105c62f6a04dcbc305820b1c1a581cb039e02e44ed82510c02026c094800911ca0c345dc42c7813614e42a084e0855714e42a0847a850b0b04171425d8be60d4a0dcc00b0372182a10ec38905090846245821080e307ac03841b984ba33e20b9c01f17510086010834306620f3c19283cf00420d0c198820702bf3aac62d82d50bfe344c0af828f0b6e2bd20afc24f04922dac0af883482cb15cc770415b8ace156a046c1e502c9008619f814702820d0c0a289ab011a0b1c0b9802106f224fa01cc3db0f11008601080330bfa05040b9808d058e051c4d58547067e0d0c0a288070072001c00681b900820ddc2b28c2e807305cc0468147028226ac19f8343028a00e40dc815b18b505ce2b984c50ae6151c0468bfb003e14e44cf8496811b02342b981618bfe3b82046c147028226ac5df8147028226ac59e86d9011a05840b986d9028e05044d5801f0a8e14e42a082d5082a026c2bb84df0172122c7408ace82e70a7c0f9821d185205cc5b2421d843a3b9c5ae421d843a3b9c5f7421d83e605ce0b9874b069a011413e41618a960d0c2f6833f037e051c0a189ef0a9615040f285690b8205a400a83ee822300542b78e9c80a317fc16a824e805f0b5451f402180ee14e42a086d909bd007e05a8145003e0a4452d401f9cba008400f8051005e0b543f78271016a23d41288c5b079e073c0b081f312b62cfa017c2d5016a23d40178389067e0ce42f2800d00f319ec1e7405180a205140a080b501cd014623b8bdb0282051405a80e504e201440a08145016a03941388021003e00bc1c4814702ea3a24727818903e601044d640518e921fac5078bde80430cec5df401f86762efc0178547028e15040a282ab179e01440c4801f0042062c5dc8b9300f22f0c2368453127901e601783890a8e15040a582c901b501460178389016a05040a284f701ce03945ed847704e2)) (q (ReplayFast.packedGroup 6 0x297c23b865703aa3772083c259000e1c6c3f38005018a281c0218107039e142465c47fb83e60b623f7c0b500021fbc6c78e8b0ff618923f7c0011b8d1f866a680010fc2371a3f2c0b91bad1f863f780010c4a06343f287e11cf91fee0c680011cfa1f7422a814f04b234a439f8761019a208a3fccd271d511fbe0008e8a8fcb00045a48dd48fc7000468547e18b560d3416287e7029e1f760008d5a8cff16242e3867e8c4b15740008dd8853b011c13e401b8c4a0a744a7801b13091eb626882448c53188c31484b717991e7632c881d00c5061e0c3824e8f2b3ba4075476389fe27ea2d3c5a506ba169a26dc4f9165a136a376c19f03091b962bd800f16ce0e7437686e507051bb64b18a968a9b02dc2a641ed8aae07b208dc11b05a51b5e2af8b60820318040804413816a1bb20a3c3ff028d029620980a481eb03d440a42c9816e0b2208ec0b50239017e2b7805e8bdf17bc36b461b88ca186a02ec00d00b91c0e2b38ab8828300540a043dd80260f7211cc519047104fe006813e8d5f17e4381466f89f619ba2f3c0b70d5d169625a85a4860713f467b41f1869a0c0a02fc77907da07c402f85990b8100d621380351d6d167e58581b081eb00542b780f50b3e1712046c015011a28f2168c5ff05a233ea2a2c34f0a89106600383a78ae60e9a208c093011e10443b18bac882310645d84223844629921c8c4110b06179c3ca83908f37295c2e2470b88521c2a043c08715e51d8e211837086430b1c3dd431586420c4c34d41338a3a0c5409946bf8d3e146c34d429f882e19bc14f86f08c43243435f42d38ec6316c2f885650d52188415c82d28f2314ec2a183ee85eb08ac2f642d385ea077c10e82d30d36073419080268f1b13ec28b824481bb0d3c06e477f8a3213541fb82448eeb15dc245837e8eb7306414785790eb51dce01781271819098e1318267043916e61ed85671dfa16e2178c0070dca0e12025c5770bf2122c2ad804b17a2151c26882f08a8f122c1fe85770a8e0e12366c7410f7e2c3a360c6cd13521b0450346f382e62e344c786f3028900462b480108ee30f2c46a473184e21cc2046c08d0b322b0225fc04507960b7a0d8c57b0305050e0d883a902850e9e1cd83a6857f12fc15f86708edf1d6c12542e5808a0b923b6c25914be063468f880e8ed70fec3b4c39707011d961e982448ec717c42b28e908ec306343c2475f896e2b9c5e6824a8ebb146428e80928e6f0d3c15446f18be2307a247c6f1092a15dc2fc8703091e02dc357834509b21cda3adc187147d1d562328eee82e70fdc0b94753931e0d0c1fc87ec8ca3194c328831718ad061e0ce818716b6052a3a8c4870e9f118c12246858d0a297a366c45504b21b3229fc5770a7d106620c8427011d1d161fc83c2874f15841c28383074e1584372420f870a083c1c14737965a2b3c5c480b705920d1459184d106f11cd627c82448117149c0458c42817f15ac23285f306da02fc1b94089883a0222398c251138d1ca61d88c7c8e431c8440d471f8af22ada388c51709c5075614781d48e17108c2e04169835605a20c9c27f03251c1e2ff86428e07001c2bb848b08961bde22386f5870e2e2428c86f389f20de2376c577092a0a4432987e114b51bae2d482a08cdf146420b8244897712ec33746e58a3e103a371c561001e2fec5478723158612b4280851f074e091236fc39b0ae6122c1c246db8ac63b8a186c31102da05ac157830c8db312dc39b46d78ae226422a2c5450861066624983fd0701040608084b9188a0662321c2d509cf0934273824e8b0f001c2c345918566190c2c88a0a8113022462046d5883a0912369c6591cc20a6a368c3f30b560f2c73844e7855a073427381ca846f08cc11b8af48d8f2d1401146bd8852108c2e146bb871e06440a9860996e216320b1cad502261d2c30481628d5f12340e846a18c221a163e482a88d07122c2468daa8cf7015451c4665839e14ac71141d18aae07442254323870e2e2414f40a7837a029c0ca4297848e0a5c0e5431d851a28ba098c32302610b4616886a1063a093a323c723073a2c02313c5190809186e2b585f315951866231860706ee182e1b7836d000e155c2244607888611142ab8a1a8bcb1584746895d057a29cc53a42f385e6087200fc01f04790c26022830888d70b4c10e42eb85d611aa2ccc22f0b3210922dbc2a50cc9169e20186ea8a532eac14a4135862a04d2098c5290261169628085a1883e09122c9c4bf057e19ba0a5c2ed062608720a4c0150af6060c0c2814b02920c6420a45878fda159c5c682a30b7115361eb8b7f091a0ff42228c2d06f1152e36a82c28a8f12ec20c82448a8319ac29fc491070d14e60aa874506b104be09781328a1737946f684cb1bf513de3e287ac89cf0c6401344df8a321baa26dc57b15be2e2428c824489b3146427c845f048a0a8c545411181ce03ac25c8110859315cc785848d0592115a258c51d0a4606f208cc5a90231127e1b58008834706840d1821c874f105c1d3837088d3147c1b88417081d115e2238ba7089510d6127824b161a0bb410e412b831e2c5200fc01f0255105600f881e881f007c531417b803e05ea053c01f014d0f5e00f8eca824f007c09340a1803e02821ddc01f1d890e4e00f8e8e86f3007c5e04243803e090a1b5c01f14f10da600f8eba8217) (ReplayFast.packedGroup 6 0x159c66181a91996327c31b845519522a0c0d141a98aaa114436681a38cb200042ab880d10321844128825904963274138863700c611f464c416381be159c4188555106a058c66e8ca7029e1b3439f41638ace15540d181630c6e159c6658c9f08aa1db20d1c1a3195211f42da8c9e834715540b1c6cd0002155c2aa873f0fe620640a984ef0f3905562e5858a81bf05544188cd90aa233b40b182d119da155406f81a3070a11dc0d48cad184e333c1da819d0e7209c44098062835318dc1578cce834733b432c83890b1a1fd43f383b481bf33b432c8555031a333c0ce827101be20440318477070a0e24651845904b21b3c4ec40df8312063466781b10aaa067413886371cce037c1c283890371037e7338ced0696155423b84a501be125c107851f07120d5c1e483c10b56338206fc533096612bc0d480de82c733b42aa82af199e18dc0ce827102c60e14107838308ee12cc03188111cee07ec62883b50312068a1dac14f194507ee3c18e77071e06445f88b1482c733b40b182af199e18dc56c82af199e19640fd82d198a206445aa8ca283f715541c385190712067413f82870afa00042ab83a3048a19bc27e81fb031206c44bf85c3082a087c12682ef04390abe0c682af02a61cf43eb873b19450abe12c8ca283f716343f98741037327646514163898633b432c85550a7a150c0dc8637199e058c628839f0706042c1fb8c9705fe33820b1c38f02c61aea0dcc5430a6a155424b8b8882ab20c441e8155198600042ab84490aaa06e40c48191031a07ec1578271033a32da157c487090211dc2b282d1048a0b1c26882ae85a3179c62580758aaa0e7c1c1841d00820ac403a41fb8ace32e20dcc831107a055466180010aae112423b85670aca06e426984d103f60abc4038cd719be0d342d684a4855f0d2c65d8cc50b5a129466041fb8bce1554138819d196e09dc7328cb3195616b40d041b9906220f466184770bce159c2b280010aae06e40fd82710496094415782d119960d2c0a987391cee1f54409867f05510b4641880010aae09c412582510bce09dc732815303421ce472887d5021a172c2c442af995e09dc66841fb837220f42438481048a20c40aa8cc30002155c22484770bce15940fd8807195e33445ba880b1cfe1d2c3a18251039e1d0473b8783022a09341888303052a1af415882af05a20d5c1e4882e85a3201c1c4838f00821ff20fdc0631022206c73b8ebf029e05d464e41b9907a121c24082451062055466180010aae11242aa819d03f619bc1fb841b106a06e44088e770f921594000855709c608dc12683030fbd07ee4188cc30aca25ec1c48cc10cb206e43f8858c83430d2c15482c51cee3afc0a9817504a209c408a4155906215f42b2883d0902121c2f385670002155c22688051066055466e8cef069630443ab85030202329c12c81a119a606340a7809d186a39dc0538ce7076a0aa20d0c56519de09642b38cdd0aaa067414381a107121a0429c8189039e167c2e141a18aaa0e0c0d081a3835206c20d0c5570aaa06840d1880317290556419883d0bce113423b8567106220d40aa8ca9184e332c0dc88110f92208c52f41558cb211342aa884f02aa0e0c1c483590f161e3c3ea87d70b1a297c0c68af882ab11dc24385e7100a213c1a5844d0ace15940a680010aae15541bb8c110eae140c08081fb10923b3c1688155022a09c403184a51022340461d8c2715f105562b2857d029a155412882ed14be09bc407833d0fce2c445088154909315940a680010aae2124138824b05da09bc19e82b513460102424c84900c5213e22681b91093204461d8259193520ee2d682c4906b15946604833889a20f423b85e70ace15944188833031a20d441d8807195e314c5db8b74907720c46138e6502563122419c44d0bce159c418883319ba32c462a8a47194d20ce2f3844d0aca20c441988310ace20ec0dc881910221d043e48a5f04b2327c4db8c46907720ec665483d8002074241dca37189920d666e8cef18aa0e3c0b18d029067201c6578c53148e329240fc3f7103d07ee0008557049a093c0fd82ad065609ba1aac29106a91516228847d0a891fbe16a87ee9063157465f482f8002155c0a981510b1609440e785e1049a0c0c2e1482b88ee19d2411c259193d207e1ea83c2903b0b2c36e821c8fc7280c76a8062853b0d3414e479780021f8a1aac00114b61e5c1aa480b831a09dc3c248078aca159c66d47fd8aca314a3f7c5570002139a3f2c6cd05411f8e24581d0887709c421d81528fc31cfc3a58c048c6f0a343f0460f88fa18da11bc2510c1e08da3f0c0010aae15540c3c187049506e60008555033a06e40e842f386260bca31ac2af056a045215bc4230159058e000855704a218d40b14103865e040a158c0010aae0ac415b824a88831554147819c886b19642208638833b06740008557086a2d6c1254069800201a23eec40104891c6e1cc84810709142616a85088c272d9c23b8612820708b408146258b5a0c02309c45504b22a842da87b703121c546b586a48b6b053c50f8aa085770aec5af421184220c7a284c5570c263a82000c567000110c61a680470b690756287852f075d041e0a581ca800300043f280011cfa1f7400087e10fc61fbc312834f08aa3a2c12c81d5000a041c0238dd483ab1f0440784310c22))) (q (q (ReplayFast.packedGroup 6 0x12b439180f700360db41cd8397003a1234243848b048a01242f986ab0bc501262748d1b06da0d341a5834f1dd601246c08d831afe196448588fd122e21cc20484a3079a13dc22e404986da3bac68d837500260e24416834d0092015c02a834d0322390c6d3825901de21ac43988610c0a0bdc43b4057869a322c6448c870cb2245c43980bd111213fc0ca4049869a012463b8c8b1912015c6434049869a012402ace131c22367c70a865901de21ca024c34d009201546d48da700af172c0a74055869a03bc515886510ba1be40c08739107e05440a7805519c901261a686831c8a30cc515401d8ace006c1b6839b071220b43918645069a0d3c6428e3b1afa383c0c8801d1c7a053c39c86f90faa28ac2c68da50cb2125471f401d8c8a0d3c1a685670e46321400d836d073638ec4168e0f03220dd40098ce1072e0b4c720801d0a2e137427f8c2b1c7e3abc3598901116622340c0805310b100766158645069e0d3400d82d31c82159c3918c8506da0e6c71d882d1c1e06446128c2101ee0d2c71f8eaf0d66240448788b312562474204803709da143c43c83cd094614ba00dc5670e461914256834d069e006c1b8837b072e0eec3a88c85003a0d0c6be852109261bc46d282311c8203bc43788790cf2185443b401d803a01242b3801b06e20e5c1dd839b06f603dc322834d069e11dc71e805700be18fc581405f869a0d3c1cd8e3b0ace1c8c6428c25184201241c4844d0696249448588fd09da143c20483af0f561ccc02f8e0f032216343f984ab01e235f202bc56700360dc41cd834d069e191471d8723190a30946108397077603dc256834b0cba196471f84950922369412284e91afa08c4077886710ca21bc20481d4803b159c00d8371072e0eec1cd837b01ee1c8c32284ad069a0d3c00e823f00ae091427484630a0a35f46708c851c7638f403286591c7e125455b8da5046203d40778b9110b615444324065869a0d2c1a78925121623f42878409079a1f2c3d44057869a0d2c1a7850d09221484281848719c2321471d8e3d0cb2249449a890b11fa13b420485d7079a23443d48bad0f66215404b83f4803b159c00d8371072e0e6c1bd838901ee1c8c32284ad069a0d3c2a7867d0922140c243854119c2383c6428e3b1c7a064432c858d11fa07d43fa81810fce19ec42a401b889a03dc2b387230c8a12b41a6800700260d8c00a8aff070625ec2ac857703760244246848708c610dc2328b85048a19ac032801b003a025402b81f31bc6024c42188450b0a2152049c70b045202ac0498ea7039902561a5884110fa216c4408429094e0e444434057869a378c6dd8dc9031a14ac02b88a4803b32846648ce3199a339c3b68ce4803712b457f83830aee19ac24382450ab212345c2897b0376025421585eb17d625341758095069a029400d805311de219400e8c688037313c64a8ccd03f2006a032c0650f35029643e8881111221ec43f821900f60292175c20706320c4c51f409183760d341a78ce11c1e38ec711818d114a228c3af88af0afe22ac3ec88430d02015476f809081ef159c1bb80f70ef20db433f841b0b721074203853d06fa0d341a583fb108e210427a83cd0f6220dc175469781de20fa175c4ad05d61a5c23743fb8ace0ddc3bc836d0cfe0fec1be87230c8a1a0434bc4390ab51a061a6834f19c2321404b8d3a85d7180c175861510ad19fe2b3837706da147c32284ad0cfb091423185888c8b05140b983bb171918f630c82448c131a5c1b645cb8cb21822068c0d10e4218ea2dcc06514ae170a2a8c053107d0bde17b8375105a001c1378601032a0ab4181824e895b154425684af0ace0db41ed84810b130d341a78de0826b04d40e64551890214261a7834b1bad140e2438e3e89df11f412c845514d62a8226dc1e51029134e00a849e89770d142468559070d112e2bd844709b6112a168c57317120b441c244b38af22f8424584db088d125e38e89fe882b140423642ed849e0bb412543df89ae1eb21eac3df07aa09121d0c27707422a121dac27716ea0e86599863c86af010c64d435588b204da0b4c16904390b461d08244856b0f6c2dc8b8d06ea3be43a9846e8563191415984bb07090abe167821c84ab02d4383420581720d9a0dcc34f069a38ba083cc2d096a0912013c1ff040a009c08341a9805220820d1c0471921037e0c681a0819307f4165821c818711443658a0280eb15542ab88ff196a01d441a408783e61b7203ac567197220c42be856501be0d540d180750f2e32b203ac83101be068c2b385650372063415782550f2e0ed43cb8483037206a40c680c70afa053400085570aaa1ce439f8e510e32277c138824f04960bb41288d1d0ca6328c238826f08b22764061833d05620ad41c480c900ea0e0c020808713a10abe0b187f5035206341a5838f136e162c5f882c50e7239442e5810c84ab068c0dc818d0aca15f400085570aaa31442458997055e1ce472889df04e2092c36c8254855f053c62341638fce3afc0b141b988821e5c66741a98f161e4c72887e702c5068e1a584410aaa1b3439f874b101a0a840b18af908a230ec5a887b71d4219f42848cd482c700042ab818d0876277a06fc5651062155406f8163031a068c4038cef19a218dc0ce8caf04e211f47348b9b163a1ee42c28a12834720c40b1818d01be) (ReplayFast.packedGroup 6 0x2941b740878ff601ec02c801b037e021c569813a810702140414067837e021c16b83c500ce06ea09dc1bb00f604ce02c808c810f005453a81ba80fb01ec03e808681eb15cc370408785ee021c20d807b07d617b2043c22b027501f61cd8087084901ee03d805905460f0c0f9834b069e0b64589804b00f901ee15181f300b20d2c1a782d9162604cc03d86b301ea1e2403ec07d1a6901ee02c82a3162601ea099cd3703f2387a03dc2a303e61b7402c83c301c2268c0e683c502661a34512834b1202227c42c807b1926014c5a7888c8547006c1a5834d03e60a8c70c81f91a660d341a5834f1c5e06f44cb877309f21d7427142a386960d341a78e2f053f180405c844a845f02dc75e4227896a12bc4cb4217800e00041b841d587321c8c5bc8555165906fe391855516cd047e02c83c481ef01641e140ed8aee17e4191864e81d7264c0428eeb0ce615dc35785f905660dd432a84630645036e05b81110a4e147425d40d180362acc0dd40a58ea20c8422b837e810b117c1cc8065170e0db2041c17301a20f7c1fe863c80b7047c075405980b20fac1bb405987d2006c1a680f7069e02941dd8d3b06ee01640078b67073a15542bd857706e60e0458f8e231c7e07e402d8e4f150a09c46d280b50725016e07b834d069e0eec00d805906ee0e741c083e916ce029420285250a6615ec7118d3b03f2189c1f88555001e0dcc22685771c7e2c7c2ac8e3b0e861d1c3e48a551336390414f86990c1a38f202cc37707da0d3407b834f0776321471d801b06ee029415b868100b6062402c85e1045e16cc041838915660f340dd40838b161c04011405b81ee0d341a783bb01da0dda02cc0a5056e006c1dd80f70d0221341bb80db06ba212c24d836106be0e24429834d069e33846428e3b1a76309461083c90696000c0c4802300b61bec37f82170e0a1c243f980590b1a13c417381bf15be0fc41518083010a2144288830b099e1f443e687870f8a197c22d41bf83120eec07b834d069e0e2464280a50d02008c37f874b00060f24670805b039e302c71140db814a0adc1dd80f70d02214c1a6834f1c76006c1bb8ab3108a07542c1884303760af42b7801501b606fc573822702d903b6076884287d30f941bb43bb80360eea1eccdab1b4e19646d443bb87b2105c07b83ba87b30e041f4837687830334065889086ef0ddc20b801b01ee0d2c1a6834f1c5e0eee05283918c4e06f21bbc0f7069a0d2c1a78e2f01720d2c07b834d00360e1c2b9855907020ddc1a78e2f0782111c1f7898b1d690dde00d8376814b006c1dd80a508060e441a6834b01ee0f641dd8ab3070a38642bb85731c6a38c44cb80a5069a0d2c07b83d908060eec20b844d0a020fbc1228461096e12e46bd8e330a9219643b68c8310e6382c07789b1016e36821f5c01b14e90f6600d83bb07b20fa61ae899687b3029400d83bb07b2117c33781bc87b3019422284470cde156438d43cd964e20521ddc0f70b11029607b834d06960d3c1dd81b9152a38ec17b8389073a006c6428adf070e388c2bb818f1c7e0f346d28b75014a1d2a1e6c3bb01ee0d2c0dc82f706c239721e0c4fb0a0211121dfc0ef10b90eee07b80b90036265c1c089f31316169a1dac5d70ba224c21d7c6010172139a1bbc41f070103de07b801b070203dc1e3801b06ee135c1c8c5a5132d0dde1a583db00ad0bde00d838083eb0d3c6d78d43191a33a40fa8d8685d7117c1ef423f83b21474208423188ca17cc221422990e221e42e7885e843315dc2fc854717a107d604b869683ab214c422857f10a903de1ed80f68303025c0c5859a829324d446885cf125903de1df801b037a142207acd3903e607e416c8e2081e3394454240ed8322063c70781491c4500762408487003a03442438481003a0fdc1bb875107be182a068c17307be0f02034c0691d0102fe106821c817b15ac2f985e30a0e13f430d4013802615ac2328ad1016616841b940b388c60faa052c6ff145635f204fc34b0372004c0078680812b00040044093812624b447b8583115d024e04988a30afe22aa049c5850b0223ca048c39706da105c54b407d83f2386a032c00700020dca02fc39b017d01565f580b3175a0cbc5ab401d87b21d9200dc4ad003a015400d850880af0d3c6eb4055890e0f54024c3c3078a0fdc1ef403f8ae6267a00ec01b06960d346ea401b895a0d341a784770c8a006c1f483ed07ca1e34122850d0922147c29085230a06121c2498ce11b4a007471e803f07360e744f98e3b1dd6321432c890b124a24d444c8049122e175c27588d1099a2eb43e788550f6a027c03e83f4807f0d3c1a6897b1c4609dc57f8e3b0cb2309c60980d11c1e06240c780ed002a00fc642401d869a0d3c256801b07ca0fa412284870c8a124c6d284910a06148428f878d08ee1bc4720801d12f6388c13b8aff1c761acc47c88e7076a2f342c28934803b0d341a784ad00360f941f48245090e19142498da50922140c1f6856706f60e6c1ce89f3190a007478f84ad00360f941f48245090e0d341a78645073638ec24885030f1a147c29086f11c820dec2498da5073a321400e80490cb60fb44f98603184a3084286834b0b5e1acc487892b123a24c4275840b0f86116a024c6b3126900761a6834f1c760e2432b8a0b179a0af40c28e2304ee044a00dc6450ace)) (q (ReplayFast.packedGroup 6 0x2e4300848d0dee0d1201fcde10c0200fc0d68dd4807f37843d780851b9215cc04d829f0c0212cc00182711bce11dc199803f1bd1026e300876e810b02146dd8de10c02027a042cde10c020b246c8816f06a202146f3848b17f6026c63440858c020b240b780850ae639b46f2409f8ac602c204dcd5d1b9237546f0809b0e2e027c0608de3132e06f42b986f4813f09c44cb8115089a2bda04dcdc903161d2439e86fd16ea053c0ee8de71bca1df46f1409389fa138a043c115061a276a042cdc91b22357413b845904b21db473187851bc63a5c63481890ae62fec1d284770b46195c30885dd0c7501de2af80b080e3000c312405b891a02dc222403b934e00ea02cc0030f31015e240810a8093149435b4035800610ca017c12f01cd006e1808003806a02e402b81cf069a0d2c0248003006a01dc02c854f00b615542ac857b0aee15cc70c8e351c6200bc72787430e8e1f2452a80710bb61acc71b801b088e113404d85c50c1a38ca038c55500ae073c02c806f8bc2170202dc035003600f61c383851712265c0de82270079015e1a6834b0092000c01a80571c32006c14f405780ee00bc01a8057117a22d40e18a3e80af00d43b9834b000601241a68e37006a006c0de89970172180403b802f1c9e1d1c52a854f08ae2f1428d8387070214fc2b985911c6a38c435988d70bb60d2402b402f869a0d2c0248003006a00bc245848d1c6a09dc6d0402f84e20d341a58049000600d402d8e3504ee36841178997005e06f42588bc480b709c402480350aee17e432a8997005e06f428d8bc4807b146439a4003806a012402c8085013e00f400186df09161abc247899300de0e5c3ba821706de016c3398ae70566096a037c035000617e42458059010a01bc0008be103da111a037c03500061abc24586df00b202141ba837101d601ba001c01b010e1da402c808d00b200d404f8049007a000c04280ff14ea264c335808715be02ac03880930172265c1b1800880af015c2e6890b0b02229a02bc057116502ae02c8035132617b41978337067a050414a826f0229021e01a8059010e14f430c84fd003629d441e80ab05ea1712055c059006a006c042808708c620f41ba836d0a7a0a8a043c01b00b200d40438085021601240018a750cd60e4402dc05914ea00d40428049013e00f407f8397083628f4559809300e1000e02c8049006a027c01e808500ee0d34001848d00b629d44c9866b014a0fc429380ab048a042c129841b171228f45598093104e321c69e8e2519c6060470840ab806a12342318996814b02dc2468f0b070212ec2ac83970a3a1d3c223405b891a02dc02d409f8266016400d8a75037e06ec14f803480df118c0764035814a01bc0558599006a027a055c05900920d2c0dc801b14ea06fc51e80d0813f012402c834b0372006c0df80a50156027c5208680815701241a6834f00b20d2c0dc806f003629d471d81bf190a06242b3808d0b82383c06881cf07121b1c51c406f814a0d2c02481b9069a0d3c03b80590196321400d8567011a29d47078e3b0322228403785c1043e07ac34080ab108501be1a68049069e032c6428059069606e400d8a751c7602347078191014a1c3c2cf884300de388a065c0a5069601240dc80590c8e06fc0ea8123163e147c36a406f813e1a04024807700b20d341a7806f039e078c2958e0e814b01241a581b907d601241a581b900361dac370834b009206e41a6834f00ee016471d8567158219dc2e086651c1d022675f8c0480930164589804880cf15ec37940578b0224d2024c05700ce012402c83c3078a0ff42708c2d0289019e033814500af0d2c024805680cf016400d834f069601241e183c5185a0fdc1fe877f020e12dc25c80a517660b441bc86e10aaa375c559804900b206fc1ee821700ce0224088809303e90296024801b00b20f0c61683f707fa01dc08388bf078a1dfc25b88d1069e0b441bc8deb00ee15fc2c288cf0b1e2282050c5c5014a170a024c05916261e2402c83c5019603dc08f8059009202842308303039503de08f8059078a01240e684610605032e03b813b069e0164041811f11a603dc1fb83fd0292231c46084f30d8a06f407184d107be223c10c8107093212dc25c81390a261adc45f88d110be032c46b414980ee0d2c24584370d6e232c46b86791bbd04ee02c83c3023e01641e280a1087a170c0b2897e823f01641e1811f07ee0f7c2408996819718bc065840d08fd03ce20d87ec814b15744bf40a183860eba043c56b08ca264c079836c80fb159c3818b8d0276170203dc3f90fb901de03d81f300b2028403b814502e603dc1e281cd07fa0d0c1814077814201dc02c807b003606fc03e808712ba07cc0d8834d069e38ec7118c85031e22ac2e885cf039a229c45983170d22288a050c07b0ace01f402c85bc80ef01ec2b3807d00b216f400d81bd00b201ec00d81bf010a159c03e80a5072e0a8c1ba8463048a036c07f808712ba03ac4c9808303e606c41a682c7087a1364050851d0e560c0c0bb83b5029201dc114832b066a14a448283c107b10a8e4c98567000e0d8c1908607045717042de813b85f61caa052c05900f6006c4c9856703e601f410b836d1dca16f43dd8303039901c61a68e251afe38446438da703160efa01ec085001e1c8c323839d007a01c42ab8001083a) (ReplayFast.packedGroup 6 0x11341f0815280df36ec061806f1bca000c16287e7010d01be6dd80c30aca024c6f4806f18d2000c0098de707621acc06282c3058a1d343f3815304a203562fa80bb049618a416086a30d1101be6dd8de70186000c0498de90aca1bac16282a90e821f9c3c18151039e03541c78a670b160f2403740d58006007c6f1857500260b143f38153054e295416187eb012637a437586ff0d66180c06a8271066618e423b84790b6e0e1c559882507e20e2437785d90a5a008a06ac00300260b143f3815304a20ec44e340c38006004c6f380c31bca007c16182a91d2a399c2bd8b0e8187024c6f480c318d2000c00f86b305860a9c3f58a55018a378c0c481b116d607cc1388712818b000c00f81a704e20ccc23b8bfa8187024c6f48189003e06446f185750006007c1538a55018611dc0c18959070d030e001801f066609c45b540939a26007e049801f0aee1672049c0c50126379c00f8dc90026030c6c8847d04ee35740a18de301aa084c6f240d58ade003c134895314d206240f48b7503a61d2c2268a82818b36ec0098de71b9203146f1818d0186364423e8277184e030407f8de48187030c04940c581261b8c00f40c3803e003c72e40938126134c00f40939b9231a46f380131b76062c6ae809d016237946e4818b165e03fc00180928163115412c814f0b6a1e1439e86331715027623e827713fe2c145ba409381820b1413887e71c96271a026c33f059e207200fcdc90162007c02685fb0aee23fa026cdbb1baa024c0268de4812715dc00984511aba1b3439f880d029e096472b86110312378c32b83a5012501360018dd500260ec4216804d04e20a2c6ae8453013a378c4ef87ff0e961d0413e835b009e030a04ec4830aee199c2af83a50dae168c0d98262809b000c2fd80130762096c1288d5d08a601dc6f1818d1cae027439f8719018a30d402680c38012002c65d401f8162007c0098dd5001a0ec4004401f803e37946f38dbb0186004c6ea8dbb1bc6372422880ec8187007c6ea8de501622fec1d2857308ee35742be801304b216d406181891d2e202200fc0b1002637541d880d51b76003400f40d59baa37243de8de3031a035407f80c081ab000c00983b104e2271c1288e571cee03fc15440c180061272058c0f71baa31a46e480130bf603046f28451016236ec06a8271183a027c6f140d5800631a4009845101aa378c1c7818f136e03ac3c587410faa055415040d58ae2004c6ae83b104b6094422885fb18d2104c6c881f70e2e1c543c787b7161d02c600984510bf603541388c1d1bc63a5c05840d5802611442fd83b104b60944336873f0e7a1efc3eb85770c22195c06a8652818303dc63480131baa0ec46e4842d021609a411e894504e236446ae80c11bc6350436b410b8c0618b46348dc9002636ec0858271052236443be8de3071e30743ff8c170ec2044c22782e1054a19843b3825e821731a46dd85fb00260ec412d82511aba114c68180771bc503de6348dc901ee379a083c4531ab903de6ea80f71b76004c0838de508a204ac0858de2822317fc6ba410b8ae6375404f85ff1aea000c3f28012820f03dc6dd8013076208f41388d5d08a630746f181070502364423e84971735041e00983b104d202ec11e8311020e085417781db0439041e0d581e7043903de001818b01ee379408385ff021605d47288d750535042e08385ff1bd215640098bc7179635d4001845103160a841548799006a1efc73b8389071a0e2c549866d070a082c12b8477085e131c2648272820f062c0098451162a3a5c0c5801308a22c540588de281ef004c1d880f701ff17d4009842d1aea0b5408d40f78006062c14d82a91ca239dc0ba87310cd9034630080ab84d226e2049ce970b4502362f985e308920b4c0494087829e3572031c60114dd00fe00186a080273784009829f002615ec0558dd5007e378c6f08477091602446f280031bce15ec05c809b04e2018a009c0ab1baa00fc6f18de11b92004c06885550aee379c6ae80f71bca03fc6dd8003002a02e44cb8087089a117c12886851aea0c841f2808c81ff19d43b640f79bc202ac6ea803f1b92004c3d78ed081a337246f080ab1baa00fc009803c819708c44c9871b0cde0e1a009cde308ee1204243848d091636446f380d10aaa0dec1be80131bca032c6098dbb031e005451e8c690076108c20740138006379c6c8827708ca02f4009836d048a32ec2118e5917d63432068c48b1bce12346c884771bc602446f280cb182636ec0c7856f18d2156c21c8a988123122c24384810ad6119405e8091048902ae6f080f7053e03dc055803f1bc2000c2458de708ee15ec6f180b9013609c4068857b16d103de055803f1bc637846e480f7007a15dc6f380ff1bca265c226812b18d2003457840ff807a15dc2ac85550006379c05c8997037a09a43af84c313b6188c160869505c637a207bc0ab1bc211dc246848b0006379c6e48d9104ee0ccc5288de881d726dc527843e80af015c1c140ab9bc236ec01f8de3015615ec6e4818d01d503b63b68d5c81d706843b98d748157000c6f080b90c0236ec01f8de301560a7c25984770136379c138825d01a33794031c4a500c620443e48de71aea08dc60640ab9bc202146c880b90c0200fc6f18dc90ab602ac6f281d1019711dc2458c271bcd02ae12e8de0810b)))) (q (q (q (ReplayFast.packedGroup 6 0x6440a78d588067007c03a80130066372c13a8dd300060e6c2d682c31d2a04a2019c01f00ea00cc2b08dd3002616b41cd800300260a84180829d008a342465b80b300ad00ce0198074803f000c009812b003e37f42d68dc300ea03dc6fc803f1bea06340aa403f802616b401f8def00c6132c0c587f91ac900fe0018d6504b2022463883a9151e1134162803f0fce195c2a98152811302e4300813a80c731c4547844d17d1007e001817d0112004c03a812b00c603dc00f81810b5a20ec16187e71d2a02c40d6418198e637ec3098d6681630e74094401f800605f4044801300ea04ac031842d09ca03dc00c818b037602c42d6883b09960b0c00f87e71d2a09c413b8153033a094405a824702520b04775854b0c6228a2044c06302fa04ac03a801303021b8c0448c6f18e616b4265830518b90226001819f10761f9c044419f831602c66fd80b11acd018e001817d00ea04ac0318181002605d46f88deb1bda20ec0c6819e835b31b46378d2b18b906766ca8d971a56354a0c0c0f700e902f605c80bc80c7000c0c080130b5a1b8c0ce806318d637b40c5883b033f1f9c0a78d5e833b106437185f500be04ec635405f87361584232805f152a08e41b6418180c637c20bec12b00ea004c6e2817d099616b407b8dc1060a355a0bec0751b7a05d6300815a817b11947688755017a1c420aac2c50fce053c6b24149801e2d9c1ce84690705050e09d8c6c812b003c5b3839d07060254234413b80060b143f3818b0876007a099c00317f904ae03a80e58bfe056a065c5fd02b5024604880ca806715840194075802603a403a8ddd1bbe36e46e380e50256376400185ad031a0b0c74a812907121b4c3158dda8257000c6ef84cb1bba16b439b883b058639dc75f8e95026604ac63341338006062c00f815316ea09c41288ea5050a091a072c00300ea371c0748ddf002616b46dc8dd701ca37640c6883b024303043f382711c960452072c96b1bad01d6009807501ca000c0748075085a004c0908dd3043616b41618e9513423562097cd670247114c0624121824203a403a8013024604bc00185ad09960b0c74a89a10e6e399c094838902e218ac6b1412982520e12097c12f0c5637ea097cdf708a21db46b341238246000c00984cb0b5a0b0c74a89a10256317441d8ebf0b5a1cdc73b8c0482572fec094c4770475048e0098d8d00060b143f3829b1ca2004c77085f51bf6114425083270796366c6628c07180a31ca090c0e900ea10b4009811b80fe000c6e285ad05863a544d08d56810b16b418d407581d201d46e18def002637f42d68dd112d6037c6fa407581d2004c03a8dd31b9602146e68db70b5a02e430080030552156c0858565196e373c4c581fb18c9021603a896b1b9501d60748013023609c403a8dbd1be216b4095812080eb03a4009812312d6004c13880750b5a37dc0c68601010a0d4c08f8dfb0e861d243c187eb0f3901d605c827100060a6c728801f0c02042c2ad8133131601d2091cdc512d636fc13885ad01723c8c001856503a2048c6e0411b800603a40098129023636f46f58df1031a20ec3f38ebf1cae2dd46c98251016a271c6f682591abd046e08d812f002504ce4ef8c6c825f045405c8601010a09442ad812f0b5a37dc4058d9a825f000c162810b0fce01d472b866d131631b208dc0131b7e000c6e285ad022a1804128855b0aca370408d84a510561a12094c0e9002604a44b58df10257000c41d8ebf0fce16b40978d9304ee2a1400f81f318d603840958ac2825f02d46028c6b1586262c095c3f1097e32f2094c96b1b79049e001827c824711dc2524121812637aa08fcd9b159237da08dc277010a362a088c11104e217fc16a824d022709443b04111876237cc22882710bfe0b54755824d068e094403a83cb06b60f9c3c581cf1ca22b740e340e99d56021c2ab800101d1042e1e582e5171e1282083c5ff01d103fe22880c481d30b54093824c80af015c1c240e5818a114c6b240c5876607c413d83b71339024e0c680c0810f01440008eaa80bb07ac3498346803f062c0604013803e15ec02e801f01d21c7c02e80871bce03140498de50216007c00982711bc603fc6ea40c580ba007c2ff86da810f15bc755405d80ba007c07280c5010e05f41e78d74818b01746ba801f02520312043c01f020e378c6f380e5010e37946dd8013051a36442778d5c820f041c062410b803e03a40ce8eaa820f09d4074cd7500b903166ea80c51baa03940438de504e2379c00f801301d2378c07fc7e308fa0a346c840e98afa007c2bd805d1aea3a5c75540e580ba007c2bd819d02221f1a043c0ff00b901be0728a8901d1017603784d31baa000c00f805d0af2004c15081071d850176001801300ba37941548e6708a20ec4037801f010e378c4db880118d1021e2bd86ed056205c41c489cc80bb000c037856d0026007c02e8c69010e378c1c782a91cce041c1ac408780de007c0cf8a5316560c640c981ef042901be00f80ed000636ec0858de50226378c16287e700de159c00f8013085a1b946348191010d044e6dd810b00de158400f85751bca004c53a839b08ee35742da818916d60ac42d1410b803e15ec03780f78ad62a9a037cdd5018a01ba076c4410241031600f857900260ec4061c5fb051e061a01ac003058a0aa401a87e70f06) (ReplayFast.packedGroup 6 0xb401a84e500be007c2ac855500fe01742bb8dc50b56355c1828dc1148a11cc6e2814f058225b46e28dbf0d66093c1268271055a099c742847d1b160a2435c821d14ee087c11082250b7e28b459083950b022c92001c05f005a37ac6de80351be2007c009803f0aee06346f780031d7e2dd46c980b5005a36f402f8deb003e00fc0c68013006a37c42bb8def000616ac0628ecd03661e943f386b30ab2155409d800918d600cc00781531abe375c12882591d62035428540878aee15ec6e840758aee37d202ec5771b8500fe2bd8dca807b049c7294035807a00b402f801f0aaa004c2bb857b1b9a37446db8dcb0b560c7c3f38035155e0ec462d83271b8e073c2268a3915323192019c03318d500f600985ab007a00fc39380b0807f007c2bb802d00be004c6f58df50b5600d454d847d04ee0b5407b85591d2a1fa201ec01f0aee004c6e185ab006a11cc1e781f301e202c201ac05d003d00b60168577003d00b601e802d01121dcc02f801f0aaa004c2bd8dd11b1a00d46e380bd00ea373c01f8c64806b032c2bd85590aaa021c632838f032207ec01a40878af602e4043403d817205bc016877300be007c2ac85550026363401e80bd00ea032c09d809480eb02e407e8a99073a003c22f810100761a9431a8e98807b1dcc0098d8d011200b40c6803d1bbe0484001403d8ee60224016818d002636340d0402d8172004c3b98dc50b5a370c044805f003e15642bd8db703c200f46dc80bd1b8219640df802d04e209dc23b811505da362c4cb845704de047422f80a4807b007c2bd8db70ee637146e180130b5a022402f85590006032c0628ebf1cce1e8403a8c63071e063c4db81b116ea11346e0803d1b15022602f801f011a017c00f85590112376400987731bee16b46df80b9021e050a044c05f1b7e1dcc6fb801f002616b4044808d8af63732044c559017204ec0858c6d131632fa043c5590216262c65b4075931632d41e58ad71d6100d601a8dce80bf15cc00f405d8ab2190a019c98b1979009604282b9059e032419281a4803f007c076805f003e0094044808d006605241ce8b670c6e25ec107851f14960752019c01f004a021c04680890026024403a80131b1a00cc02e40759bfa37bc03a8d1480bb345c67f805d1a1d024618e828d016a07f40378b6b05760702046c175004902265cc8d4d04060524696831d0205017e00f8025010e017a031c0c9052d017e54a8a750a3e19dc044840500c6017c55140898bca29d454a841b1d25021e072802480bf017c048405787621c1a012c057003e004c012808680c702d403140878cee10c4685405d89960372012c02500ba007c0098677010e011c0918cf2810f3634084407589960bfa031caab186e0a3418e81a7020a01ba02ec0250762041c0434057804a36e42168013023616ac03a80a2804b007c01285fb0882156a028c28f00a1009600f8013004a057c6f885ad0cee00cc6874025804a007c00986770372345201ec565088e122404640258172004c00f80250ee60a7c04d847704e218ac6c68181007a37dc32c8dfa8067011c00d4025804a007c009896b1bae37c42d68def0cee343c1f9817d097e00ca01eca130161009600f8013133e375c2ae8ee1137e343c02385ab07e612fc16f8cbd0792017200fc013003e018c012803d1ba62e046e784cb0b5a015a01ec03d00c6007c0448dca807b004c03180251ba616b400f8dc7007a132c61580cc807b00f46e540cd8636373a012c01f0bee056c0128063003e371c1d8811081473b0c059402580c61dcc6e54023816202cc00d86f90faa0a7402280250046162c2c684a90e1a028a060c2710181025673b81ac80c7007c2ce8062811317e40ad40858bf619441274063825e018c044842d09ca007c00980851b7200c46ef8dd90b5a063439b8e77012a392c4a240958b5a03dc74a80b11ca217ec6c789df047609c406680cf08ee195432981310fa625da042c01f0112018c009862b010a03fc00984cb0b5a17ec1d88013027602cc3d28eb1063602546374085885a004c6e2807f010a3702097c063011210b400f8013025e00c46ef85ad02c605846ed416382c6377a0b0c3051ab504be0318089003e004c09780ff0026132c2d680b30f7e26840b0412f825e058e2d680b3018a1efc76683290476113423b861d0bde1a8c358868682c30c6c6b140ff81fe37ea04ac98b19810226031801f00261cb404a8dbd1be216b46f580891d91025600f803d891600f2044c1630225018e0318089012a05847738dd882bb02c40ae80ca822317dc321408982c2018c04a801302220b4c226808882230ec408880508007000c41d41bf800610d20dcc003042106ce00186ea8363000c369419f80060c2208cc003023106760018e588303000c199417d80060ba20aac0030dd100b6001802c829f000c171412b80062bb2094c00305b5044e00182c481ef000c16140cb80060aa2062c003054d02ce00182a08163000c14d400580060012040c003010102566dc8075011303140094075889a11441698dc080c7007c03187731b7a17dc2ad80011bd6021c16a827102261f6a031c4c5003d00ce5fa8cbc803f004c03a801f0066372c0958dd3043616b407b8dcf00af0c146ac4033803e00cc6db8075019602446e7803f012a319201fc003002637346e9883b0fce)) (q (ReplayFast.packedGroup 6 0x341c6dc8c631aae07e422980eb1b7e15cc736803a80b7161c0148e81013e006c01bc5a91b8900ae01583ad000500ae014805b005600dc03f80a4805700ac6e28d571b6e36e46c582d906d20ec422981f307e2030c6e18b9b1462266a015cdb7016a00242bd82d906d20a3403783fd16d600ac05b405b800600a40b98db700b602bc1b440b7816a0b64146806f17660aec3ca405b9b6e341c02d8c628053000c05383ff01420764690838100d61474326802901320022050c0a100023ae2057c57b073a040475c405b85b20da403481f307e2016c65a40a59ada029470540a787fe3b3c0ec8b131a42155403583810b4e03747518361047d02861ce8a9902e6051a04fce6f1969021e0f583e301c2088c4fe4083955615d41498325030501ee1958337040e289202dc04300b501e613189c680b7025c1a08128807700ec1a340559ade03841f181eb0141012e57e8136807735bc1f180e10eee07ac017c303014100b603d83d50785003e007839d08ce00ec21180ae803b0074016848d132e00bc1ff8b130096169c1c0402f80aa00b42468997037a1dcc0174055805a123407e805a809700b4246801d07fe076403c8b12805f036c025402d805e020c5788015005900be02a8601005e016c2408487013e02e4383860101a2045412280cf0eae2a3202dc01d15e202e43838601037a265c27c845709c60e0425889f501b90156017802c809703745e240378b56385a019c5a91c4100be00e83ff03b20f0c26b8beb08460f7c2408381074635bc02a401d8096031430080b90106038c00e80ff020e03141d780a70582130c019802f1a2a053c68b40339b36053c6cc402f8096031408d80a7020e03fc1d78763005e00cc2d4810d024a037c66140339bfa374c0438cc4803b123400e834501ce265c06884d1022100be0f1803313dd0076062801d0bce02dc246804b0ae62af461b81051712316459183df005e016c5ce803702d5043606f8cb680f30e0426b8078820f0314025836b06cd03fe2bb85f911fe012a06fc0430035031608380128097012c016808387b6020a00ec01d02e602dc0628559068a0bac22340c5816e03fa025c0b9005a043406280df0096348a06fc0c5017200b408686010ee604640258d3702ca02e40258d510b52037c6a44119818a043401680b90096046c69740c5805a043406281190016047469240c5805a047408687730232180405c83af018a0b3c682811f02ca352a08fc27702de18b408f880a823300b40868773023204761d7811d014d046608d8d30821b00b408681190172012c6e14119805a048409780b90c0207e408c817d04e20fc4127811d078d04962d48124825f0434016812100163712092c27703f21acc74483a10e8e11dc76681bd09861a2c16083ae824304346db802d021a081405c86010af60a7c0c3847704e237140c0875b1b8504363008165005a02e4300811b02420ebc02580c5059e37446fa81f9021a14ac3a181cf1cee072472b820704a20cf4793412182361dcc01683af014e031416084c3029e0ebc16786010172366c6e9862d04ee37dc3b0811f8ffe09440e7824b03920a5419e8206818b00b405c80c50011047616084c3029d046e300857b0172061c13f83af01920b62062c007020a15641eb84d709a2001c246802f032e0f7c1b2801707ee031208bc2d9022e0b72082c007091a03fe5c48c591e160ff407f810507bd045e0f983f102f9012e2bb848b0bf22f84025844709ae0f0c1bf8b830555045629e8cf509c60652057c0af067a08b459c86a4821f003424f41078ee6043c083801101ad041e0dc8107003504460cb8474821f0eb40164107875a041a085cd110165041e2d6861e81b712344cb8601068a2f1407e80da820b12f40174103802a0e9a02fc53300bd036e24680da80fb0f6c03e410180020bc207fc54d097503e62ab86a6819f14c406740f78ace0ad2078c3d30c11032610080c881cb109c0d440dd8a2e137a061c5790185035e02281a281ab13fc08b40cd829a0332069c4550d81033e27e817b032903360058034818b0e7c1c040c1824e2e8a05ec1270fc1029622982fc814700143d386d08137034c5ba40958a76083a048c56706d902361e58453033d02260c58e7e810f09dc0ce407987460aaa032c5731d9d00ce11181c8801705bc019800b1d9d00ce0b7803280bf121407c802e80bb1ddc1f18d6f068e03840f58695014100fe0028a16806717fc16a8c5b079e087c103832b065a271418a82490d5209ba00fc533005d002e2bb855905aa316c1e7800b043e2c4c10380d70656271403c824880170b5462d83cf0b76261a001c0130b56000c00f800b010e008c01a802d0af6374c10d80dd029e2abc16080cb1cee156409281ca804715ec6db400b8006004c01a805f003e00cc2bb85ab0aaa00fc6fe80750996063405880cb0faa39dc00583b106523774226806515320e246388bf10045002e2d580cb1cee02c4728830f0f4a30140048c710016003c6618eb11bb900fe2d585590aaa00fc0c680b10196394473b8b7500ba30141d880b5174a3a946308a9d065101760c685ab0162394411a80cb1cee156402e82c10112132c0a74089823e345c0a98251009a0a04125405d831a1564060824e807f16ac6fb8d61148a365405a8e5d02760ca46368453001e3762019c0030026) (ReplayFast.packedGroup 6 0x3c013818b02de275c2e385d513aa272c2f48313040d01fe033806b00e2009c007818b078e1a3403f89d70ba6273a033c067004d01fe2d4806b004e033401b816f006207240e7806f03f233f2018c313006101ce035807102de003c00c881f004e062c00681bb0dc2275403985c9139d01ce007802703160064006816f037601ac40f80710dc2275406680490b8e275a038c03300e20f1c1fe808b026901c601988ad0a3a310c0e6406b804e00cc0078019118a0ffc0ec881f176222b4033c1cd039607cc0e7806e806f00340118067006e0074066800f0fc21d043df806b180616a401980a11b4501ae01985a91b61019e066801d006e003c0c587e10dfe28ac1c480710f7e1d04035816f0032015402b8067180601ca038cb8d131e0f6c2708c2d012100de2d5801d019a00dc2d4800f031603340198dad013a03bc7248d291856391a019c03304aa35d201cc1cd0dba0aba019ce5d04aa00e402a800f0032007402b806d002e003469f805100660eac715406f9332003a035c0bd001d01a60f28022806b0224007402d957e079c0c980be801f003c0348035005a16a4640400f821e003a034c02d0073009455f81e50ad207240e5833100720bcc0cd816704d6020a01cc56903ca25445464035801a003a017c02f0395003e2d48025005a0164007802d007200d40218cc4806b00b401a8e04807300e40128054801f00b4007801d007200b46b38ddf075637c201ac02d00d200d400e8036806b01a42d48035005a01ac004898b003a016a035c02d003a323a034c025007210b401a802d00aa002402dc3ff03b201ac69083810a3a03940474039805a35d201ac0b9006a00b42d48df10b52001c01683b101ee377a01ac02d006e0ec42d585a9014238da016c02d004a00b40c98abf015100b601a802d00170034005402d806a017452880390f3e0b542ff8773079e316c03f802300a6316c0e783cf043e1dcc2ff80e905aa1e7c44e890d043a081c02d809f0d7e1354392802d13061924325864101f604f42388249098209441c485391b8d016e2dd868f0789014e02e869b0d5216ec2d8813d08e20f0c484805b0b8e26ec575805312c9016e57789bd12ce014e0298cb6807300d45288c7500d231e401c83db0ace2e3463e8c39098601bc16a805b00e101a638387730e5100d601a8069006a2afc05380a9814a0cea053c19300690296166846a80d3003408785ab18f5003e007804b801a000a007c04b0142009c2b58069001e04cc63940a18b5601b4009409f878e1a744868780810f2bec1e2407198be034c63f406f87b6159c2a180f301e214dc23740558076231404386ab00a901b60b9804b131e0d0c0a240598b52374a028cd09008632da01ec073007901360898ceb1bd5009e0068022801f05cc3918a99073a0284052800e8043079413c856d119a07240ff8339004e0bcc1368a8d0b7e027c2cb86ac802b16b4036400d94a200341348015015207941b58215173e02ec0d782ae802b00342fa80aa801b05bc0f28569001a07240e582cf002a00840b380318442081a010c56904c2029c4ca401583ce07940e4856903fe0ce41308167035e26e407c86e108421d12006c00d0022007402680150042004c0918d671ac6326c26587708043025401b801a801b15a40f2800d027e05fc041816c802b013403881e5002202542b4801d02de00c400a84db004201645368265031201bc16783bd03e60302018c0311ab601446ed4071803a004404a8071020600c469a82ff1c5d01c60b780591c5e01c471c40598ad2079426d8021132a0504593404d83ca15a446681c9009a07cc13081670312004c6c680588153076c0d58214814f08940a540a583320d0a04fc7910829025606b8012810726542f684210a7a05dc546407d9a0a09dc6a84073814a342a037c1ef02d1019e04c8d0e8083168c2c9804080c7092c0ac824c80af007405340258cee0092028c8290f823aa2025c1730de603d403e402980960bf2012c023003a000c012802900a215ec02b80011d9237ba02bc0c31bdd01462bd81171be10096033805707620a3c2fd824f04b615e401283b100a1015e0318d1500ce015c03983b100de15ec08b8d0480e70ec405b847d018e15ec16e811707fa353c228860f163a0f241c4809508f5018e033808300e6027c1d880b700c501be1468b6b063a15ec1068297015e01ba031c57b0762018c366873f01520c74146806f16d60aec0c4815304a2032412340a9836636d2031c57b1b660c74146806300de00240fe8b6b0576250204fc067076202dc033808300e602a4228809f0e821efc0b8835b07120f245598477181e0362057c2bb0191027e0d9809f1b36018c6fb407380e60ec405a85f51bf2285c00280430076330a039c07300860ec405780b78bea02d62bd818704fe0b6406484e6815f11f405483b900763832054c57b022e37ea039c545024e06cc0398dfa8107015c0334063841a15d405a828d01062aac031818480cf000c01480ed00ce15ec6ef81171bb902960218cb8813f06dc0594099808632f203fca570152035434f405b8be20b4c35486bf068500de2d585a91c8100ae29a84011761008e00e8dbd0046000a014c5ff0fde1f1a011c02901d2002c0114029800600a402d802b006e006c04f8099131500ae01b80290036027c02d802b0052))) (q (q (ReplayFast.packedGroup 5 0x32dc1e580450396072416081ff002a00c40528d590796114c0398dcd009a09e46e7403180020f2c1d689b1003a35e42298073009a38b40108dce802b132c00a88d50f46373c74a874d0cc62684041400f80460794007401b989a023462f400f80463424007801b0026011c00287a700261b4465b401b8392072c018821500a200fc6e7400f8022008a003ce510085000600785870002001c1d88ea4801f02240a68002800f3a1c000c001012202e46e5800d0006000405c85871bae001c2fa80b90122372c0068dbd00ee003a003c0b90122372c0068dbd1abe37b412c803b197a01f4029804f0035000604883b100020dac6e385870005000600680030b0e003400085f50762023c0118ddd04ee01c403b8dd88003001c1d88ddb00fe003400383b10002024c04b845500ce18b42fd802300b209643f381530ab6063403a40978762001c6ad40938762001c6ad83b1000e1154397806780ce11f46ee407f8122001c1d88dc6804f01fc0134091804a2afc0c9824303ce087416782870402272412481570389001e0038587093e000a047c0010b29022e00c809906ae00a6229802881130dac0114083949235da040c01307960044667406b84a2006a026c45100d5003e007804c80ff003c0ae4029801e00a203ec00f06a901ce007810a80e3003c049406f801e1cda035c00f026d019e00782f880c3003c0aa405d801e177a02cc00f0225014e0078108809300344008c7c8087003c0584037801e032a01ac00f016500ce00781328057087475680788037003c04040198036003e2d58043002600d4019800f0032009401b80e900ba1c1c2ff82d50ee6316c1e78a210b0e077c029890d0262081c01585770c4100de0218025006d010e1b5802d0e0e00de02c80358b5616a401a8027019a00dc6c24035806a30ac0b78055001e01ac01380cd00da00740c585a9009208d475f8027001e1f840668067025601840218cde80cf009c0668df080c3009c066812b0086285c6784049804e033401b8cfc806b019c0b78055001e0064035881f015a009c0668033009216a401a807d03f201bc0e781c900620c1c2d48139001e009c0c580cd006e05bc0f9831300c201bc35c820705c20a64104822500e2252c51986c90dce1d640eb809719f901c618385a90272003c013818b019a00cc36185c70a2a1dec373894910721d6435a81d704ee025c682403580ce01ac0078027031603340b78033006a073c0e4831300621ae4103833d044a0a5450085c714090126033806b00e205bc013801d019a01cc03f8049010600c40e481cf00de003c013818b019a00cc2d481f91a0a354404d8d468107) (ReplayFast.packedGroup 4 0x73c005806d003a000c01680470ab2155c00980010066003a009c001001605bc02a82dd07ee0ff44d180130dc200c402c83d50fce0e8c07d812c80270e940da80408023077c000800d02de070c10389c5006a006a007cc6b0052319a002c001007a3762001c00300960002001c0031ac200040068023000a018401b804314aa39dc7288c05001e01946b28c5d19e61acc56181f907e20172007c001019a359a002c0031ac200042fd803b0596003401180cd0efa010c728800504de011c1388e8900ca33ca002c571050619a40274003804e000600c8001004a0044000801f0cee0252000c01f0006134c00e814d001e35cc0a6800109a6003a000c4d3003a0044667801f002601146e380810092000400283d10f26373c53380211c4d012600f8dc7003a00446678013008a028c684400180020122015c001005501460008078809f0004042404d8002017a023c00104b500fe00089c6807700042734035800205e2016c0010495007e00f802d003a372a018c22b078900be1e283c3005e072200fc01f005b00b4012401f803e01bc01a8e670f7e300c6ac401f9b8e0004383806c8037000412340098002002200ac0010bea185c15f8671102e007c031400f8002371c00780690046200400a80130e0e015a00ac0011362200400d80011362)) (q (ReplayFast.packedGroup 3 0x40068023000600040b780550016007402d8008800700040b7807b0016003400181c9039607cc1678207067a0894002802f04de26042df8557005a09c40038e4e800b00040b78055001601b400181cb03920b3c103833d1856159411285bf0d56003c01f82510bea01dc00280371cee306c0a94005803a0004005816f00aa17d403b806d01160012007c5f500ee0b3c00e8001001a05bc11982950012005400b87f7009a11b2001c001001600740b7807b0006073c0ef801100720734196800f04820594009856500561aac2dd8086802700dc73b8a0714c20542007c1cf00d600040b7807b002200e419681df00a2) (ReplayFast.packedGroup 0 0x10096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29399 : (runProg 6 (evenMask 217) (s29399,get4 s29399 0) p29399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h67 h69 h74 h77 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29399 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1185 85),Z5359,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2018,Z6400,Z2018,Z2018⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7494,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z320,Z4151,Z320,Z320⟩,⟨(R u89 Z1389 89),Z5624,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u99 Z2217 99),Z6817,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3115⟩,⟨⟨(R Z614 u74 74),Z4619,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1574 32),Z5833,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z7062,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3359⟩,⟨⟨(R Z984 u81 81),Z4950,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z6130,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨Z2646,(R Z7269 u74 74),Z2646,Z2646⟩,Z3617⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨(R u96 Z1232 96),Z5399,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6601,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2993,Z7596,Z2993,Z2993⟩⟩,⟨⟨Z374,Z4259,Z374,Z374⟩,⟨(R u32 Z1424 32),Z5702,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R Z6909 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3157 u117 117)⟩,⟨⟨Z742,Z4693,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5865,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),Z7092,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3430⟩,⟨⟨Z1021,Z5063,Z1021,Z1021⟩,⟨(R u99 Z1852 99),(R Z6222 u74 74),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2677,Z7354,Z2677,Z2677⟩,Z3665⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3979,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u89 Z1293 89),Z5500,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2122,Z6704,Z2122,Z2122⟩,⟨Z3030,Z7802,Z3030,Z3030⟩⟩,⟨⟨Z478,Z4387,Z478,Z478⟩,⟨Z1466,Z5748,Z1466,Z1466⟩,⟨Z2292,(R (R Z6943 u13 13) u77 77),Z2292,Z2292⟩,Z3264⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4778,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5976,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),Z7151,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3496⟩,⟨⟨Z1041,Z5184,Z1041,Z1041⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6300 u13 13) u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7408 u13 13) u77 77),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3706⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,⟨(R u89 Z1335 89),Z5562,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2165,(R (R Z6764 u13 13) u77 77),Z2165,Z2165⟩,Z3075⟩,⟨⟨Z551,Z4485,Z551,Z551⟩,⟨(R u32 Z1530 32),Z5786,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2344 u77 77),Z7009,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3324⟩,⟨⟨Z926,Z4878,Z926,Z926⟩,⟨Z1751,Z6052,Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R (R (R Z7196 u13 13) u74 74) u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3539⟩,⟨⟨(R u85 Z1126 85),Z5310,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1959,(R (R Z6348 u13 13) u77 77),Z1959,Z1959⟩,⟨Z2840,(R (R Z7461 u13 13) u77 77),Z2840,Z2840⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3842,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1201,Z5368,Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z6426,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,Z7500,Z2962,Z2962⟩⟩,⟨⟨Z336,Z4179,Z336,Z336⟩,⟨(R u89 Z1398 89),Z5644,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2228,Z6860,Z2228,Z2228⟩,(R Z3127 u57 57)⟩,⟨⟨Z688,Z4633,Z688,Z688⟩,⟨(R u32 Z1579 32),Z5844,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),(R (R Z7069 u13 13) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3385⟩,⟨⟨Z989,Z4992,Z989,Z989⟩,⟨Z1818,Z6148,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7280 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3632⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,⟨(R u96 Z1241 96),Z5409,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6606,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,Z7615,Z2997,Z2997⟩⟩,⟨⟨Z380,Z4293,Z380,Z380⟩,⟨(R u32 Z1431 32),Z5712,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z6922,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z748 u13 13),Z4705,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1642 32),Z5869,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),Z7100,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3451⟩,⟨⟨Z1027,Z5086,Z1027,Z1027⟩,⟨Z1860,(R (R Z6234 u13 13) u77 77),Z1860,Z1860⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7374,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3671⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5508,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2134 u97 97),Z6715,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3042,Z7817,Z3042,Z3042⟩⟩,⟨⟨Z518,Z4401,Z518,Z518⟩,⟨(R (R Z1490 u13 13) u21 21),Z5764,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨Z2307,Z6951,Z2307,Z2307⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4795,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1658 96),Z5992,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z7161,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3503⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5192,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,(R (R Z6318 u13 13) u77 77),Z1924,Z1924⟩,⟨(R u55 Z2790 55),(R (R Z7415 u13 13) u77 77),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3730⟩⟩,⟨⟨⟨Z293,Z4093,Z293,Z293⟩,⟨(R u89 Z1342 89),Z5569,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2179,(R (R Z6785 u13 13) u77 77),Z2179,Z2179⟩,Z3087⟩,⟨⟨(R Z562 u67 67),Z4525,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),Z5797,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,Z7016,Z2348,Z2348⟩,Z3328⟩,⟨⟨(R Z932 u81 81),Z4900,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1757,Z6092,Z1757,Z1757⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7202 u74 74),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3572⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5330,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1967 118),Z6352,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2879 118),(R (R Z7467 u13 13) u77 77),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3850,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1210 32),Z5372,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z6448,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7540,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4207,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1402 89),Z5650,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u99 Z2232 99),(R (R Z6886 u13 13) u77 77),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3135⟩,⟨⟨(R Z695 u13 13),Z4653,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1599 96),Z5850,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z7076 u13 13) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3397⟩,⟨⟨Z1005,Z5020,Z1005,Z1005⟩,⟨(R Z1839 u35 35),Z6168,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2662,(R (R Z7299 u13 13) u77 77),Z2662,Z2662⟩,Z3639⟩⟩,⟨⟨⟨Z184,Z3870,Z184,Z184⟩,⟨(R u96 Z1247 96),Z5413,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6628,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3006,Z7742,Z3006,Z3006⟩⟩,⟨⟨Z404,Z4309,Z404,Z404⟩,⟨(R u96 Z1445 96),Z5716,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z6930,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨(R Z773 u77 77),Z4719,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1646 96),(R (R Z5895 u13 13) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z7106,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3460⟩,⟨⟨Z1031,Z5137,Z1031,Z1031⟩,⟨Z1879,Z6272,Z1879,Z1879⟩,⟨(R u118 Z2775 118),Z7382,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3677⟩⟩,⟨⟨⟨Z261,Z4031,Z261,Z261⟩,⟨Z1307,Z5529,Z1307,Z1307⟩,⟨Z2144,Z6724,Z2144,Z2144⟩,Z3047⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4411,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5775,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2326,Z6968,Z2326,Z2326⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4822,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R u49 Z2501 49),Z7172,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3510⟩,⟨⟨Z1107,Z5201,Z1107,Z1107⟩,⟨(R Z1950 u54 54),(R (R Z6324 u13 13) u77 77),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u55 Z2797 55),(R (R Z7421 u13 13) u77 77),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3741⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4107,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1360,Z5574,Z1360,Z1360⟩,⟨(R Z2186 u74 74),(R (R Z6791 u13 13) u77 77),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3103⟩,⟨⟨Z580,Z4569,Z580,Z580⟩,⟨(R u96 Z1548 96),Z5813,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z7035,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3337⟩,⟨⟨Z941,Z4911,Z941,Z941⟩,⟨(R Z1761 u97 97),(R Z6104 u74 74),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),(R Z7217 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩,⟨⟨(R u118 Z1140 118),Z5336,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1977,Z6372,Z1977,Z1977⟩,⟨(R u113 Z2924 113),(R (R Z7473 u13 13) u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨Z141,Z3856,Z141,Z141⟩,⟨(R u32 Z1218 32),Z5381,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z6548,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2986,Z7589,Z2986,Z2986⟩⟩,⟨⟨Z356,Z4243,Z356,Z356⟩,⟨(R u32 Z1414 32),Z5671,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,(R Z6901 u74 74),Z2242,Z2242⟩,(R Z3152 u117 117)⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4665,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1603 96),Z5859,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),Z7082,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3418⟩,⟨⟨Z1016,Z5052,Z1016,Z1016⟩,⟨(R u99 Z1846 99),(R Z6196 u74 74),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2673,(R (R Z7305 u13 13) u77 77),Z2673,Z2673⟩,Z3658⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3880,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u89 Z1286 89),Z5417,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2112,Z6652,Z2112,Z2112⟩,⟨(R (R Z3021 u51 51) u57 57),Z7753,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4349,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1452 96),Z5736,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R (R Z6936 u13 13) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4737,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),(R Z5964 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z7136,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3489⟩,⟨⟨Z1037,Z5171,Z1037,Z1037⟩,⟨Z1894,(R (R Z6294 u13 13) u77 77),Z1894,Z1894⟩,⟨(R u118 Z2779 118),(R (R Z7401 u13 13) u77 77),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3699⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4047,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1327,Z5548,Z1327,Z1327⟩,⟨Z2156,Z6740,Z2156,Z2156⟩,Z3054⟩,⟨⟨Z542,Z4441,Z542,Z542⟩,⟨(R u32 Z1520 32),Z5781,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z6994,Z2333,Z2333⟩,Z3320⟩,⟨⟨Z921,Z4861,Z921,Z921⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z6042 u13 13) u77 77),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u113 Z2512 113),(R (R (R Z7189 u13 13) u74 74) u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩,⟨⟨(R Z1121 u54 54),Z5231,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1955,(R (R Z6340 u13 13) u77 77),Z1955,Z1955⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R Z7447 u13 13) u77 77),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3761⟩⟩,⟨⟨⟨Z302,Z4119,Z302,Z302⟩,⟨(R Z1381 u25 25),Z5581,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2192,Z6808,Z2192,Z2192⟩,Z3108⟩,⟨⟨Z600,Z4587,Z600,Z600⟩,⟨(R u96 Z1559 96),Z5827,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R Z7046 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3352⟩,⟨⟨Z967,Z4938,Z967,Z967⟩,⟨(R u99 Z1797 99),(R (R Z6112 u13 13) u77 77),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2616 113),(R Z7226 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨(R u55 Z1167 55),Z5347,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2007,Z6380,Z2007,Z2007⟩,⟨(R u113 Z2933 113),(R (R Z7486 u13 13) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1186 85),Z5360,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u99 Z2021 99),Z6412,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩,⟨⟨(R Z322 u3 3),Z4161,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 Z1390 89),Z5634,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u99 Z2223 99),Z6840,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3120⟩,⟨⟨Z616,Z4621,Z616,Z616⟩,⟨(R u32 Z1575 32),Z5836,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z7065,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3373⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4956,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z6132,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨Z2647,(R Z7270 u74 74),Z2647,Z2647⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3861,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z5404,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6602,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2994,Z7605,Z2994,Z2994⟩⟩,⟨⟨Z377,Z4275,Z377,Z377⟩,⟨(R u32 Z1425 32),Z5704,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R Z6910 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3158⟩,⟨⟨(R Z745 u13 13),Z4697,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1608 96),Z5866,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),Z7093,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨Z1023,Z5075,Z1023,Z1023⟩,⟨(R u99 Z1853 99),(R Z6224 u74 74),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2678,Z7361,Z2678,Z2678⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3987,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1296 89),Z5504,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2130 u97 97),Z6708,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3034,Z7805,Z3034,Z3034⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4389,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z5749,(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨Z2295,(R (R Z6944 u13 13) u77 77),Z2295,Z2295⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5978,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z7152,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩,⟨⟨(R u85 Z1070 85),Z5188,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6310 u13 13) u77 77),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7409 u13 13) u77 77),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3708⟩⟩,⟨⟨⟨Z289,Z4083,Z289,Z289⟩,⟨(R u89 Z1337 89),Z5563,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2167,(R (R Z6779 u13 13) u77 77),Z2167,Z2167⟩,Z3077⟩,⟨⟨Z557,Z4493,Z557,Z557⟩,⟨(R u32 Z1531 32),Z5787,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2345 u77 77),Z7010,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3325⟩,⟨⟨Z927,Z4882,Z927,Z927⟩,⟨Z1753,Z6074,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R (R Z7199 u13 13) u74 74) u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩,⟨⟨(R u85 Z1127 85),Z5312,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u118 Z1960 118),Z6349,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u55 Z2846 55),(R (R Z7462 u13 13) u77 77),(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1203 32),Z5369,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z6428,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,Z7523,Z2965,Z2965⟩⟩,⟨⟨Z346,Z4181,Z346,Z346⟩,⟨(R u89 Z1399 89),Z5646,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u99 Z2229 99),Z6861,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3131 u57 57)⟩,⟨⟨Z689,Z4639,Z689,Z689⟩,⟨(R u32 Z1580 32),Z5847,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),(R (R Z7072 u13 13) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3390⟩,⟨⟨Z992,Z5001,Z992,Z992⟩,⟨Z1831,Z6158,Z1831,Z1831⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7293 u13 13) u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3633⟩⟩,⟨⟨⟨Z181,Z3867,Z181,Z181⟩,⟨(R u96 Z1242 96),Z5410,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z6608,Z2079,Z2079⟩,⟨Z2998,Z7617,Z2998,Z2998⟩⟩,⟨⟨Z400,Z4299,Z400,Z400⟩,⟨(R u32 Z1432 32),Z5713,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2266,Z6924,Z2266,Z2266⟩,(R u118 Z3201 118)⟩,⟨⟨Z749,Z4707,Z749,Z749⟩,⟨(R u96 Z1643 96),Z5870,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z7101,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3452⟩,⟨⟨Z1028,Z5092,Z1028,Z1028⟩,⟨Z1870,Z6240,Z1870,Z1870⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7375,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3672⟩⟩,⟨⟨⟨Z255,Z4023,Z255,Z255⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5514,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2135 u97 97),(R (R Z6716 u13 13) u77 77),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3043⟩,⟨⟨Z519,Z4403,Z519,Z519⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5767,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2312,Z6961,Z2312,Z2312⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4798,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6002,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2485 112),Z7162,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3505⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5194,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1931,(R (R Z6319 u13 13) u77 77),Z1931,Z1931⟩,⟨(R u55 Z2791 55),(R (R Z7416 u13 13) u77 77),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3733⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4095,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1348,Z5570,Z1348,Z1348⟩,⟨Z2183,(R (R Z6786 u13 13) u77 77),Z2183,Z2183⟩,Z3099⟩,⟨⟨(R Z564 u67 67),Z4533,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1535 32),Z5798,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z7019,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3331⟩,⟨⟨(R Z933 u81 81),Z4902,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1758,Z6096,Z1758,Z1758⟩,⟨(R u113 Z2556 113),(R Z7205 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3574⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5332,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1968,Z6362,Z1968,Z1968⟩,⟨(R u118 Z2882 118),(R (R Z7468 u13 13) u77 77),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3852,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1212 32),Z5374,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z6540,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7543,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4209,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1403,Z5652,Z1403,Z1403⟩,⟨(R u99 Z2233 99),Z6891,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3138⟩,⟨⟨Z697,Z4657,Z697,Z697⟩,⟨(R u96 Z1600 96),Z5851,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z7079 u13 13) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3399⟩,⟨⟨Z1010,Z5022,Z1010,Z1010⟩,⟨(R Z1843 u35 35),(R (R (R Z6174 u13 13) u74 74) u77 77),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2668,(R (R Z7300 u13 13) u77 77),Z2668,Z2668⟩,Z3641⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,⟨(R u89 Z1281 89),Z5414,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6632,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3009,Z7745,Z3009,Z3009⟩⟩,⟨⟨Z405,Z4311,Z405,Z405⟩,⟨(R u96 Z1446 96),Z5718,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z6931,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u55 Z3222 55)⟩,⟨⟨(R Z774 u77 77),Z4725,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1647 96),Z5956,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z7129,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3462⟩,⟨⟨Z1034,Z5148,Z1034,Z1034⟩,⟨Z1880,Z6288,Z1880,Z1880⟩,⟨(R u118 Z2776 118),Z7395,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3680⟩⟩,⟨⟨⟨Z262,Z4035,Z262,Z262⟩,⟨Z1321,Z5541,Z1321,Z1321⟩,⟨Z2145,Z6728,Z2145,Z2145⟩,Z3049⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4415,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5776,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2327,Z6969,Z2327,Z2327⟩,Z3317⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4828,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1733 u50 50),Z6024,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7173 u13 13) u74 74) u77 77),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3512⟩,⟨⟨(R Z1116 u21 21),Z5202,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1951,(R (R Z6326 u13 13) u77 77),Z1951,Z1951⟩,⟨(R u55 Z2801 55),(R (R Z7422 u13 13) u77 77),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3756⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4111,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1369,Z5576,Z1369,Z1369⟩,⟨(R Z2187 u74 74),(R (R Z6792 u13 13) u77 77),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3104⟩,⟨⟨Z588,Z4575,Z588,Z588⟩,⟨(R u96 Z1549 96),Z5815,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7038 u13 13) u74 74) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3339⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4921,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1762 u97 97),Z6106,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7220 u74 74),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3591⟩,⟨⟨Z1148,Z5337,Z1148,Z1148⟩,⟨(R u55 Z1993 55),Z6374,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2927 113),(R (R Z7476 u13 13) u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨Z158,Z3857,Z158,Z158⟩,⟨(R u32 Z1219 32),Z5393,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6560,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z7590,Z2988,Z2988⟩⟩,⟨⟨Z357,Z4245,Z357,Z357⟩,⟨(R u32 Z1418 32),Z5692,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z6902 u13 13) u74 74) u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3153 u117 117)⟩,⟨⟨(R Z721 u77 77),Z4669,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1604 96),Z5862,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z7087,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3420⟩,⟨⟨Z1017,Z5053,Z1017,Z1017⟩,⟨(R u99 Z1847 99),(R Z6204 u74 74),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2674,(R (R Z7306 u13 13) u77 77),Z2674,Z2674⟩,Z3660⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3881,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u89 Z1287 89),Z5464,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2113,Z6664,Z2113,Z2113⟩,⟨(R (R Z3023 u51 51) u57 57),Z7797,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4365,Z471,Z471⟩,⟨(R u96 Z1456 96),Z5743,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),(R (R Z6938 u13 13) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3260⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4741,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5968,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z7145,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3491⟩,⟨⟨Z1038,Z5174,Z1038,Z1038⟩,⟨Z1896,(R (R Z6295 u13 13) u77 77),Z1896,Z1896⟩,⟨(R u118 Z2780 118),(R (R Z7403 u13 13) u77 77),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3701⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4051,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1328 u25 25),Z5550,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2157,Z6742,Z2157,Z2157⟩,Z3060⟩,⟨⟨Z544,Z4449,Z544,Z544⟩,⟨(R u32 Z1521 32),Z5782,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,Z6998,Z2338,Z2338⟩,Z3321⟩,⟨⟨Z922,Z4865,Z922,Z922⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6044 u13 13) u77 77),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R (R Z7192 u13 13) u74 74) u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3533⟩,⟨⟨(R u85 Z1122 85),Z5278,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u118 Z1956 118),(R (R Z6342 u13 13) u77 77),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R (R Z7450 u13 13) u77 77),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3762⟩⟩,⟨⟨⟨Z308,Z4123,Z308,Z308⟩,⟨(R Z1382 u25 25),Z5583,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2193,Z6810,Z2193,Z2193⟩,Z3109⟩,⟨⟨Z611,Z4601,Z611,Z611⟩,⟨(R u96 Z1560 96),Z5830,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z7050 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3353⟩,⟨⟨Z971,Z4940,Z971,Z971⟩,⟨(R u99 Z1799 99),Z6116,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7249 u74 74),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3614⟩,⟨⟨(R Z1169 u21 21),Z5350,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u99 Z2010 99),Z6392,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7487 u13 13) u77 77),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3829,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u85 Z1188 85),Z5362,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2027 u119 119),Z6420,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2958,Z7498,Z2958,Z2958⟩⟩,⟨⟨(R Z323 u3 3),Z4169,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1394,Z5635,Z1394,Z1394⟩,⟨(R u99 Z2224 99),Z6856,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3121⟩,⟨⟨(R Z617 u74 74),Z4627,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1577 32),Z5837,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z7067,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3375⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4969,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z6144,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,⟨Z2648,(R Z7271 u74 74),Z2648,Z2648⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3862,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5405,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z6603,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2995,Z7606,Z2995,Z2995⟩⟩,⟨⟨Z378,Z4279,Z378,Z378⟩,⟨(R u32 Z1426 32),Z5706,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R Z6914 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3181⟩,⟨⟨(R Z746 u13 13),Z4699,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1629 32),Z5867,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z7094,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨Z1024,Z5078,Z1024,Z1024⟩,⟨(R u99 Z1854 99),(R Z6228 u74 74),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2679,Z7370,Z2679,Z2679⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4011,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 Z1299 89),Z5505,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2131 u97 97),Z6712,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3035,Z7815,Z3035,Z3035⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4391,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5750,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2300,(R (R Z6945 u13 13) u77 77),Z2300,Z2300⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4786,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5980,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z7155,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3500⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5189,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6312 u13 13) u77 77),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z7410 u13 13) u77 77),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3710⟩⟩,⟨⟨⟨Z290,Z4087,Z290,Z290⟩,⟨(R u89 Z1338 89),Z5564,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2170,(R (R Z6780 u13 13) u77 77),Z2170,Z2170⟩,Z3078⟩,⟨⟨(R Z559 u67 67),Z4509,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),Z5788,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2346 u77 77),Z7013,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3326⟩,⟨⟨(R Z930 u81 81),Z4885,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1754,Z6078,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7200 u13 13) u74 74) u77 77),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3542⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5322,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u118 Z1962 118),Z6350,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u55 Z2847 55),(R (R Z7465 u13 13) u77 77),(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1206 32),Z5370,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),Z6440,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7528,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4187,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1400 89),Z5648,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u99 Z2230 99),Z6863,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3132⟩,⟨⟨(R Z692 u13 13),Z4645,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u32 Z1581 32),Z5848,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R (R Z7074 u13 13) u77 77),Z2401,Z2401⟩,Z3394⟩,⟨⟨Z993,Z5002,Z993,Z993⟩,⟨Z1833,Z6160,Z1833,Z1833⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7294 u13 13) u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3635⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨(R u96 Z1244 96),Z5411,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z6620,Z2083,Z2083⟩,⟨Z2999,Z7622,Z2999,Z2999⟩⟩,⟨⟨Z401,Z4301,Z401,Z401⟩,⟨(R u96 Z1440 96),Z5714,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6925,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z771 u77 77),Z4711,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1644 96),Z5871,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),Z7104,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3454⟩,⟨⟨Z1029,Z5105,Z1029,Z1029⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,⟨(R u49 Z2698 49),Z7376,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3674⟩⟩,⟨⟨⟨Z256,Z4027,Z256,Z256⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5520,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,Z3044⟩,⟨⟨Z522,Z4405,Z522,Z522⟩,⟨(R u85 Z1501 85),Z5770,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2316,Z6963,Z2316,Z2316⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z883,Z4803,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2487 112),Z7170,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3506⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5196,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1945 u54 54),(R (R Z6320 u13 13) u77 77),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u55 Z2795 55),(R (R Z7417 u13 13) u77 77),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3737⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4101,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1351,Z5571,Z1351,Z1351⟩,⟨(R Z2184 u74 74),(R (R Z6787 u13 13) u77 77),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3100⟩,⟨⟨Z565,Z4549,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5799,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z7020,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3333⟩,⟨⟨(R Z934 u81 81),Z4903,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1759 u97 97),Z6100,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2557 113),(R Z7207 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨(R u118 Z1134 118),Z5333,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1969 118),Z6364,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2891 u119 119),(R (R Z7471 u13 13) u77 77),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1215 32),Z5375,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z6542,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,Z7544,Z2978,Z2978⟩⟩,⟨⟨Z353,Z4225,Z353,Z353⟩,⟨Z1411,Z5668,Z1411,Z1411⟩,⟨(R u99 Z2235 99),Z6893,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3141⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4661,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1601 96),Z5852,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R (R Z7080 u13 13) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3412⟩,⟨⟨Z1011,Z5047,Z1011,Z1011⟩,⟨Z1844,(R (R (R Z6176 u13 13) u74 74) u77 77),Z1844,Z1844⟩,⟨Z2670,(R (R Z7301 u13 13) u77 77),Z2670,Z2670⟩,Z3654⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,⟨(R u89 Z1283 89),Z5415,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6644,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3018,Z7746,Z3018,Z3018⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4323,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1450 96),Z5727,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R (R Z6932 u13 13) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3234⟩,⟨⟨Z775,Z4727,Z775,Z775⟩,⟨(R u96 Z1648 96),Z5958,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),Z7130,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩,⟨⟨Z1035,Z5158,Z1035,Z1035⟩,⟨Z1881,Z6292,Z1881,Z1881⟩,⟨(R u118 Z2777 118),Z7397,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3684⟩⟩,⟨⟨⟨Z263,Z4039,Z263,Z263⟩,⟨Z1323,Z5543,Z1323,Z1323⟩,⟨Z2146,Z6729,Z2146,Z2146⟩,Z3051⟩,⟨⟨Z539,Z4417,Z539,Z539⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5779,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2329,Z6970,Z2329,Z2329⟩,Z3318⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4848,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1734 u2 2),(R Z6036 u74 74),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2506 113),(R Z7175 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3527⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z5204,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u118 Z1953 118),(R (R Z6328 u13 13) u77 77),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u55 Z2802 55),(R (R Z7445 u13 13) u77 77),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3759⟩⟩,⟨⟨⟨Z299,Z4113,Z299,Z299⟩,⟨Z1378,Z5577,Z1378,Z1378⟩,⟨(R Z2188 u74 74),Z6793,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3105⟩,⟨⟨Z590,Z4577,Z590,Z590⟩,⟨(R u96 Z1556 96),Z5816,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z7039 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3341⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4927,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1763 u97 97),Z6108,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2605 113),(R Z7224 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3594⟩,⟨⟨(R u55 Z1155 55),Z5338,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z1999 u35 35),Z6376,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7477 u13 13) u77 77),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨(R u32 Z1221 32),Z5394,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6564,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,Z7594,Z2989,Z2989⟩⟩,⟨⟨Z359,Z4249,Z359,Z359⟩,⟨(R u32 Z1419 32),Z5693,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R Z6904 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z723 u74 74),Z4671,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1605 96),Z5863,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),Z7088,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3424⟩,⟨⟨Z1018,Z5054,Z1018,Z1018⟩,⟨(R u99 Z1848 99),(R Z6208 u74 74),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2675,Z7307,Z2675,Z2675⟩,Z3661⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3973,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u89 Z1290 89),Z5483,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2115,Z6668,Z2115,Z2115⟩,⟨(R (R Z3025 u51 51) u57 57),Z7800,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4375,Z472,Z472⟩,⟨(R u96 Z1457 96),Z5744,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R (R Z6939 u13 13) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3261 u119 119)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4744,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),(R (R Z5970 u13 13) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z7146,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3493⟩,⟨⟨Z1039,Z5177,Z1039,Z1039⟩,⟨Z1897,(R (R Z6296 u13 13) u77 77),Z1897,Z1897⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7404 u13 13) u77 77),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z285,Z4059,Z285,Z285⟩,⟨(R Z1329 u25 25),Z5560,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2158,(R (R (R Z6749 u13 13) u74 74) u77 77),Z2158,Z2158⟩,Z3066⟩,⟨⟨Z545,Z4457,Z545,Z545⟩,⟨(R u32 Z1522 32),Z5784,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,Z6999,Z2342,Z2342⟩,Z3322⟩,⟨⟨Z923,Z4866,Z923,Z923⟩,⟨Z1749,Z6046,Z1749,Z1749⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z7194 u13 13) u74 74) u77 77),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3536⟩,⟨⟨(R u85 Z1124 85),Z5304,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1957,(R (R Z6344 u13 13) u77 77),Z1957,Z1957⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7451 u13 13) u77 77),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3763⟩⟩,⟨⟨⟨Z309,Z4127,Z309,Z309⟩,⟨(R Z1386 u25 25),Z5585,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2205,Z6811,Z2205,Z2205⟩,Z3113⟩,⟨⟨(R Z612 u74 74),Z4611,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1561 96),Z5831,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z7052 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3355⟩,⟨⟨Z980,Z4946,Z980,Z980⟩,⟨(R u99 Z1808 99),Z6119,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2628,(R Z7265 u74 74),Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u85 Z1175 85),Z5353,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u99 Z2014 99),Z6396,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u113 Z2936 113),(R (R Z7488 u13 13) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1199 u119 119),Z5363,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2030,Z6424,Z2030,Z2030⟩,⟨Z2959,Z7499,Z2959,Z2959⟩⟩,⟨⟨Z335,Z4175,Z335,Z335⟩,⟨(R u89 Z1397 89),Z5643,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u99 Z2226 99),Z6857,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R Z3126 u57 57)⟩,⟨⟨Z671,Z4629,Z671,Z671⟩,⟨(R u32 Z1578 32),Z5843,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R (R Z7068 u13 13) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3384⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4981,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z6146,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7272 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3620⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,⟨(R u96 Z1238 96),Z5408,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z6604,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,Z7612,Z2996,Z2996⟩⟩,⟨⟨Z379,Z4283,Z379,Z379⟩,⟨(R u32 Z1430 32),Z5707,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R Z6915 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z747 u13 13),Z4701,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1636 32),Z5868,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),Z7099,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨Z1025,Z5083,Z1025,Z1025⟩,⟨Z1856,(R Z6232 u74 74),Z1856,Z1856⟩,⟨Z2680,Z7371,Z2680,Z2680⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4015,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5506,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2133 u97 97),(R Z6714 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3041,Z7816,Z3041,Z3041⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨(R (R Z1489 u13 13) u25 25),Z5751,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2301,Z6946,Z2301,Z2301⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4794,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5990,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),Z7157,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3501⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5190,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6317 u13 13) u77 77),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u55 Z2789 55),(R (R Z7413 u13 13) u77 77),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3719⟩⟩,⟨⟨⟨Z292,Z4091,Z292,Z292⟩,⟨(R u89 Z1340 89),Z5565,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2176,(R (R Z6783 u13 13) u77 77),Z2176,Z2176⟩,Z3080⟩,⟨⟨(R Z560 u67 67),Z4511,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),Z5791,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2347 u77 77),Z7014,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3327⟩,⟨⟨(R Z931 u81 81),Z4888,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1756,Z6080,Z1756,Z1756⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7201 u13 13) u74 74) u77 77),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3564⟩,⟨⟨(R u85 Z1129 85),Z5325,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u118 Z1966 118),Z6351,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2866 u54 54),(R (R Z7466 u13 13) u77 77),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1209 32),Z5371,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6444,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7539,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4199,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1401 89),Z5649,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2231,Z6868,Z2231,Z2231⟩,Z3134⟩,⟨⟨(R Z694 u13 13),Z4647,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1582 32),Z5849,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R (R Z7075 u13 13) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3395⟩,⟨⟨Z999,Z5014,Z999,Z999⟩,⟨Z1834,Z6164,Z1834,Z1834⟩,⟨Z2661,(R (R Z7297 u13 13) u77 77),Z2661,Z2661⟩,Z3637⟩⟩,⟨⟨⟨Z183,Z3869,Z183,Z183⟩,⟨(R u96 Z1245 96),Z5412,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2105 u9 9),Z6624,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3005,Z7741,Z3005,Z3005⟩⟩,⟨⟨Z403,Z4303,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5715,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6929,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3207⟩,⟨⟨(R Z772 u77 77),Z4717,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1645 96),Z5872,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7105,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3456⟩,⟨⟨Z1030,Z5128,Z1030,Z1030⟩,⟨Z1873,Z6254,Z1873,Z1873⟩,⟨(R u118 Z2774 118),Z7377,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3675⟩⟩,⟨⟨⟨Z257,Z4029,Z257,Z257⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5526,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2138,Z6723,Z2138,Z2138⟩,Z3046⟩,⟨⟨Z531,Z4407,Z531,Z531⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5771,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R Z2317 u13 13),Z6964,(R Z2317 u13 13),(R Z2317 u13 13)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z904 u2 2),Z4816,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),Z7171,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3508⟩,⟨⟨Z1095,Z5200,Z1095,Z1095⟩,⟨Z1946,(R (R Z6322 u13 13) u77 77),Z1946,Z1946⟩,⟨(R u55 Z2796 55),(R (R Z7420 u13 13) u77 77),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3738⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4103,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1359 u74 74),Z5573,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2185 u74 74),(R (R Z6790 u13 13) u77 77),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3101⟩,⟨⟨Z567,Z4555,Z567,Z567⟩,⟨(R u96 Z1547 96),Z5801,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z7034,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩,⟨⟨Z936,Z4904,Z936,Z936⟩,⟨(R Z1760 u97 97),(R Z6102 u74 74),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2558 113),(R Z7212 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3577⟩,⟨⟨(R u118 Z1139 118),Z5335,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R (R Z7472 u13 13) u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3855,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1216 32),Z5376,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z6544,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z7545,Z2985,Z2985⟩⟩,⟨⟨Z354,Z4233,Z354,Z354⟩,⟨Z1413,Z5669,Z1413,Z1413⟩,⟨Z2238,Z6894,Z2238,Z2238⟩,Z3147⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4663,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1602 96),Z5857,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),(R (R Z7081 u13 13) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3417⟩,⟨⟨Z1012,Z5048,Z1012,Z1012⟩,⟨(R u99 Z1845 99),(R Z6178 u74 74),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2672,(R (R Z7304 u13 13) u77 77),Z2672,Z2672⟩,Z3656⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,⟨(R u89 Z1284 89),Z5416,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2110,Z6648,Z2110,Z2110⟩,⟨(R (R Z3020 u51 51) u57 57),Z7747,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4341,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z5735,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R (R Z6933 u13 13) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3258 u119 119)⟩,⟨⟨Z777,Z4733,Z777,Z777⟩,⟨(R u96 Z1649 96),(R Z5962 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z7135,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩,⟨⟨Z1036,Z5167,Z1036,Z1036⟩,⟨Z1891,(R (R Z6293 u13 13) u77 77),Z1891,Z1891⟩,⟨(R u118 Z2778 118),(R (R Z7398 u13 13) u77 77),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3697⟩⟩,⟨⟨⟨Z267,Z4043,Z267,Z267⟩,⟨Z1325,Z5547,Z1325,Z1325⟩,⟨Z2154,Z6734,Z2154,Z2154⟩,Z3052⟩,⟨⟨Z541,Z4419,Z541,Z541⟩,⟨Z1519,Z5780,Z1519,Z1519⟩,⟨Z2332,Z6993,Z2332,Z2332⟩,Z3319⟩,⟨⟨Z920,Z4859,Z920,Z920⟩,⟨(R (R Z1735 u2 2) u50 50),Z6040,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u113 Z2508 113),(R (R (R Z7188 u13 13) u74 74) u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5207,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1954,(R (R Z6338 u13 13) u77 77),Z1954,Z1954⟩,⟨(R u55 Z2807 55),(R (R Z7446 u13 13) u77 77),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3760⟩⟩,⟨⟨⟨Z300,Z4115,Z300,Z300⟩,⟨Z1380,Z5580,Z1380,Z1380⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,Z3107⟩,⟨⟨Z591,Z4579,Z591,Z591⟩,⟨(R u96 Z1558 96),Z5824,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R Z7040 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3351⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4932,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u99 Z1796 99),(R (R Z6110 u13 13) u77 77),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7225 u74 74),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3595⟩,⟨⟨(R u55 Z1166 55),Z5339,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u99 Z2004 99),Z6378,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u113 Z2930 113),(R (R Z7478 u13 13) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨(R u96 Z1229 96),Z5396,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6568,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z7595,Z2991,Z2991⟩⟩,⟨⟨Z366,Z4251,Z366,Z366⟩,⟨(R u32 Z1420 32),Z5697,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z6907 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3156 u117 117)⟩,⟨⟨Z741,Z4673,Z741,Z741⟩,⟨(R u96 Z1606 96),Z5864,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),Z7089,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3427⟩,⟨⟨Z1019,Z5056,Z1019,Z1019⟩,⟨(R u99 Z1851 99),(R Z6212 u74 74),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2676,Z7312,Z2676,Z2676⟩,Z3663⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3975,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u89 Z1292 89),Z5499,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2121,Z6672,Z2121,Z2121⟩,⟨Z3028,Z7801,Z3028,Z3028⟩⟩,⟨⟨Z475,Z4383,Z475,Z475⟩,⟨(R u96 Z1458 96),Z5747,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R (R Z6940 u13 13) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4758,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5974,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),Z7149,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3495⟩,⟨⟨Z1040,Z5183,Z1040,Z1040⟩,⟨Z1899,(R (R Z6298 u13 13) u77 77),Z1899,Z1899⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7405 u13 13) u77 77),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3704⟩⟩,⟨⟨⟨Z286,Z4067,Z286,Z286⟩,⟨(R Z1330 u25 25),Z5561,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2164,(R Z6751 u74 74),Z2164,Z2164⟩,Z3067⟩,⟨⟨Z548,Z4461,Z548,Z548⟩,⟨(R u32 Z1523 32),Z5785,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2343 u77 77),Z7000,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3323⟩,⟨⟨Z924,Z4869,Z924,Z924⟩,⟨Z1750,Z6048,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R (R (R Z7195 u13 13) u74 74) u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3538⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5309,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 Z1958 118),(R (R Z6346 u13 13) u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z7452 u13 13) u77 77),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3764⟩⟩,⟨⟨⟨Z310,Z4135,Z310,Z310⟩,⟨(R u89 Z1388 89),Z5597,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2212,Z6815,Z2212,Z2212⟩,Z3114⟩,⟨⟨(R Z613 u74 74),Z4617,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1573 32),Z5832,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z7053 u13 13) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3357⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4947,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6120,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2645,(R Z7266 u74 74),Z2645,Z2645⟩,Z3616⟩,⟨⟨(R u85 Z1177 85),Z5357,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u99 Z2016 99),Z6398,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7491,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29399 ok29399)
