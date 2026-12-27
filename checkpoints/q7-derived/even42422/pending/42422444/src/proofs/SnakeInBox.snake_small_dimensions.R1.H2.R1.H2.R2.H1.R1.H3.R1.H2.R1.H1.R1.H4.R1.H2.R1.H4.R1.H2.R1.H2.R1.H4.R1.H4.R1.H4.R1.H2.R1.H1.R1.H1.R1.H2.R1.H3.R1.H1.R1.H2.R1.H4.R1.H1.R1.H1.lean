import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s36329 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 1126034055449444402) (lf 90117)) (node (lf 12550791341) (lf 9297870665461944008728) (lf 12550791341) (lf 12550791341)) (node (lf 990904631520952460) (lf 8043681231726390607918) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695729) (lf 111063828299784) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416622757) (lf 8043708241229526974488) (lf 12416622757) (lf 12416622757)) (node (lf 14295916741) (lf 725157614727577612) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393833) (lf 8560172032700990390284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 152835740385304) (lf 927828389891956766) (lf 152835740385304) (lf 152835740385304)) (node (lf 4094074925) (lf 8855419025868775440412) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 1125988427864424474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 9003056021156922195982) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1318945) (lf 1135039055815114819) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 9298122870339612098590) (lf 565315) (lf 565315)) (node (lf 2105553) (lf 1126015366369067090) (lf 2105553) (lf 2105553)) (node (lf 3522841) (lf 1044946175231066148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 115462277791826) (lf 4630814725)) (node (lf 846773498580074636) (lf 9371702677753190219800) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972559) (lf 9371846809433940754486) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867061) (lf 1126015363751493640) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961593105864873598986) (lf 3539325) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802102669479) (lf 7526983236581629083676) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667287) (lf 1044923633632083980) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812229816) (lf 9224479999337111142412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673615371) (lf 918828887084392492) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564735) (lf 9297915704756752678942) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 882796797234806822) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 909818394529021978) (lf 2105593) (lf 2105593))) (node (node (lf 10773096719422698307588) (lf 6862900443329807499280) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111747289221) (lf 7379508369780556333096) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 945832893064773640) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 111061814886438) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 1098993765584830546) (lf 40133852274697)) (node (lf 11745419407) (lf 9371729699350954491928) (lf 11745419407) (lf 11745419407)) (node (lf 16174948557) (lf 8043708259921224646714) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 7231817308207136849932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849055752) (lf 810727101253836816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 7895963154052764991516) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 111060204134414) (lf 14564384969) (lf 14564384969)) (node (lf 13946306040904549089338) (lf 747675606824828942) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 981871590655615122) (lf 1116992771199623222) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292319) (lf 7379517371482252951582) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 17247862834) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 945866982757646362) (lf 3482023) (lf 3482023))) (node (node (lf 10846928735012546469922) (lf 7600878292670588829712) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99135754527527676485861384) (lf 7379535391378320605224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 738675003700232200) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457325) (lf 1098989370893828134) (lf 3457325) (lf 3457325)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 7379535382582227583000) (lf 16174686377) (lf 16174686377)) (node (lf 1089988771796639890) (lf 88520215609352) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684412239320891446) (lf 7231871351402665394188) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12147990681) (lf 1134986279256612880) (lf 12147990681) (lf 12147990681)) (node (lf 67624193450035) (lf 7379535384781250838556) (lf 67624193450035) (lf 67624193450035)) (node (lf 12765696389844770185242) (lf 88521021210650) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727329366109) (lf 8560172033800502018062) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939724) (lf 1117004865827602499) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 8855274911780210950174) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 115462278226002) (lf 761945) (lf 761945)) (node (lf 3244303) (lf 7748380198661611896868) (lf 3244303) (lf 3244303))) (node (node (lf 31338833174537) (lf 8043483061248158040088) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468997) (lf 9298122875837170237480) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 882796790993436680) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 1098986069003108402) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3359055) (lf 1098989372907094084) (lf 548875)) (node (lf 1523886) (lf 6641584554839210524696) (lf 1523886) (lf 1523886)) (node (lf 1504253957957607438) (lf 9297978767246163886132) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 111225898279994892218925104) (lf 1098986069003108360) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 25839664226315) (lf 3162491) (lf 25839664226315) (lf 25839664226315)) (node (lf 16443154597) (lf 7896161310237346398232) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206597) (lf 738678858970333196) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 945866981818122252) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 774711499381112872) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 6346436652957855711262) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 1157532867380150308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114816735) (lf 9076897040647423164430) (lf 17114816735) (lf 17114816735))) (node (node (lf 270353) (lf 5829855753602429288464) (lf 270353) (lf 270353)) (node (lf 11953868503918762827842) (lf 9298140884738121613342) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 876579) (lf 1126027460996972648) (lf 876579) (lf 876579)) (node (lf 3293467) (lf 1126010968523882532) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1351813) (lf 3375457) (lf 127556905697384) (lf 1351813)) (node (lf 11142112670088899641358) (lf 7895981166252251250712) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465169) (lf 9371873831031705026614) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768820) (lf 1126035154961088520) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 135252682408119) (lf 8043492070646436053020) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568621101266) (lf 1157559254048997388) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979499) (lf 7748326143371455447054) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10404224882845128286218) (lf 1135001672419213347) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341883) (lf 7379472335485979164702) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 945847192018108454) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 9002758790178584969242) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 7895918111459421437968) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276696404100) (lf 8043591156435308150824) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1621361844068098120) (lf 1107962482066030600) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211559) (lf 1098969576328544294) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152083120300036) (lf 3342697) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583703085) (lf 7896017195049270280216) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 9150566947541339553850) (lf 16174948497) (lf 16174948497)) (node (lf 134705544077493) (lf 9002704739286475030540) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7674638256168252850316) (lf 900799095143686160) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 7379472334386467536924) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 945844441963970574) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 8560036925811680657422) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1286173) (lf 981886979388424227) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 7896026205547059920926) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 137449758998578) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 1107996569343279130) (lf 3178761) (lf 3178761))) (node (node (lf 100617059377319) (lf 9371765723749927010320) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 8043618178033072422952) (lf 15638077641) (lf 15638077641)) (node (lf 1117020815994978472) (lf 945840589646282760) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506479) (lf 945847188461338662) (lf 3506479) (lf 3506479)))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378131176279400482) (lf 7527172385566955733016) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 48933972369477) (lf 10804936712) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672183) (lf 9002758782482003574796) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295670941) (lf 1134990677303123992) (lf 14295670941) (lf 14295670941)) (node (lf 11585104751533025091610) (lf 8855274910680699322396) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003542139083) (lf 1157532866709061658) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 945866981952339982) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6375596059) (lf 1135020364117164067) (lf 6375596059) (lf 6375596059)) (node (lf 2105535) (lf 7527172388865490616350) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 141302815080552) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 111061680668708) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824421) (lf 6420178589958019465240) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114897932) (lf 8043618180232095678508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845393964) (lf 91266713174024) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3473729) (lf 13556875314) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 945863681135755332) (lf 1204359)) (node (lf 11068532865974057410572) (lf 7527028270378879615000) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448463) (lf 7896107282434980642868) (lf 14027448463) (lf 14027448463)) (node (lf 16846332147) (lf 127556905664520) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863553039) (lf 3277179) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655847) (lf 9372062965723380514840) (lf 3825655847) (lf 3825655847)) (node (lf 1761367) (lf 88520081686540) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 1107996568403755020) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14564139161) (lf 918826688061136936) (lf 14564139161) (lf 14564139161)) (node (lf 12685107357) (lf 6862945487022662680606) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1044925284308811812) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 738675004639838234) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 7526956208386795044880) (lf 1319057) (lf 1319057)) (node (lf 11953868503918561476612) (lf 7600833269868454576168) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443580645) (lf 137449758998636) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 1044925280752042020) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171591) (lf 3490145) (lf 134153975529580) (lf 1171591)) (node (lf 11879702695) (lf 7379481339386699038744) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 9298276005921082507318) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576213) (lf 909805199449767948) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837191354318991) (lf 684626312694005776) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 9371657643955939688476) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 725164211931660302) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 7231862345302922264590) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 87421711769747) (lf 1080962874132160564) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 7379481342685233922078) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1098969579348983846) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 945840589646479386) (lf 3260675) (lf 3260675))) (node (node (lf 125905692565637) (lf 7379454313390888255504) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052487) (lf 9371756729744811786280) (lf 14430052487) (lf 14430052487)) (node (lf 132506789388489) (lf 78068681129992) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326247) (lf 7748515307749944885286) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1812062219) (lf 3309933) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 7600878297068635340824) (lf 11879702701) (lf 11879702701)) (node (lf 1522263958689046594) (lf 9150548940839411433544) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298262528114529304756) (lf 7231862344203410636812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1728659) (lf 954842291477438480) (lf 1728659) (lf 1728659)) (node (lf 12416524441) (lf 8043564128240474112028) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 1098966829294845966) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 9224119712466432475150) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736280076) (lf 954873077803057187) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 9297978755151535980574) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 141300801765444) (lf 14967038159) (lf 14967038159)) (node (lf 3326217) (lf 9002956948562189631514) (lf 3326217) (lf 3326217))) (node (node (lf 100067236446375) (lf 5829873772398985314328) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044953874766045380) (lf 9298059825442386935848) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 68727060930667) (lf 882795691481792520) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 1044926380263669798) (lf 3277107) (lf 3277107)))) (node (node (node (lf 95117487743109) (lf 3228023) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 8043681219631762702360) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200349672429731908) (lf 127554154201096) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 135805995245751) (lf 111060070055948) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087519273106) (lf 837755297094647836) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16845889723) (lf 7896107269240841109532) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066907) (lf 945844442769276954) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606975676) (lf 1107996568537972750) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6375858207) (lf 1117009263874179139) (lf 6375858207) (lf 6375858207)) (node (lf 2105533) (lf 8043681222930297585694) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 141303620386932) (lf 1826977) (lf 1826977)) (node (lf 3211543) (lf 909834887874773028) (lf 3211543) (lf 3211543))) (node (node (lf 128104984289445) (lf 7379409281792660979736) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 7379508373079091216430) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114456239) (lf 107756703334408) (lf 17114456239) (lf 17114456239)) (node (lf 3178821) (lf 1044950569250865202) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 1044942872938086468) (lf 2483101701)) (node (lf 12684992677) (lf 8043537104443686584344) (lf 12684992677) (lf 12684992677)) (node (lf 14966972619) (lf 7822320307239519846454) (lf 14966972619) (lf 14966972619)) (node (lf 16846315731) (lf 137452510461960) (lf 16846315731) (lf 16846315731))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 7986405427) (lf 6641539521041959993372) (lf 7986405427) (lf 7986405427)) (node (lf 7986667603) (lf 111061480079372) (lf 7986667603) (lf 7986667603)) (node (lf 136905775456473) (lf 9002956940865608237068) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50029859676187) (lf 1080956277062393896) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 7822176178857304195102) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1125990077601628196) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 738675008532152346) (lf 1056889) (lf 1056889))) (node (node (lf 1351717) (lf 7379400270195359711248) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 7600842277067709333544) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 747674506507681800) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 1125990074984267812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338245) (lf 3195235) (lf 1126034060818202740) (lf 40133315338245)) (node (lf 12819226767) (lf 7895990173451506008088) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 7896107285733515526202) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 9076437672385918910476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 756683906732064784) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639449) (lf 6715371533333206204444) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 88520215904270) (lf 8120901705) (lf 8120901705)) (node (lf 67627146502203) (lf 738668411462385678) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 120407060603027) (lf 900819985864613942) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 7379508364282998194206) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 17248632882) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 882790196608270362) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682362613892) (lf 7379472327789397770256) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14362935430) (lf 7896026211044618059816) (lf 14362935430) (lf 14362935430)) (node (lf 128108474212521) (lf 78072573444104) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522857) (lf 9224254833649393369126) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42332338626571) (lf 3408241) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686313) (lf 8855256894083166552088) (lf 11879686313) (lf 11879686313)) (node (lf 120410953375891) (lf 88520216551438) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511223) (lf 9002749775282748817420) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295441555) (lf 1080943082922860560) (lf 14295441555) (lf 14295441555)) (node (lf 1531963) (lf 7379517370382741323804) (lf 1531963) (lf 1531963)) (node (lf 67626341195803) (lf 738675009941438490) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084845) (lf 1044913185855258638) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832345243) (lf 1117002666804314179) (lf 14832345243) (lf 14832345243)) (node (lf 1056829) (lf 7600896314765679738910) (lf 1056829) (lf 1056829)) (node (lf 14966972575) (lf 141300398391364) (lf 14966972575) (lf 14966972575)) (node (lf 3293453) (lf 9076897047244492931098) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 6862891440528599253016) (lf 1384489) (lf 1384489)) (node (lf 14631403723) (lf 9298086847040151207976) (lf 14631403723) (lf 14631403723)) (node (lf 59930564993069) (lf 1098968476816801800) (lf 59930564993069) (lf 59930564993069)) (node (lf 3391797) (lf 9224480013630762303526) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552966797) (lf 3342711) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 9371846792941266337816) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785989) (lf 134151224066056) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 1107962482066341900) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 3691241497) (lf 783713201077731358) (lf 3691241497) (lf 3691241497)) (node (lf 4094124085) (lf 8043699236229295472668) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 88521021685786) (lf 138003407855819) (lf 138003407855819)) (node (lf 2089087) (lf 9002956941965119864846) (lf 2089087) (lf 2089087))) (node (node (lf 999887088878043278) (lf 1135026961187029059) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1450145) (lf 7896134291938117009438) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 141304023040122) (lf 1810593) (lf 1810593)) (node (lf 3326231) (lf 9002893903664964468772) (lf 3326231) (lf 3326231))) (node (node (lf 1044931881915957412) (lf 7895918115857467949080) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 990906280989769924) (lf 7527172397661583638574) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139654084542638) (lf 7248166920) (lf 139654084542638) (lf 139654084542638)) (node (lf 3293509) (lf 1126015363751493682) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 945866985576218692) (lf 286725)) (node (lf 12483674284) (lf 9371657641756916432920) (lf 12483674284) (lf 12483674284)) (node (lf 990906280989720716) (lf 9150485876150976970798) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577380161132188991568) (lf 945863679390810120) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7527046286980976582788) (lf 3473785) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 9150512885654113337368) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 725164211797442572) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393817) (lf 9002893890470824935436) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 152837887868952) (lf 981871586225709086) (lf 152837887868952) (lf 152837887868952)) (node (lf 4094074909) (lf 9150566931048665137180) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 747687708901818404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889002893577273406) (lf 9076842997451894620174) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270367) (lf 1135043453861691427) (lf 270367) (lf 270367)) (node (lf 680003) (lf 9371909846634584522782) (lf 680003) (lf 680003)) (node (lf 1712289) (lf 127554154233960) (lf 1712289) (lf 1712289)) (node (lf 3195163) (lf 111061681143844) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3440987) (lf 1098993771356258386) (lf 1155205)) (node (lf 1433647) (lf 6420241640352802766872) (lf 1433647) (lf 1433647)) (node (lf 1695887) (lf 9298077847537477845046) (lf 1695887) (lf 1695887)) (node (lf 66528305913909) (lf 127550597431304) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113809185431687) (lf 3359103) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505322663) (lf 7600770212876601507868) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038163) (lf 88520082161676) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302006923448) (lf 6125012664882062114830) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50029859659787) (lf 927836086473162787) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341815) (lf 9371702681051725103134) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 111061815795750) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 7748380193164053757978) (lf 2105585) (lf 2105585))) (node (node (lf 10773132748219717271556) (lf 7379409277394614468624) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026937276964864197) (lf 7600869298665473605672) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66528037642281) (lf 1044912086343319560) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 945847186716246054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 1108000964973789266) (lf 40134926016521)) (node (lf 3288719401) (lf 6715425574329711493144) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 8043735281518988918842) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461525) (lf 909811796519632908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97316511015053) (lf 819734300642795536) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 8043537106642709839900) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 111061480095758) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 7231871352502177021966) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 981886983952629915) (lf 1135007169977540662) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325175) (lf 7527091324072197799966) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 134151224066098) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 1044946174559977498) (lf 3514795) (lf 3514795))) (node (node (lf 1324083581899038754) (lf 7822239221555506102288) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14027399365) (lf 7600896320263237877800) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664621449416) (lf 84665750994952) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3506477) (lf 1107996570148585510) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 7600896311467144855576) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970819895442) (lf 88521021014024) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1684415537855774774) (lf 909818393589497868) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14295474329) (lf 1143993478645571600) (lf 14295474329) (lf 14295474329)) (node (lf 67624193450011) (lf 7600896313666168111132) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439179) (lf 141297579343898) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 882783599538503694) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 9150422816960100646942) (lf 1564857) (lf 1564857)) (node (lf 1056861) (lf 115462277963858) (lf 1056861) (lf 1056861)) (node (lf 3293455) (lf 747687705345048612) (lf 3293455) (lf 3293455))) (node (node (lf 57727112241161) (lf 9371648634557661675544) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 9372062974519473537064) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408012) (lf 111061814788104) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375425) (lf 1107993268392067122) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1161964990027087876) (lf 3490127) (lf 1107996572161851460) (lf 1161964990027087876)) (node (lf 1417261) (lf 6715371531134182948888) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9371765743541136310324) (lf 14027448523) (lf 14027448523)) (node (lf 16175145169) (lf 1107993268392067080) (lf 16175145169) (lf 16175145169))) (node (node (lf 43431850270731) (lf 3187075) (lf 43431850270731) (lf 43431850270731)) (node (lf 1098981675520925860) (lf 8043744270026546003992) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804037) (lf 738667313360044044) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950943320) (lf 1044946173620453388) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3825410057) (lf 783718698635870248) (lf 3825410057) (lf 3825410057)) (node (lf 8389107741) (lf 6420223629252828135454) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 111061681578020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114816703) (lf 9224470993237368012814) (lf 17114816703) (lf 17114816703))) (node (node (lf 1319071) (lf 6198790635077291409424) (lf 1319071) (lf 1319071)) (node (lf 97926090784102505085681668) (lf 9371927861033094037534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 194620672196642) (lf 134151224066156) (lf 194620672196642) (lf 194620672196642)) (node (lf 3375389) (lf 8560235096289913225252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3408225) (lf 1099005865984163944) (lf 1613957)) (node (lf 11879702695) (lf 6641611576436974796824) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 9371900852629469298742) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 6051171644292049518604) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 783713206245908614) (lf 3473791) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135252279746726) (lf 8855148809891132719132) (lf 135252279746726) (lf 135252279746726)) (node (lf 1777753) (lf 1107974028415385612) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 693632415188598798) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10404368998033204142090) (lf 1135001672419401772) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 8043555122140730982430) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1044926383820439590) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 9076545766473557393434) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 8043492064049366286352) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839556) (lf 8855247895680004816936) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1621357445551554600) (lf 1125976880843948040) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227943) (lf 1107976775717503014) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205152083657170948) (lf 3178861) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288670225) (lf 6863008534118911098904) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 9298140900131284402234) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 9076491715581447454732) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 936845490254913678) (lf 918813493921603600) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416622761) (lf 8043555121041219354652) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 1044923633766301710) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 747675610717143054) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 51129237069837) (lf 1135009369000722467) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 8043600158137004769310) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 111063828299809) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1126010967852793882) (lf 3211529) (lf 3211529))) (node (node (lf 96218610196615) (lf 7379535378184181071888) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638143177) (lf 7822320299542938452008) (lf 15638143177) (lf 15638143177)) (node (lf 1117024664621220008) (lf 1044919782924828680) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162419) (lf 9002956955159259398182) (lf 3162419) (lf 3162419)))) (node (node (node (lf 80999653353768227677749252) (lf 3342709) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1378133375302656034) (lf 7600959361861928157208) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 51132995625029) (lf 107762944606216) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775308983) (lf 9076545758776975998988) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295670917) (lf 711654507528044572) (lf 14295670917) (lf 14295670917)) (node (lf 12685107355) (lf 9150422815860589019164) (lf 12685107355) (lf 12685107355)) (node (lf 121510733373595) (lf 111061009440794) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 1044946173754671118) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882915343) (lf 1135020364117164099) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 7600959365160463040542) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 13557309548) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 945846087204618276) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335525) (lf 6641539518842936737816) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082885) (lf 7822320301741961707564) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734799) (lf 1098969576328445960) (lf 17114734799) (lf 17114734799)) (node (lf 3506497) (lf 134153975529522) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 9798992004) (lf 3277139) (lf 9002956971651933814852) (lf 9798992004)) (node (lf 90673421238059478307602444) (lf 7600815246673852039192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 8043681235024925491252) (lf 14966972619) (lf 14966972619)) (node (lf 16443662547) (lf 13556875272) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603750411) (lf 3309947) (lf 25840603750411) (lf 25840603750411)) (node (lf 4228309043) (lf 6198817663272125448220) (lf 4228309043) (lf 4228309043)) (node (lf 5973401683) (lf 141296639819788) (lf 5973401683) (lf 5973401683)) (node (lf 136905775554793) (lf 1126010966913269772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118759605141657) (lf 927833887450095656) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091067) (lf 7379454321087469649950) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 90170758889508) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 7231862351899992031258) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 7895891089861657165840) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 6641611585233067819048) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1108019659557224564) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 9003056033251550101540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3514795) (lf 135253487173740) (lf 1368199)) (node (lf 12819226791) (lf 7527055291976643887128) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 9372062982216054931510) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 7748272099076415275020) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927837191354310790) (lf 711647908310794256) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655833) (lf 6346436651858344083484) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 738678859104550926) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630683) (lf 909817294212071438) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 102815008792731) (lf 1116991671687995444) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 8043564129339985739806) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1125991177113255974) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 1098962979258777626) (lf 3285391) (lf 3285391))) (node (node (lf 810742502202318980) (lf 7527028265980833103888) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14430101639) (lf 7379517376979811090472) (lf 14430101639) (lf 14430101639)) (node (lf 132506789388457) (lf 882783596853706760) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424553) (lf 8560172046994641551398) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 7822239225953552613400) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157712302146) (lf 9372062992111659581512) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9298276040562678857908) (lf 909817294077853708) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161240211) (lf 963849490866397200) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 6862999529118679597084) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1107974028549603342) (lf 1794139) (lf 1794139)) (node (lf 1135045111048782010) (lf 882783596854001678) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10478164998020239958028) (lf 954873077803057219) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056831) (lf 9371765731446508404766) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 945863684692525124) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 1044919783193903130) (lf 3178765) (lf 3178765))) (node (node (lf 95668787273862) (lf 6198808653873847435288) (lf 95668787273862) (lf 95668787273862)) (node (lf 120410416455883) (lf 7896125290236420390952) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722712141) (lf 111061680553992) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309875) (lf 9076843010646034153510) (lf 3309875) (lf 3309875)))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864371) (lf 8855337958876459368472) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262711230532) (lf 141302814277640) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 945832893065084940) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954862087250788484) (lf 918820090991370268) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16845856923) (lf 8043681221830785957916) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356811) (lf 945840592800858138) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345000124) (lf 1126010967047487502) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 1135023662652096547) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 9150485867354883948574) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 135253487526006) (lf 1810649) (lf 1810649)) (node (lf 3227927) (lf 7748515306650433257508) (lf 3227927) (lf 3227927))) (node (node (lf 128105521160357) (lf 7526983234382605828120) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793849485) (lf 8043618181331607306286) (lf 121509793849485) (lf 121509793849485)) (node (lf 17047617742) (lf 13556400136) (lf 17047617742) (lf 17047617742)) (node (lf 3195205) (lf 115455969345586) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 9003056050843736145988) (lf 4630585349)) (node (lf 11611185293) (lf 8855193843688383250456) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 7896107283534492270646) (lf 122609439694991) (lf 122609439694991)) (node (lf 1126035163149394130) (lf 1044950569250865160) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9961448981879765196810) (lf 3416479) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4228309031) (lf 6715326497336932417564) (lf 4228309031) (lf 4228309031)) (node (lf 7986733143) (lf 141300801306636) (lf 7986733143) (lf 7986733143)) (node (lf 136905775456441) (lf 9076842996352382992396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 32437539397643) (lf 1116985074618228776) (lf 32437539397643) (lf 32437539397643)) (node (lf 12684992669) (lf 7895963155152276619294) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1157562554194542628) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 9076536759274302636058) (lf 1056881) (lf 1056881))) (node (node (lf 29140078370853) (lf 8043483056850111528976) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 7895990182247599030312) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 76969169485832) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 9076897052742051069988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666164741) (lf 3228003) (lf 1126035160329830518) (lf 22541666164741)) (node (lf 1564847) (lf 8043564126041450856472) (lf 1564847) (lf 1564847)) (node (lf 16174948559) (lf 8043681238323460374586) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 6051225687487578062860) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361898505) (lf 774698303698001936) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 6862945485923151052828) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 141296774037518) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041455445885018) (lf 9002749776382260445198) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120409073885339) (lf 927841584031490102) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 7896017198347805163550) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 115459526115378) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 9002893898167406329882) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049348) (lf 7527046280379342618640) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14362984582) (lf 8043600163634562908200) (lf 14362984582) (lf 14362984582)) (node (lf 136905372803273) (lf 1098956382188716040) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375405) (lf 945866983562952742) (lf 3375405) (lf 3375405)))) (node (node (node (lf 42334217674763) (lf 3441009) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879686289) (lf 9150404799263056248856) (lf 11879686289) (lf 11879686289)) (node (lf 133605092909203) (lf 17247862817) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440148023) (lf 9076536751577721241612) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990675) (lf 1116971880478433296) (lf 12147990675) (lf 12147990675)) (node (lf 33539064487963) (lf 7896026204447548293148) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072694811) (lf 1157515274522755098) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084829) (lf 1098956382189010958) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572230797) (lf 1135017065582231619) (lf 121506572230797) (lf 121506572230797)) (node (lf 466993) (lf 7822257243650597011486) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 1098986072023400516) (lf 17114587295) (lf 17114587295)) (node (lf 3326221) (lf 747687701452734500) (lf 3326221) (lf 3326221))) (node (node (lf 22542605918217) (lf 7379400274593406222360) (lf 22542605918217) (lf 22542605918217)) (node (lf 14631420107) (lf 7896161319033439420456) (lf 14631420107) (lf 14631420107)) (node (lf 68727060930637) (lf 1107975676205760520) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 111063828299826) (lf 3424565) (lf 3424565)))) (node (node (node (lf 774704907479523460) (lf 3375481) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363464596172608782372) (lf 7600977376260437671960) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 134705007206611) (lf 141303619682312) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 1125976880844259340) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 5838725145) (lf 819741998096760862) (lf 5838725145) (lf 5838725145)) (node (lf 4094124077) (lf 8043708243428550230044) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 1098966830100152346) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728991) (lf 9076743918260092289038) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 999903581619609754) (lf 1144034160575987747) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105521) (lf 8043708244528061857822) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 1044950573076250706) (lf 1777873) (lf 1777873)) (node (lf 3424537) (lf 9076680879959936892964) (lf 3424537) (lf 3424537))) (node (node (lf 1044936279962468516) (lf 8043492068447412797464) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8117504253868195217548) (lf 7600959373956556062766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17047339182) (lf 134148203626504) (lf 17047339182) (lf 17047339182)) (node (lf 3342661) (lf 127550597431346) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 1044946177378549828) (lf 548869)) (node (lf 1425580) (lf 6346436649659320827928) (lf 1425580) (lf 1425580)) (node (lf 1695823) (lf 7379517383576880857140) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 1044942872669356040) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 9298086838244058185752) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771141) (lf 693631317086257164) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393785) (lf 9076680866765797359628) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 152837888065560) (lf 1080950779504255006) (lf 152837888065560) (lf 152837888065560)) (node (lf 8389107765) (lf 9298140883638609985564) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 90170758414372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889002893308837950) (lf 1098956382189486094) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270365) (lf 1135043453861691459) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 8855419026968287068190) (lf 1613893) (lf 1613893)) (node (lf 9445732885817342951584) (lf 141302814310504) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244315) (lf 1098989370759610404) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 1108000970611015762) (lf 11074117765)) (node (lf 26941189316623) (lf 7379472332187444281368) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 9371864823832450269238) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 1108019656671526920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 104465954168998) (lf 7822131141761518780444) (lf 104465954168998) (lf 104465954168998)) (node (lf 16577650899) (lf 141296640294924) (lf 16577650899) (lf 16577650899)) (node (lf 9445854496202495295672) (lf 693632411296284686) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738740763) (lf 1080958476085461027) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 6715389548831227346974) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 111061815533606) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 8560036932408750424090) (lf 3162371) (lf 3162371))) (node (node (lf 10773132750418740527108) (lf 7526983229984559317008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284611965060) (lf 7822230227550390878248) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62129453998121) (lf 76973061799944) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 1044926379994791974) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 1099005860212736104) (lf 40134926082057)) (node (lf 3288719377) (lf 7379508360984463310872) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 8043744288718243676218) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461493) (lf 7748326142271943819276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 792721505079378060) (lf 819734301515366416) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416639145) (lf 9150341751067296202780) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 111060204920846) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857179) (lf 909818393723715598) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 981886983818403986) (lf 1144014369366392867) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 7600878300367170224158) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 135250735710258) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 111061010055194) (lf 3547567) (lf 3547567))) (node (node (lf 1324087979945549858) (lf 7896026197850478526480) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14564270277) (lf 7822257249148155150376) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621449384) (lf 882790193923571720) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359023) (lf 1126010968658100262) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 7896044216647034552344) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113170) (lf 90170758299656) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775538391) (lf 7748380185467472363532) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295670937) (lf 711652308504789016) (lf 14295670937) (lf 14295670937)) (node (lf 67623924949019) (lf 7822257242551085383708) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 882794047985975322) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 9076680867865308987406) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2080595983) (lf 1080977167783411747) (lf 2080595983) (lf 2080595983)) (node (lf 1564849) (lf 9297996769550045495326) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 141301338685522) (lf 1056857) (lf 1056857)) (node (lf 3375377) (lf 9076545771971115532324) (lf 3375377) (lf 3375377))) (node (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625468941) (lf 9371765739143089799212) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314407980) (lf 945847186716147720) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408193) (lf 115462277578802) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1126010970671366212) (lf 1106053)) (node (lf 59926403915789) (lf 6862945483724127797272) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 8043618184630142189620) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011328954544) (lf 1126007667169984520) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 9150548914451132366872) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 1157515273583230988) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950812216) (lf 111060070531084) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5972893705) (lf 819747495654899752) (lf 5972893705) (lf 5972893705)) (node (lf 12685107381) (lf 6641584558137745408030) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 141300801503268) (lf 1810525) (lf 1810525)) (node (lf 17114783967) (lf 9224480000436622770190) (lf 17114783967) (lf 17114783967))) (node (node (lf 1319069) (lf 6715299469142098378768) (lf 1319069) (lf 1319069)) (node (lf 11953832472922519257092) (lf 9372062969021915398174) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990885) (lf 141303619682412) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 945846088949710884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 1108013065238921320) (lf 13221798021)) (node (lf 11879702671) (lf 6715398552731947221016) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 9371909859828724056118) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 6124958620587021942796) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927828394321764486) (lf 3506559) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135252682399910) (lf 9150296715071022415900) (lf 135252682399910) (lf 135252682399910)) (node (lf 5973401685) (lf 1157560353560641548) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 6125057700878335901710) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404369013426366930954) (lf 819750794189783086) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 9297933719155262193694) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 91270270517286) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 882790193923768346) (lf 3227907) (lf 3227907))) (node (node (lf 125906229469349) (lf 9297870661063897497616) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430101705) (lf 9150395800859894513704) (lf 14430101705) (lf 14430101705)) (node (lf 1621361843598065704) (lf 738668406630367240) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260711) (lf 1125991174495420454) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 7379517368183718068248) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 9371927876426256826426) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618382004) (lf 6125057699778824273932) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 936845490254913676) (lf 927820693310300176) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416622745) (lf 6862972507520915324956) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 88520216379406) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513306) (lf 9002758783581515202574) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10478020867438799962124) (lf 1144016568389681187) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516157) (lf 8855256897381701435422) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 111063829061700) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 8560235090792355086362) (lf 3227913) (lf 3227913))) (node (node (lf 100616656707719) (lf 8043618164838932889616) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 7896107275837910876200) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 747687700647411720) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195187) (lf 9076743931454231822374) (lf 3195187) (lf 3195187)))) (node (node (node (lf 81000833945388945089052676) (lf 3162487) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1378133375436873762) (lf 7822320290746845429784) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 64327135158341) (lf 13557309448) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421719) (lf 9224119711366920847372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 810733705035399300) (lf 774704902311346204) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16845873339) (lf 9297996768450533867548) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066955) (lf 111061480194074) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245757) (lf 111060204748814) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4228112399) (lf 1080980466318344259) (lf 4228112399) (lf 4228112399)) (node (lf 1548465) (lf 7822320294045380313118) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 17248632940) (lf 1827025) (lf 1827025)) (node (lf 3490065) (lf 90167201644580) (lf 3490065) (lf 3490065))) (node (node (lf 128104447402149) (lf 6715326495137909162008) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 7896107278036934131756) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734767) (lf 1107976775717404680) (lf 17114734767) (lf 17114734767)) (node (lf 3522881) (lf 135253487173682) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1089541) (lf 3293523) (lf 9076743947946906239044) (lf 1089541)) (node (lf 11879686309) (lf 7822176175558769311768) (lf 11879686309) (lf 11879686309)) (node (lf 1695947) (lf 7379535399074901999670) (lf 1695947) (lf 1695947)) (node (lf 16846348531) (lf 134153975529480) (lf 16846348531) (lf 16846348531))) (node (node (lf 43432789794827) (lf 3342715) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691405351) (lf 6346391615862070296604) (lf 3691405351) (lf 3691405351)) (node (lf 7986683991) (lf 882794047046451212) (lf 7986683991) (lf 7986683991)) (node (lf 136905775554777) (lf 8560235083095773691916) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269787) (lf 954855485616750627) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 7527028273677414498334) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 141298250907684) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 909817295017377818) (lf 1056895) (lf 1056895))) (node (node (lf 319523) (lf 5829873768000938803216) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 6715398561528040243240) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1126035157578367094) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 1098968476817391652) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 137452510462060) (lf 13745036271621)) (node (lf 11745419407) (lf 7600842268271616311320) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 9372080996614564446262) (lf 7583965201) (lf 7583965201)) (node (lf 134706483601589) (lf 639588120148426764) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187857) (lf 711647910458277904) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 6420223628153316507676) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 747686058359308302) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630651) (lf 7748371179367729233934) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 120407194837147) (lf 1135006070465912884) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 6715425577628246376478) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 107762944606258) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 909834887203684378) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682631073957) (lf 7895963147455695224848) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14362984648) (lf 7600878305864728363048) (lf 14362984648) (lf 14362984648)) (node (lf 136904835899593) (lf 111060203978760) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457321) (lf 9002893904764476096550) (lf 3457321) (lf 3457321)))) (node (node (node (lf 15944059559947) (lf 3285391) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702673) (lf 7896026202248525037592) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157846519874) (lf 9298122900026426048596) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2023543) (lf 7748371178268217606156) (lf 2023543) (lf 2023543))) (node (node (lf 10537345171) (lf 981863889644314640) (lf 10537345171) (lf 10537345171)) (node (lf 16711622809) (lf 8043591149838238384156) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 1125988427059118094) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052310303523002) (lf 111060204273678) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10537361549) (lf 981894675969933379) (lf 10537361549) (lf 10537361549)) (node (lf 499769) (lf 7379535385880762466334) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 1044942876494856260) (lf 14967038111) (lf 14967038111)) (node (lf 3195149) (lf 1098962979259252762) (lf 3195149) (lf 3195149))) (node (node (lf 100066833784966) (lf 6420169582758764707864) (lf 100066833784966) (lf 100066833784966)) (node (lf 119860593524939) (lf 7822347321140702724136) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792478797) (lf 945846087204503560) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326259) (lf 1107976775717978150) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552868493) (lf 3277175) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834789) (lf 9150485864056349065240) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311307530437) (lf 10805411848) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822294) (lf 76973062111244) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 954862087519223940) (lf 1134992876326117404) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1126004373065261210) (lf 9150485866255372320796) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 1157540563290570778) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606779068) (lf 8560235084195285319694) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 122608365592731) (lf 1135023662652096579) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515681) (lf 9298059819944828796958) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 141303754604662) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 8560172045895129923620) (lf 3277079) (lf 3277079))) (node (node (lf 828759099802173604) (lf 7600770210677578252312) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912724033677) (lf 9297996778346138517550) (lf 114912724033677) (lf 114912724033677)) (node (lf 17047617710) (lf 115454224252936) (lf 17047617710) (lf 17047617710)) (node (lf 3227973) (lf 1098993765584617522) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 2483134469) (lf 3539285) (lf 9076897070334237114436) (lf 2483134469)) (node (lf 12684992653) (lf 9150341748868272947224) (lf 12684992653) (lf 12684992653)) (node (lf 13893197967) (lf 8043681236124437119030) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 115455969345544) (lf 2007157) (lf 2007157))) (node (node (lf 9961593097067841052682) (lf 3473789) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7986470967) (lf 6862900449926877265948) (lf 7986470967) (lf 7986470967)) (node (lf 14564384979) (lf 945844441829752844) (lf 14564384979) (lf 14564384979)) (node (lf 136905641238745) (lf 1098955282677858316) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50029725442059) (lf 1134999473396146216) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091053) (lf 8043537107742221467678) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 91262820859937) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 747682203894595610) (lf 2105599) (lf 2105599))) (node (node (lf 29139809902597) (lf 6198817656675055681552) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907571875973) (lf 9150368779262130241576) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099005867796758692) (lf 882782497342062600) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195173) (lf 9224480012531250675748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852209157) (lf 3260771) (lf 1044950569519480914) (lf 40133852209157)) (node (lf 1433743) (lf 9150368770466037219352) (lf 1433743) (lf 1433743)) (node (lf 14027448465) (lf 9150485882748046737466) (lf 14027448465) (lf 14027448465)) (node (lf 136905641205973) (lf 6125012663782550487052) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907429036952849072140) (lf 774698305241579536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 7379454319987958022172) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 882794047180668942) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445884986) (lf 9076536752677232869390) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 120409073901723) (lf 981884780365242422) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 8043591150937750011934) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 127554154201138) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 9076680874462378754074) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 7379508356586416799760) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9150404808059149271080) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 1107963581577674760) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 1044946175365283878) (lf 3391789) (lf 3391789)))) (node (node (node (lf 15944059559941) (lf 3457393) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686381) (lf 9297978751853001097240) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954121427) (lf 137449759055994) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69826975031351) (lf 9224110704167666089996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474323) (lf 1116971880478695440) (lf 14295474323) (lf 14295474323)) (node (lf 67624059232283) (lf 8043600157037493141532) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765570287955625000986) (lf 747686059164614682) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 68727732084797) (lf 909834886398377998) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12684861581) (lf 1144024264971190339) (lf 12684861581) (lf 12684861581)) (node (lf 1056825) (lf 7896044219945569435678) (lf 1056825) (lf 1056825)) (node (lf 778329) (lf 1126007669787672644) (lf 778329) (lf 778329)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383))) (node (node (lf 57727112241189) (lf 7600761203478323494936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 8043744278822639026216) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1125990074983677960) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 945863679390810162) (lf 3359035) (lf 3359035)))) (node (node (node (lf 918820095555379332) (lf 3408249) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11363716799950966136882) (lf 7822347312344609701912) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804051) (lf 135250735710216) (lf 14832804051) (lf 14832804051)) (node (lf 1144050111280234678) (lf 909834886264160268) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5838921753) (lf 837756396606275614) (lf 5838921753) (lf 5838921753)) (node (lf 4094124061) (lf 8043735265026314502172) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 1107974029354909722) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893577470046) (lf 9224317870850037137422) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 8191210140627843104910) (lf 1117024657037197379) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105505) (lf 8043735266125826129950) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 115459526328402) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 9224254832549881741348) (lf 3473689) (lf 3473689))) (node (node (lf 1044936280432255142) (lf 8855148807692109463576) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 936861435992506508) (lf 7822320302841473335342) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 135247849472008) (lf 1974385) (lf 1974385)) (node (lf 3457353) (lf 1108013059601662002) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286731) (lf 3490125) (lf 111063828627524) (lf 286731)) (node (lf 1523884) (lf 6420223625954293252120) (lf 1523884) (lf 1523884)) (node (lf 183624750727247) (lf 7896026217641687826484) (lf 183624750727247) (lf 183624750727247)) (node (lf 13577380161131920359472) (lf 107759387836424) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17043571204107) (lf 3539321) (lf 17043571204107) (lf 17043571204107)) (node (lf 12685058213) (lf 9371873814539030609944) (lf 12685058213) (lf 12685058213)) (node (lf 14564368581) (lf 1157509776025010188) (lf 14564368581) (lf 14564368581)) (node (lf 66528306077785) (lf 9224254819355742208012) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 152837888065566) (lf 1134993975838007326) (lf 152837888065566) (lf 152837888065566)) (node (lf 4094009373) (lf 9371927859933582409756) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 882795697723179044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114816759) (lf 1107963581578444814) (lf 17114816759) (lf 17114816759))) (node (node (lf 270361) (lf 1144052852273938467) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 9150566932148176764958) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 1157559260223012968) (lf 876611) (lf 876611)) (node (lf 3277083) (lf 1107996570014367780) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1126015369120530514) (lf 13221601413)) (node (lf 1360121175547961358) (lf 7600833261072361553944) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 7583965263) (lf 7896134305132256542774) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768852) (lf 1126034055449444360) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 7895918118056491204636) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577716439) (lf 1098966829160628236) (lf 16577716439) (lf 16577716439)) (node (lf 2056315) (lf 909811796653850638) (lf 2056315) (lf 2056315))) (node (node (lf 50031738707979) (lf 1116987273641484332) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341791) (lf 6862963501421172195358) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 141300801519654) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 747682207786909722) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 7600770206279531741200) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 7896017203845363302440) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500509225) (lf 1098955282677071880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 91266713272358) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205143287027277828) (lf 3309929) (lf 1126034055449444460) (lf 9740205143287027277828)) (node (lf 3288702993) (lf 7600869289869380583448) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 8855419042361449857082) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 693631315676971020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 936836693155233932) (lf 837748699420712976) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416639129) (lf 9297915703657241051164) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 141300801323022) (lf 14564368585) (lf 14564368585)) (node (lf 140204578857147) (lf 7748380186566983991310) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 981886983952621714) (lf 1144014369366499382) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 7822239229252087496734) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 141303753916466) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 1098989370088521754) (lf 3383707) (lf 3383707))) (node (node (lf 1324087980348203042) (lf 8043600150440423374864) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 15638012101) (lf 7896044225443127574568) (lf 15638012101) (lf 15638012101)) (node (lf 1080992018976014504) (lf 111061009383432) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457327) (lf 8560235097389424853030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42333143932933) (lf 3277173) (lf 42333143932933) (lf 42333143932933)) (node (lf 11289668611578937106466) (lf 8043618169236979400728) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1744981) (lf 91270269943816) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 747674511205515276) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14295474309) (lf 756688304778575896) (lf 14295474309) (lf 14295474309)) (node (lf 94905178124558541550665754) (lf 8043618171436002656284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439131) (lf 882790198017556506) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 9224254820455253835790) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4228112411) (lf 1080977167783411779) (lf 4228112411) (lf 4228112411)) (node (lf 1564833) (lf 9371783745845017919518) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 127556906131560) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 882795691481907236) (lf 3408145) (lf 3408145))) (node (node (lf 89464347826477860678565896) (lf 6346391613663047041048) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12249052440094493409292) (lf 7379535393577343860780) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13429734148749316948012) (lf 1044926379994693640) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3440961) (lf 127556905664562) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 8560235113882099269700) (lf 1204357)) (node (lf 11068316686594672459788) (lf 7379454317788934766616) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1712335) (lf 7822320306140008218676) (lf 1712335) (lf 1712335)) (node (lf 16577896691) (lf 115462277578760) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789811215) (lf 3244411) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655859) (lf 9371909843336049639448) (lf 3825655859) (lf 3825655859)) (node (lf 9003002018649834406084) (lf 747686058225090572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445145505848) (lf 1098989369148997644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774792) (lf 900812289283219496) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107373) (lf 6715371534432717832222) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 945846092506480676) (lf 6241869909) (lf 6241869909)) (node (lf 17114783935) (lf 6125057707475405668378) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319065) (lf 7379382255796850196496) (lf 1319065) (lf 1319065)) (node (lf 11953868501719538221060) (lf 7379472340983537303592) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1982692) (lf 135250735710316) (lf 1982692) (lf 1982692)) (node (lf 3440925) (lf 9224317882944665042980) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 1126027463748436072) (lf 11208351879)) (node (lf 1450159) (lf 6862972505321892069400) (lf 1450159) (lf 1450159)) (node (lf 5436448785) (lf 9372026953419035902006) (lf 5436448785) (lf 5436448785)) (node (lf 136905641320629) (lf 639588116256112652) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 927837190414786694) (lf 3539327) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1515577) (lf 9297870667660967264284) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 1125988426924900364) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002907) (lf 738668407570071566) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10404369013426501148682) (lf 1135002771931029550) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 6862972508620426952734) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 141298385125414) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 111061009580058) (lf 3252619) (lf 3252619))) (node (node (lf 125906229502117) (lf 6715371526736136437776) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181575) (lf 9297969753449839362088) (lf 13893181575) (lf 13893181575)) (node (lf 136905372803301) (lf 747675606019325960) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 909834888008990758) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1812045835) (lf 3260781) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 7527091320773662916632) (lf 7583703057) (lf 7583703057)) (node (lf 12470404365078758056002) (lf 9150539933640156676168) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9150688575524852891828) (lf 738667308058443788) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1269907) (lf 927820693310562320) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 7379481341585722294300) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 141296774512654) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513274) (lf 9076545759876487626766) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10478164982626875817996) (lf 927851479636181059) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516153) (lf 9150404802561591132190) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 111063828799556) (lf 14967070879) (lf 14967070879)) (node (lf 3293449) (lf 945840591391571994) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 7527172381168909221904) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 9150485872852442087464) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255283307) (lf 90163309215752) (lf 8255283307) (lf 8255283307)) (node (lf 3227955) (lf 9224317884044176670758) (lf 3227955) (lf 3227955)))) (node (node (node (lf 81000834017446539126980612) (lf 3211639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 7896107267041817853976) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 115459526115336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310421687) (lf 882782497342373900) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 954848893111255172) (lf 819740898585133084) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12819325083) (lf 9371783744745506291740) (lf 12819325083) (lf 12819325083)) (node (lf 138003676356819) (lf 111061010227226) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606975708) (lf 1098989369283215374) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6375596047) (lf 1117009263874179107) (lf 6375596047) (lf 6375596047)) (node (lf 1548449) (lf 7896107270340352737310) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 134153975898228) (lf 2105567) (lf 2105567)) (node (lf 3522833) (lf 1107975676205875236) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160359) (lf 6862900447727854010392) (lf 128105521160359) (lf 128105521160359)) (node (lf 121509793849541) (lf 9150485875051465343020) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174932143) (lf 1125991174495322120) (lf 16174932143) (lf 16174932143)) (node (lf 3547567) (lf 137452510462002) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 872488965) (lf 3342675) (lf 9224317900536851087428) (lf 872488965)) (node (lf 11879686285) (lf 7895963151853741735960) (lf 11879686285) (lf 11879686285)) (node (lf 13893197967) (lf 8043618185729653817398) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 135253487173640) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863536651) (lf 3375485) (lf 43433863536651) (lf 43433863536651)) (node (lf 65424633258023) (lf 6420178592157042720796) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054867) (lf 1157532865769537548) (lf 6376054867) (lf 6376054867)) (node (lf 136905775554745) (lf 945832894810177548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 32437673631771) (lf 963862685005930536) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 7600815249972386922526) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1098968479837356068) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 7748371185964799000602) (lf 1056893) (lf 1056893))) (node (node (lf 417827) (lf 6862891436130552741904) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 7379481348182792060968) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 738667307118723080) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 1107975676206350372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541129293829) (lf 3162467) (lf 1108019662308687988) (lf 22541129293829)) (node (lf 1433767) (lf 7822203197156533583896) (lf 1433767) (lf 1433767)) (node (lf 14027448525) (lf 7822320309438543102010) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028069) (lf 9002650696090946486284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 756683904920084496) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 6641584557038233780252) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 1157516373229092878) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 8560027918612425900046) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102814874558611) (lf 837769590745808950) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 6862999530218191224862) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 13557309490) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 7748515301152875118618) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284316102788) (lf 9297915697060171284496) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13826064518) (lf 7822239234749645635624) (lf 13826064518) (lf 13826064518)) (node (lf 136904835899561) (lf 945833992576417800) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506473) (lf 9076680881059448520742) (lf 3506473) (lf 3506473)))) (node (node (node (lf 24740152582155) (lf 3375473) (lf 24740152582155) (lf 24740152582155)) (node (lf 16174686383) (lf 8043600154838469885976) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 88520082333708) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 738667311950757900) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147957907) (lf 1080943082922598416) (lf 12147957907) (lf 12147957907)) (node (lf 9150418326558640242840) (lf 6863008536317934354460) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905947) (lf 738678859909857306) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 945833992576712718) (lf 2072701) (lf 2072701))) (node (node (lf 12684861595) (lf 1080973869248479299) (lf 12684861595) (lf 12684861595)) (node (lf 499761) (lf 7527109338470707314718) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 107762944933956) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 1125984577426128922) (lf 3244301) (lf 3244301))) (node (node (lf 100067236438150) (lf 6715317487938654404632) (lf 100067236438150) (lf 100067236438150)) (node (lf 13826097355) (lf 9150512894450206359592) (lf 13826097355) (lf 13826097355)) (node (lf 68726792478765) (lf 90167201529864) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375413) (lf 9076897053841562697766) (lf 3375413) (lf 3375413)))) (node (node (node (lf 112711552835717) (lf 3309943) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325524299827) (lf 9298059816646293913624) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368595) (lf 17247862792) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371822262) (lf 1098955282677383180) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 954862087519273092) (lf 756691603313459230) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1548349) (lf 9371846795140289593372) (lf 1548349) (lf 1548349)) (node (lf 138003676356763) (lf 1044923634571608090) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153060609204125884) (lf 945833994321805326) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 855771900802187406) (lf 1135026961187029027) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105529) (lf 8043699237328807100446) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 137452510781562) (lf 2105565) (lf 2105565)) (node (lf 3293463) (lf 882795694166409252) (lf 3293463) (lf 3293463))) (node (node (lf 8560118009301034123428) (lf 7822131139562495524888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793800333) (lf 9371783754641110941742) (lf 121509793800333) (lf 121509793800333)) (node (lf 16107815086) (lf 127550328553480) (lf 16107815086) (lf 16107815086)) (node (lf 3260741) (lf 1108000964973576242) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 4630618117) (lf 3359067) (lf 1044950575827714130) (lf 4630618117)) (node (lf 103915460010125) (lf 9297915701458217795608) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 9150485880549023481910) (lf 1827023) (lf 1827023)) (node (lf 68727597867093) (lf 1098993765584617480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593105863934074890) (lf 3506557) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7986405415) (lf 7379409283991684235292) (lf 7986405415) (lf 7986405415)) (node (lf 135804250415315) (lf 1157540562351046668) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 1125976880844734476) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738724379) (lf 819749694678155308) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 9150341752166807830558) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 91270270042150) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 7231871359099246788634) (lf 2105597) (lf 2105597))) (node (node (lf 10773132750418941878306) (lf 6715326490739862650896) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 125908377247941) (lf 6715425583125804515368) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 111060069744648) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 882796790993535014) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 9224416987425234813010) (lf 22541666230281)) (node (lf 12819226791) (lf 9297942723055982067736) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 8043699252721969889338) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205941) (lf 693631311784656908) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 82209907429036952849072136) (lf 783705504496336912) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 7600815248872875294748) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 1157532865903755278) (lf 14564384981) (lf 14564384981)) (node (lf 13946297033705294348346) (lf 9224110705267177717774) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 837756402579759250) (lf 1080963973643788342) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 6863008537417445982238) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 10805411890) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 9224254827052323602458) (lf 3449251) (lf 3449251))) (node (node (lf 10846928735012546469922) (lf 7379517363785671557136) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57729259970569) (lf 9371765736944066543656) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 1125977980355592200) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440941) (lf 111061815361574) (lf 3440941) (lf 3440941)))) (node (node (node (lf 42332338626565) (lf 3482023) (lf 42332338626565) (lf 42332338626565)) (node (lf 11879653521) (lf 9371765728147973521432) (lf 11879653521) (lf 11879653521)) (node (lf 981902380739747986) (lf 88520081375240) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684415537923153974) (lf 747674507313201164) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14295670931) (lf 1134986279256350736) (lf 14295670931) (lf 14295670931)) (node (lf 34638576115739) (lf 9371765730346996776988) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 1157516374034399258) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 7748515294555805351950) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832345229) (lf 927853678659469347) (lf 14832345229) (lf 14832345229)) (node (lf 96718788214909369626001440) (lf 8043618172535514284062) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 115462277578785) (lf 778321) (lf 778321)) (node (lf 3211535) (lf 909818395200110628) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663433) (lf 7895909108658213191704) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 9150548923247225389096) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 91262820859912) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 1044942872669356082) (lf 3506491) (lf 3506491)))) (node (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716799950966136868) (lf 7896134288639582126104) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 137449758998536) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 7748515293456293724172) (lf 2039929) (lf 2039929))) (node (node (lf 5838921759) (lf 900806791725080606) (lf 5838921759) (lf 5838921759)) (node (lf 8389107771) (lf 8043744272225569259548) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 1157560354500165658) (lf 138003407790235) (lf 138003407790235)) (node (lf 14093889002893577470014) (lf 1044913186124136462) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 999903581619609742) (lf 1135039055815114787) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445588753034933305504) (lf 8043744273325080887326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 1098993768604794962) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 945866983428735012) (lf 3490073) (lf 3490073))) (node (node (lf 1044936280432255140) (lf 9150296712871999160344) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 990906280989769868) (lf 7896107279136445759534) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722695761) (lf 137447141163016) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539273) (lf 134148204101682) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p36329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c28d87192163054c3c6878f0e7a1cfc415881b219a11c268dc14902ca045401c8035006e02e40c480b5010a005c00c801521fa01ec03e8d1b055e0d8c1b5837721d6442c4f282cb058a27ac4f6830321e6438c10089e9065643548588a0104fe187486f50f3860643ca885c2af059a0b4416382d521ea2c4458f8b0f161a08041818b0b065603648588b190c4609fa68dc0b5029201f403d8011031202148768d1b06ca436c4f2821b03ea08cc0eb9109866e0822880c43f01ee131c1c983d10b72163a86dc7332202035c26783031671346e0a48115042e087410d90db03fe441c4f885b91a36163c30c861121f603dc263852b0726123a68dcd191a360dfa883c18f0e6615f41bf51018e66035c06c84cf09a22ce45b68b730576146c311815304fe1e3c44087daa1fb05240b28115007200d401b80b9016a021400d80170032005403d90fd06c643ac88090f8a20718542c7510183120b4487a8b11162608040098b0b01220ebc58b50fd829202d403d821b043a085c03e811503120214876910306420d9c1b490fd13ca27c400981f503fe16e42e081cd13fe27b415a90d52202280287ec14900f6086c10b873321fa132c26780f5162643ec0ff91058b22163a881c14921b607d40ff90f113e2004c2dc85c1039a072c4ff89ed1cf20ad419590d514021c7c880c53121be1bd487fc6110b1d43b608a8085031605dc08a90e7023e43b287ec58d02921ccc2b584cb099e05e407a8b13075201ec0d390fb0c223df287dc1a7062a0a2a87cc9e521ef0b2c07650f585fa0abc16682d1058e2c3458790f384ca0c8c858827aa1e3063c399857d0996133c07a8b1321df0c5412c837ea1db0d9c0428179068a15ac2a785590e6628ec0488a80a1d7062c0bb50e9898e10fc1c983d0a1cf0d9c042817906760d142b585590e6643965318091145d438e58882d113dd43863c9835f0e861faa86fc5310ded437650f811317a1436e868817706fe27942be8732a1a3062c0c789e4a17f00cc00950a7850207ac0dc4e799662044c4f44c93a14e1dc2596c4cb0e651dd60f4837e8227063c26781128e67063c089469583160cec0bb42918292059401a80370172062400d801700320054399877521a242fc73c8e4f1cde1a542cd858f0c2e39cc26d82910446082416c8e750b9e1b646494291802e42fc3998e79003639bc00c8e4f0b36163c30b801502921a5408a90a505222cb286cd0a70f512cb65968e709927000409786bf0f12209c4494b2d8c3a324c353841507b60f5c29283eb0a0a1bbc73a84a70a9a153c36c83b50bf617cc59683c704a21832868c775006e00d400b90d102ca1ccc85f8e790c2a39ea868c775006e00d40b2801b002e006486890bf800642fa868ce4f21a239ba86bc2d10225435618590c28f571eac869c8730ec143462cd858ea19f0f7403e50cd892e124c2b350cb8c2e1294232473380060a7c39950c9882a0f6a863c7070cf91c1638a85430e09431638a8704a1871c5c290835f02a61f94860c89b0f19158e38d860706be217442f87e885230c1c10787bd0f821cf43a087e50f22158c148477582ca00d401b80030eea42fe14a87328eeb052400a8019003602d43ba50bd8902118a3bac07b00fa086c7b383f11ed11cce08087750e661eb40e250bb9022223e439888ea1730f1c1da429b843601ea148c29105360d7a85bc5990b1d205642b8809914a202239bc8150c5a1cdc434484b9116212a34ace79192239dc7278e6f0c1e12342cd82890c9e03dc34a8697022542d6393884b0bc542ce84581c2907320e42c550b18fb21f6c39e873f0fca1e3c1af85638ac6054a852c003037e040483ec7ad20e721543ba472d8e5a002a6a3d0650f4d338e6b487848f63002c39ac7370e691cee39d87b0997706f465d861520f932ee391871f0e3a42942c685f30bea1b3436784050446134c16c823d1a8e41cc6718cbb215f01440b2812f014242b63c1875f911a1d7a6a3d0a51a8e1c7c38e858d0d9e0b6439185f5044642aa852c7230e3a42942f950ab852a41e60ca9079038d429685287230e3e1c7485586d105b217d41119073082a35d2839c195052e41cc83550ab882a15dc2b78503215318642c750a7911a203a852c7230e3a17cc20a8d38a147013c850c391213f1fc439387258e4a002a84ec021034941ae0ca906aa13705ec5a947a58e761e9284cc02707e20eaa84bc38308a5425682c880ca0ab002c82a81a4a127209c40a483d8b16114c41e909190aa204a847c029037542361e385c2a117162c3d4888d107142261c1845504da421e40a88270fa5421644687cca10707740e25081832a0a5c82ec58b20ba09b283fc027002541f6390871d06ee0da483dc2a50ced30c63128c30a0f31ea439587cd04d941de01480f4a0db065414a906ca0eb00a40094267832a099c839c1c720e3414c3e6506da0da099a837c26920db1f3439587a9038941ae14b826ca0d320f42c5505f81a2417a833c7cb20cb222c3cd5063a0c241742c5506184f209aa3a9c88b0ea5417e015848101e9417641e87d190aa1f426b4c8730e59343668681dd1ad1416e0188012a0b3222c3f85057801641563cd888b0e4920ee41d858aa0a722343d450518e461c7411b85f4a09f06540e3504d832e099a825c19704d1113e1c1844ea09310c412685a50c0d) (ReplayFast.packedGroup 6 0x43c61b2909921db393c0fa50b18cb219745465099834e080a654c2f9056209941af8ca904f53a1e5208091150d2dd6516809114a12da600983c7006607f24eeca2b0122291a4eac9d501222772594c085031e1ccc255856b0ae615f426584cf09a213140bc8b1316de2db45b98a9f0e32038459c862305761a2c64585170a322da45ba831f06fe0584190807916520c0472ec27f06be32a63ec889b0fc9322e38c847310321cf4415887d0ace126c346468b84b22ca4180827f0fb61cfc3df820e8523059408a8035006e02e40c48085002e006465486a705220abc1b1836b21d61a2c4f282cb058a27ac4f690f305ea438a3bac20113cd1a2e1b5836305a243d417a8b1088a70804584429199520a440b28039006a00dc05c80bb031202d400d801700320054876868b13ca39744f886a70036005c00c801508a60d841b287751d0e322c72881ff2162167c2e089f713fe43c47bcc61d05153a1e3ba836906ca0d843538149034e279c74380ef216239bc73082e513de399e19b83391c9f00cc0eb477586d20d941b086a70292045407680f71cce034426390b11ca239fc0f684db07a227ec2b685750a09114e00d80170032114c3ba830d050e27bc1728e4e8eeb43f43ba445393e2052400d801700320054002800101da03dc06884671ef242647278e5505ca136c22990f9825e20443c2c8730f09426610c91129ef3052488787758eea279a72ec03521da059401c80150032005c00d80b5031202ec01b8ca90d1627c44f280b91cba0da41b283610642052484c8f7903ea07fc2cf85bf0b8227f44ff871b217e037c4fb90f100f6187487d50f1896a146c239881910361cf439f887d0f1e1a441aa8152a1630da41b283610916123488c86f30616280284cc14913d603b407b830301a2131c88c807d220210fc29583d1091e170431889ff14020aec8614e5d806a43b401c89f1006e27940a480b50036006400a8e5d1ef2052484c831500f5426635381492132096403d5099829204540ff85b91a1243c40779099075603441fb82f5216134266848d0706fd43c60a490db872601f2858c50913de047c4fd4f7982920a6a72ec035007227c401b89e5016a006c00c8015053603dc03d807d04b20e4c6848d071ece0dfc172830f13dd395e2b983d08d171a9c0a4873321b612ac2b9857d0996133c26884c521e203d45898b6f16da2dcc1b083652162146c38c8d1b03fe167c7268e570c3a11cc40c873d105621f42b3849b0d15395e3798f790c3e2dd2726c5930751346e0d3807a99530a440a48165022a00e401a8037017202ec0c480850036005c00c80151a3632a41b1836b06e60ddc8758e5d1c9a27944f882cb13d60c0c73381eb1cae3942733c9eb060605247308e57a23203da726c011059a0b4416390f51622395c0d981d51c9939760a490f906ee0dac0a482cd05a20b1c16a90f516222c7c58680f51cae06cc728848b091a396431086f71641395e72e8e571c9939760dc859b1cc2395e10081d09953346c148814902ca00e401a8037017202ec0c4801b002e006400a90ed19520d841b283691cce436c4f289f11cba279c72b8e87860e037c4fb851b02a61e3c3c8873f0e82206c3e0880504263a1c0ff828b0b8218744ff84b508e53a1e0d68289223607b474383e713e53a1e21f90df0c1a3a1a88dce6103fa0eac2df90df1d0f27f42ee8a009cbb3a1c0d38e5d22363932743c16521b63a1c4f8511b85e208cc1044e8793d60c0c1b4836506c2052406880f7098e44647438e611ca207b40d583d10aea163c308848ea233122c1c9848d13e6147c0a987910e8220141f486f71402176c4fe8445221716fc3064e67802a006400b801b031202ec05c8037006a00e41488d1b21da32a41b4836506c2059485889e513e2442c0a480ed01de399c7288e83891a0a2a733c4c713ce0a2473381ed0d4a27fc88b8e8307a23a04019857508721a0424783bb094a3a1288bc30709160e4c4f9851f02a61e443a087c10426178437b8a009ccf279c73081fd072616fc4f989fd0bbe399a885c03521da059401b80150032005c00d8189017600e468d80b9052232a485889e50292442c0d38e5101de123487d510b806a43b40b280150032005c00d8189017600dc01c8d1b01720a4465490b1029203b2858c1490e6612ac26584cf09a2131407a8b1316de2db45b9851b0e32442c59483072161442e1b28361034e0882654c14902ca442c86d89e513e232a44f383070eea0db472b8319140214840a991158f221d043e0820e9caf279c8898e5103fe03dc1c985bf1cad444e0dd859b0b2a166406880f7098e0f442ba848e8eeb0c1c4f8820f0f821d043c881530a36147c29089f713e628041c9871f1ca232543ba8e609953436c4f8814921fa27ac1818ca9221e0c7450087170a42054c3c98743113e1b9c30e86250c4227dc4ff84c722231704352510fa1fa32a44f5825906fe15e42bf8c8f191232540f680f7091a1bdc65386a5140218844ff4ca993d61c7c3908c97140227fc07b8621091a32a2885c14921e2279488589e7060e27c40a480ef098e083c3e087410f22054c28f89f3087e0e4c72883d103da398272bc9f313fa177c72b510d8b3606ea885c0ed21fb096418a81a7191b3234644837ea1e3052439990f10956132c26784d1098a2ca45b78b6d16e6)) (q (ReplayFast.packedGroup 6 0x1cfc43f4ae186062ea45d68ba70a2a12c4564c14f100b159c3c6889b10551f0e0c487c3100a0c0c0a6878d0f1e1cf439f87e50fb60d7c13d8293177e0ccc5ca4805957e024455a47c3972602445d1420f83161ccc255856b0996133c26884c502f205fc067832106760d041a28349041e04d407087bf0f820a4438a871918a50a463e1850f052230446548c1a8f87304c6548c1c8f83313c6078c190e3232a23dfcc3d0e3230dc61c8c3b07cf143c148420f8642083c5e08bcf17662af417e8719056a0d56870814c841f03d41b2832106aa2b6457b8af115ea2b8432d8715056a0f9c0d38ac905f60d7c10787e50f7b226c3de43e783fe393433d8f7a86ab0d941aa814d0f1a1e3c3c8873d0e7e1d04415881b0f8243b40d383e70a3611c41078bed17de1c6486643e7841e2faa1aac36106aa0bf41838c37187230f45f3851b1916069c7bc429d8a1a14a429789fb13ee0a4629c913a82ef062405d80b9006e00d40b2829102ee021408a836321d60a744f282d313fe000400c82cb13d60b144f687190f7604a43c1872b0ee2040c25889d106ee0dac15783e704261874311862113ee280429786f68f770c8c65443e7831202ec05c8037006a00e40b2829102ee021408a836321d60a744f282d313fe0b2c4f589f113a20dac157801b002a000418082f913ce438c09483590f0627cc3958771020612c41a589f70c46145c645434b81ba004c1008e5913d10a761b582af022a006c00c8001059a0b4416382d515262c3c5868b1f01c62c6431184b504260c0417c8b0902520d643c18b150e56145c3b88c8b0205084e38c827f0fb21cf43f2887d06be0a74346417782ca00d400c80170036062405d80b9006e00e408a8291165205dc00a89d113ca084c1a580db13e2004c1f387bf06ca0c844f88189012239e419f81cb13da07f42cf85bf0b8227f44ff82b50ac50f9e00c80170036062405d80b9006e00d401c811502ca0a44594817713a20d2c06d80150426004c4f2836507ce279c4f882fb22550f9e06d81a7217e07d21acc18d0a6601e40b0434b8032005c00d8189017602e401b8035007204540b28291165205dc4f8821313d644c473c809113ea10e41b4836506c227440c689e5016a00541a589e70602442c4fe87bb223a0584297853313ee1f0c4f9434b84260d840b280350032005c00d8189017602e401b8039022a0a44594817713a2063488c89f70696058428685290a6614d44fd89f314020d6438b862522661ac4373889d0e8220141f3434b82ca00d40bb8019002e006c0c480bb017200dc01c811505222ca488c89f713e2084c8988e79012227d421c836913a20634000815f00f227cc28b835922660b6489a8a0306961c5414681010ee21cac3c1812b0a7a44ec4fc84c10aa2161289dc4ad089a159c2389139905644de44d8818a26b10e41b483210686155c4f685851952133438c89fea2670c8400089ef02520cdc19e878313da280c39582b10e2a1dc41af81030fd612b42a088318e8620c42b35131867244c44f743598a2e084c19081770032005c00d8189017602e401b8035007204540b28291165200041ac82f913de04a419b833d0f0627b4501872b0ee2040c25685410cba44b62b388290e8e228c86251198426059401a8019002e006c0c480bb017200dc01c811505222ca40bb89d113e2005406e8013225a4464898c321067e0d1c4f68a03225f1c54654512d8032005c00d8189017602e401b8035007204540b28291165205dc4f88213225727bc19c91199cf2396604887bf875e27d2109c165006a006400b801b031202ec05c8037007204541488b2902ee274472c89f113ca005407489f72232279c10987be8f87145c2ef87c2a2530ebc00947bf806a00e401b89e513a20c5c0c6837f04a6005400c8017003627c407491190409084e38f87210e4628044ff89fd0a320c2430f84b50bba11cc109881b11021efa88cc31704b243f40d380791a1207fc2dc83aa9cb3059401a8019002e006c0c480bb017200dc01c811505222ca40bb89eb13e227944e8801522320bdc1b6831b063e05744f38a01100e27cc21f912722520e4c1ca89f7037618940ff8e590b82194a894ce5107a216e40dd51278956130426684c713f227fc4fb82bb0c46146464548078a3a17843e1c21307d21f0c4198806a233062405c803502ca0a4400c8017003602ec01b8039022a2ca40bb89eb223227440c689f113ca02d400a837f04b2098412989e713fa39e4180871b012227d43dd911d02c2143429785330a6a27dc4f98a010c4a178410986eb0f82217c44e511d831a057c88e47bb8e360c0400b8019000214dc2a585570aa227ec50189f90666449408087710e561e0c09486b7041e1c0c88f87baa24b0ac432e912386be4314890c7e3223f2294451511d887227ac2c284ab0982133426389f913fe03cc4fb82bb01a2188c645807f0a1e27ec88dc3d30a05446600c80010e261c7438f8721140628044ff83050c420aec13f87d90e7a1f941af8329065e04a408091138f06443e4468770a2031c4c38e871f0e42280c50089ff066643c618282bb21cf188472e41778032005c00d8189017602e401b8035007204540b28291165202140c5817702f20cec1a083450692439c190855916ea3a1c38a8ca913ba43c45038091142543d6518809114d5) (ReplayFast.packedGroup 6 0xd940e680b5026604d40d583a90536390206bc733099e132c2be857b0ae6063c0988177007200dc05a801b002e006400a80d7019e03d4877807b0522094c4008141027e0b6400d8017003200540d68e51074a0f4c1ff41ad84de006c00b801503d206b41d48e6f20da3982148c7330996033c07a8a1f220d035e39984cf099615f40c780b501ad083e0c480b514c2083c190836506860cf414884df819e04fa148c733099e132c0e68733098a134426784cb0af615cc099813503560ea47208ce700fa0fe41e987bf05221f02099cd1b0265083e39984cb0afa063c26f80cf01ea43bc2f8820481af035c1074a618e66133c26580b51002094c1a3910709be033c07a8a1f861a04fa400c8010122023c598480196d602345fd44df89be035e39984cf0996035c09a8259220e073410f81ab0752390226fc733099e132c2be818f041f03d4877807b026507360ff8e4d1e2505d60eb81f4826b01ec71d910d1c8104ce71d8e41035a0ea2098c177007200d401b80b901760624042801b002e006400a818b041e04c4157836321d605fc29b854f0aaa15642ad8135026605d45108a19142e283438a83290d6e073416482c3143a282432b82f905f71c040e7d12106bd07365108715142e0f9c50a8a0b0f7603a450441758ada0ddc1b9818905960b14562910b0be504d6042818b06c605fc2ad85550a9e15a429b837706d6062409a89d31442286450b87150a2a0f9c0a78a150f161e343a3873d103e20ac2b390cd0962137c50e86a70d562b1c50f4135810a0d8c87580cf21ed04c6107818b007200d401b8085002a07341a281cf026a283c5038091142615640bc8131225104d60e781cd06920d0419d836906ca0c84107818b007200d405c80bb0312021400d8017003200540ba855902f204c409a912914f229845268ac514e21c5435b853d02b220042c284ab14d229d432c82b50e02228c3a387e310f60d7c34682fb0c3a43ec5124a698992130c53683e714dd200629e8715087610dc5398a690a221c0c45187471002215c1f486070bbe167c512828f834e07fa0bac1cf039a0d241a2834106760da41b2820f02ee00e401a80b90312006c00c801516ea43d474390e50e2a1eec4ee828f0ad615540ba8ba5216219ec06d82e796d23cf2147c035041e07341a28019031202e419d90e506822dd41a48e870e2a1eec4ee803921ea0d940e783690316021400d8017002a05e4098828f09821334858867b02aa426472d428f9d0e2dd414782e7178a2ec421f86590c5d2ec633d87dd8762004a317c0e902aa3a145d88e5a85cf05642c2428f8b8244440fe86a30c5e075c1d8867c839f07341a4834506820cec1b48321041e062c0bb8039006a00dc05c8189002e073c50789d3144228345058a070e2a0bf4048814d14261e2c3c6855908721d1c39e87dd0fca0d7c15a828f143a0b9c26686b70d5a161450c8527143d073e0e6834906820cec1b483610642083c0c58177007200d405c8189010a005c0e78be7178e15645f18178978f0d241a2834106760da41b28321178d2f9e4ed8a7914c2293438a82fd029a1e2c3c687470e7a1f743f2835f056a0a3c53a82e70d4e1adc3568a7114ee18ec29386f297c72f8c0678be697d7126414c8a5497cf131c00a80ee97c710e42c28015019e051429180ee978f06245ba90f51d0e43944ea871505fa05343c6873d0fca0d7c15a8bc50b8207fc266828922212f1654180911479073e0e6834506820cec10780350172021400b8019039e15645e24ac5958a29e25e2c18b02f22ea600a8b15819e03b2570c1d703f9073e0c48b7521ca27544ee82b121e50736107818b007200d401b80b901760624042801b00320054875817f0ad615bc2a785550ab2156c5708131026607340e78a211432285c38a83e701d228520e7c31706fe43bc1298202839b06240e68a091442284c50680130e2a02443dd8a071416073c15241cd839a1c545488b1514f107360c48ba904a6277487287bb16ea0a940e680129753055c1bf4b158b824444351860f0cfa0eec01982a495c302140c5817f0ab615542a7856f0ad214dc1078177006a00dc05d81890036005c5708b1513a6288450c8a170e2a14541f3814f142a1e2c3c687470e7a207c4158567219a12c426f8a1d0d4e1adc3558641141a287c18686f2962b006400b80b9006a05dc1078ae1162a0214875818b02fe153c5d44bb1835a0eaa5d4c0cf02892e962e091110d4618bc33e4b15810a062c0bf85590ade0624186837f04b2094c4ea8af716130c1c88a814c95ef288c0488a2695c3021487580cf15c12a4638a871915212bd63a2883495c3005410780ec958f18e43794ac58e2a1f0a559c1c905491f0e5268a450f762982107c18b02c605dc01c8037017202ec0c480850036005c00c8015041e0abc1b1836b06ee0b3416882c705aa43ac0bf85370ad2153c2aa85590ab6033c55987c30266038c55b8ab90f762eec5dc83e7176d2ae65e38bc907ce2f1255bcba9174a0f9c5d347c3806e2acc3e1814495671c5438c8be28f870b640bb8035006e02e405d8189002e00643e18ab315c205345608ab715722b1425882130c42187456382f30de52b8600c80030f1a1e3c39e873f0fca1f6c1af8ae104f60a4c080826d210a1dc2570cbb1065e2e7a559cae1156e0c041008ab295e3))) (q (q (ReplayFast.packedGroup 6 0x2e40c4801701060abc09a81ad141e2c4c55e82cd05aa05b45d08771179d06b615782cb05a20b4c52289f113b61ea453a413581060abc0988177006a00dc05c80bb0312006c00b8019002a06b409a89e513a602340b6808f140e284c0a6835505fa0c1c50682011409053638a85f1144104d61578189016a133c16682c705aa27540a6816d011e09ec4f181351c7639043c7c59b037104d61bb8375026a01f421c878f1e260f443edc59503711e3e21c839507260fdc0dc813301ea161466c80d10aae154478b867b15722adc78d8ca909322ee209ac201026909ee5d18bd70ee22afa0a6ca93161a2c7c58783030e3205343c6878f0e7a1cfc3f287db06be0a4c13d49d583122754046816d17262ad43b88b9c93ab2a4c5868b1f161e2c2c181871906560d523d4c16d0ee30c0c38c835486c3024404789e8835b020c16882c505960ddc1b5813102ee00d401b80b50036005c00c8015162a03b407b801101ae01f471d8e411c7e1dc40f5848b091a088c71e89d5052a17bc52c8a4f1c8e1bdc2ed8a5c81af131c21f83931e2607cc1e84083826205dc01c8035006e02ec0c480170106035c5078b13157a1ccc0b784ab099613445e58bcf0a361c6456440d7810604c40bb8035006e062405a801b002e006400a811313ca02340b6816f011e281c06b8a12829f0ce41bf40d78226274c4f280d713c6320c6438e3b1c8232142cd81b9036e04cc143825114320dfc71f8515068e0ce419f814f14422834505878b0d6e0a643a388a30e01035e08981ad13c6035a0d6c33f141603fc1d68a1681af044c4e980d706c2283417e814d0f161d1c451912901a201ec03e8251035a0c541fb83f1146a140c50c85ef0be2286c510871b0d6e1c0a1b0c20100f5035e07b813500fa09441c981ac810704c40bb8039006a02e40c480b5002e006400a80d701061ea44f8808d02da28c44ed80cf162a29c4539836106d20d1c19c833f17cd29ce58490fd144929c603d8201027d27762a585848f53035c00a808302621ea401a8039019e04fc19c9129039b073413b41338a9604cc50f47a98f52020c06b8131007200d405a801b0032005406780ef13ba29c4539813e94f315242c24a7384a6005c067801b002a0c345308a688c1b1c8c222860c94c3094c5304a71839a278c13b4a69992a325c1bf4a358ade15c41bf49e3819e44a24eec07b00fa09640d38315072634223d4c08301ae2ea2107c54b08720da41b385250b0a0f2c4ee41e98e4618320e6c091011e39e2099c5230a4a0eaa041c0d7026205dc01c80350172062405a801b002e006400a808303d227c4046816d1462094c10780df02660732107c135054629144ed820f01ed0a8e1a38339067e2b12107c303029a1e3439e87e504a606b4559848b091a293415890d506be29dc389831d0ded07a6107826f03d20d94041801101ae04c40bb8035006e02d400d80170032005406887a91c8238fc72282a30ee20f1c4eec23303f91dc63b887be8f530d9403d81a703ea07fc78985bf14d208fc2fa4771852a075c71e427793ea023451a42738fca0d7a107c1e906d20d9c190808301ae05dc01a80370172062400d8017002a034407b84c7041e39046428e3f1c8a122c2468e4922221ea421c85850a6e152c2ab85510ee20cdc151827304ee0d7c3f187e50e8e1cf4451878d029a277c4f189e113b2126435b87008f5305dc00b820f002a035c07b8e3f190a131c0f48035006e02e44ee8223067e27541198e3c841f005406b80f70032006c05a817714e507a606b813102ee00d405a8017003200543d48a71041e01ec71d8c8303d129c666d8d1b190d1ea600c8017003605dc00a80b5026a09640d680d701ee0e4c03e8c83190e38ec10c837e835b33a47898e4119ca06b2041c0d7026205dc01c80350172062400b801901060c841b083690f5227c40468a31068e0ce419f8be71589275614a90a5011e29423d4ca7104de020c1b4836701ae05dc01a8037016a006c00b8019002a03bc26389d5087229e471d8e410512122c24091111c7e161472285570aa20a8c3b8c67b17d6392a151c003051a09a43e6872b0ee21ea408281010932023472581bf054638f253cc0ef14e7436c53949d581ae00540778a7101060d940988177006a02e400d8017003229e471d8e41034e0a244ea8a61878e004c0e581fc93ab0da41b0818913aa2bdc88b808d14c129e607780b521b6346c7894a7385363c4a538c0d7002a03b2534c365068e0d0c1e38ae0945b03fc52849dd86d20d94190818913aa2774181814d0f1a1cf43f2835f05620aec5ba8bc50b821a8c15181fc8107035c0bb8039006a02e40c480170032005404189db01da2c2451281a719b6083a041c0d7026205dc01a801b002e006400a808301d9287e21c83c50b09020e05a80ef0106320c6438e3b03d30a1c1bf8e3f04a607a471e82a5052a1efe4f6808d1459020e0418a1f19b5020e10787bf010529860478a34943f33a40d3839301051efe263843f07263c4c1e88ce5050e07c41bf420f834e335c87741ad843e0dfa06bc13102ee00e405c80bb016a006c00b8019002a1ccc26584cf09a2131410780d706ca06b406780f5027e0cdc00987bf143e39341d4859b03fd287e33d8e6f1d0a0a6460f8c1b0cae30823dfc07b034e00cc0fa429188be118430c8506835b) (ReplayFast.packedGroup 6 0x4c40418135031a05dc0c4814f062e09ec0b6816f011e0734255857d0982133426387d904a61cbc1bf834706720cfc33d8659056a29545478a652162278c54580db041e0a7215ac347067e19ec548825301fe0bec52f8a5b01b6083c32b829d8c5e0ad20e6c08f02de05b40c481cd053a1c4c38f872101d20b9c1d68a83150a29f432ec4b50cb90b9e12987a90e421c7433d82e714aa2a3c85889d485cf1c8438e80ff14be296c06d865710020b9a32cca5301fe2a2214ec253062e06341bf834706720cfc14e8a910d160eb45438a6314a22a0c32c80e914fa12d44f18a810a5215242c2843f112e29ea345c317031a094c1bf834706720cfc14e8a910e5e10e415880e905f629545468a8f14ca2a2454584b52162278a17dc0ff14a60f9c52b429d8b8244443208ba50d46187431d83ad0caa2a145438a6314fa1c5c14e41cd82de02340c481cd075a28e40748a37095a0bec389871f0e4228fc51e865d8c3e1464190c567227211ca17dc439056228ec1f387170e3228fc51e863b222109ee18b818d03121f6412987a913da09ec2be84c1099a0dfc4fc89ff068e196c33d80db056a29840aa8e84856b298479e427b8f5227b415a89f5075a27e413d89ff0cb61a2c17d89f8856b1ea44f6825306421c4c38e871f0e421c8c5018a0113fe27f42a1832f056a196486288a30e8e1f8c42b835f0c0e0c242cf828f13cd0c863d489ed04a60c5c0c6837f06420d1c19c8a0313de150c32e89dd13fe196407489f7096a274c4f189fb0a5229e24f1c7150a1e1adc3f2c5670fca1c024eec7150b82444432086a30c3a18ec4fb865514020a7617f86ad0a320a7232ec317031a094c1bf834714061c5419087a913da27e432e8ba513fe19ec25880e913ee0f9c4fd852901b6274c2c282e709ea18bc530815507f5274e2a18715087e27cc44bc51722591f9688f88288fb307343b8c0db22511a2e38e867b13a90bee4ff871908720ac44fd83e701d227da158c18d0fc909ee21c818d0e4217048888ba50c8218fc1e88557075614cc2c2414f802a006400b801b017602e401b8035007204c4041813502ee062413d816d02de023c34582fb095615f426084cd098e225c39787a904a606343b88a55151a2a2415887190c461eec1098a6505ee053a3b8c253031a03fc52d8a530e320aec3ec862307ce0dfc6458a570a2e083c527472f94fe1ea451642fb84a6274c3b884390e5e0eb43d4818d05f6295454687190f762994188833906fe1c7433d8a8f0cb2275217dc0ff14b61f6417d871d14be19ec32b89d599fe20060aa8cac85f706341bf83470672297c525865705f6295c3f2c52913b91f6615d871905ee0c7c1af8a5d0fca188439e827f8fb209fa3b8c253031a1ea452882b113aa200454187190f76298c188837f0e3e1dc454249d5868e0ce4543912f14c5274e52383ad112f292407f87a914851cbe12987210b82444440083ad0d46183c1a3833f0cf91a2e046818d0312073451584390d1612ac2b585730afa130426684c7147228f451b87190576188c1f38c8b1476145c519870587a6287c1fc413982723c4a345c439011a05bc0b681890e0a28f438c82bb075a28e407f87bf0e5e1a2c38f8a3f0ee30c14873468b831a1a2c2c2472f8a5214bc51d83e7146d1a2e15d87190a96155c51d8a410cae0bec51787c104b21a2c51142fb85761c6417d4705887202340b7816d031a062439085c122220eb435183d10c3a28e432a859701fe04cc3df8a3b0cd2290438a83e7146e18e43b88a3e84f7005400c8017003602ec05c8037006a00e40988083026a05dc0c489eb04f6088c1299131156627b438289ff099a2002382c083031a04c401a80b903120064000871905761eec38289ef01420c443b0837f0e5e1c7c3b98a0102060c1431084b104251c1615d8719031a1eec4f7831106fe1c7438f8a0314020cbc32c8305039e1c12400c18d0e421704888837f03fe166418d81ba84f7062405a81cd04f639e23b8c3050a261aac14ec7010dce228c452889684f727ac880818d04f627fc15d829d095615ac2b984c1098e449c4fc80f313ee28040678623063e0584645911d0a2e0cae1ac89f2853b06344f5910104f627fc38c8439075a27e41958771053a16123b8c2bb0e3214dc2a5855713f6280c32b83330ee21f044f782fb85f21adc17d47c1831a0c4419b837e8ee30ccc15d871904b2279c345c30122450cae4f5818d220209ec4ff8719057610e44fc84b1065627dc3118c8b07ce14344ee89fa865727fc4f689f90cb60cac38c843913d6063429785850a6e155c501867b0d1609644f3830122491a2e06e82e702aa2da4742427b887213342e0911107a21a8c2cb848d075a183c09980f313ee27e422e89fb019e113467983e6826b0624399811301c2038c06a84ab0ad615cc2bd84d1098a04d4046816d04f6094c3e087a90d161dc415882bb183d1ea619f8ab28ee31a2c3b887a90e32314407f8c1e8f830c4419c91068f5332a43e082f9183e188c72e4771982a03fc61c468b980a03fc608427b831220045fe8bff17e2300c31182bb0e32322c1f3851718022fe41e981ad02aa0ffa0d6c2910a0504d639984c509a2038c070811302922dbc5b68b2916722dcc311815705761c6434583e7220e2dc4190813b16aa0be472e4083826205dc01c8035006e)) (q (ReplayFast.packedGroup 6 0x1c84619871f186a16042bb837d06f60ddc30f86211856302c1c980e90806008c06f8013006200cc065813500f50d8638e872118661c8c617871f186a16042be857706ee17741b08be50546272428b840307a2014c03b80790b3e2b7c0b58c2b01b2035c3108c0b01be42fc09a40d98e3a1c8461984b1097a30b452f83b101b2004a06bc71f0e3a30d418585210e4630bc21a824f03121c84619871306fa035a0b5c71f0e3a30d418585210e4630bc21a824f03121c84619871306fa187c25a80d78d2221f443f873d0e7e1e343b4882d02a202f42b3811502d6021406b8b528a2f1c7438f8c3506c21c846198713070a0e4c615861f096a146428b859f0d2221f439e881908e5145e1bd8377095707f4229c03307f708dc0eb42fb8e3a1c846198723185e1c7c61a85810afa0dec1bb82fb0b3e168c5df8c7707a207fc2ee85db0b362f9461281a70726302c329862118f5083e38e8723185e1c7c61a85db194a018c56f820f00250f9e060876906431cfc3bd810e82e31c7c38e8c350e2615bc1be83690a420c2c2b3815106be05c408a909a85f71c743918c2f0e3e30d42c0857718ee17742ed8be5184a0d8419082fb0806014c03a807913922b7c0c4824f0a420c2c17387670e7a1e340a943618e3a1c84619857d06ee0d2e160832b8e66297a190c71d0e4230cc61584b50e3e30d430f8723185e31dc2ed8c250bba2f94389837b06e21a4443f873f0ed231cc1518c7b13921644127865305ce08840d385c485cf014c03a89c903120b9a17dc71d0e4630bc38f8c35072630942ed8c7685cf10d406042b58616148434886eb10fa0ac644d8898854716041be837b00ea033214ec7a304f7209c3fc42778e8a1e02118cc290a8a2d4a109c58b0fe2222c41b420f8aee0df41b880cf02c105de22a816f8016204c42a873082db01243d3814f91161d220a6d08b038d04e60698012826b09640d381f482632bc43f340e1900a054a06bc3690ade05f2041c039006a00dc05c80bb0312006c00c801502ee04c4041818d01c20abc1bb813501ae2794507808d011e281c509814d0872053c50a820f095615ac2b984c1099a285c50e80ff07ce282c50c82c31412188c645851714220f4c50f83fb00f206cc09c912881af04d41b582af031202d416582c505a605b406b808f046229345358a4514ea03fc38c8a6f0f860ecc13b827b14da12d4311821306020c145128a7706b214d40b7427b8aa20ddc0c6852f097e05bc21b858484ef04dc009416f86d606340b7816084630b4c16282cb06ee0abc118827704f60eb432c8a5514922a3425a862304260c0451482f90402299213dc2d3058a0b2c1578a4714a22a0c53e8719096a188c3dd821314c60c041008a2684ef063424880ff0cb229445218a5b096a188c64584390e32143428b82fb149e152c38242318462053c53f80dd0fb908c616280ff029e294206bc2d3058a0b2c157818913e227ac4f689ff0e321eec87180d713ee12d4311821306021dd206bc2d313fe037406b84b100260ec44fc40d78a5e0b4c4ff82c513da0b2c4f5837706d60abc0c480b501ae0d2c4f3830105e6084c30e86210de6280206bc52f06d606340b080d702df080403f416d858a04d41b087bf04ee05b404680ff14620eb451c416d826a0d8413b82c50f7e0b4c165837706d60abc0c489f113d627fc38c87bb21c605b44fb84b50c46084c18089e702de13044fc83e7191627ec28b813b065505be21c83ad056227e41f389fa82db0d8413b814f81ba44a209ac377055e062416682d1058e0b5409a814f02de023c0b68ba117662f3c38c87bb1782038c5e584b50c46084c1808201171d05b616a82c705a20b341bb82af099e038c0b68439056208c41d68ba717be2f6c5ee8719096a188c2878320846303fc5dd8b9f176e2ef428784b50c46322a0b6c2af17ae2e8c5da8bd50e3212d431187bb04262f0c18082011721053e16a82c705a20b341578b0d161e2c7c38c87bb01c6438c58c84b50c46084c1808452826b04d4589808d172d04d609a8189099e038c0a7808d172a03fc1d68b9a829f10e41588b1f16322c741d6871907ce2c6a09ac135011a023c5cc41359616024458b40e1810604c40bb8039006a00dc05c80bb0312006c00b8019002a04d407089e5141e02340b6816f011e281c50987711412053c389871f0e4243748788a1c829f28245078439031a05340a78a15041e12ac2b585730982133450b8a1d07ce0aec3118a191916145c3828a10841f285421c82b1075a28641f38a16829f283c2638a09141e10e40c6852f0b0a155c2a88a21142e1c5407f8a0b067e053c1bf825103662814180820f143a0aec32b9122841f08c40aa820f1ca108c6789820f891a0f1c352414f941e0bdc18d831f0366281486e880714220e4c0ab8f1281c306340c487330226038407184ab0afa13442628b1317422f2c5e78bcd011a188c15d80ff172e322c5d98519067e2f4418f837f04620a9209ac083031a04c401c8035006e02e405d81890036005c00c8015026a053c4f8808d02da05bc0478a3114d6094c107831704f60dfc19f8a4d01fe29bc06d83b3002509ee389871f0e4229dc53a80e90cba29b2107c253031a291415181cd06fe1c4c38f872114ee43c453a41cd86220c6c103414f802a006400b801b017602e401b80350072) (q (ReplayFast.packedGroup 6 0x147c0a941298016338c09447698c26034424184628ecf1854367474987fe0e923a3c235041112e61e384b88e8b0afc0f3474387e201f23a0c8610e7f20cc3b6473d849e10d405e47318c1e4412397c0cf20e91cae41987928e4f183c2c747138b2e163a32ec65d160e2bbc0928ab08cbb19745b3811918991c1620a83d68dd7105c1ed468b8726100a32ec11f022e2e2a32cc02b0025194e2cd83a88c9b14840c281528c5f061c29083c08c13217c3da46038046086c0db45cd91021dea2c0c02302e115de01180128a2f1f9c1af44b98b26170a098c13106bd12c610d820487cf061c1f3443180a6100a1f4c8330efd0f0618581528737034423043878e86061c3bf810e86fb1d043b543618cc60d2e3e6832b911a21ba190c2e520b90bee398800a8463065483740eb81d608c2173c013019e141215ac5990371037624680dc8547164c1e383a684ff0e4414e81a284d31d143b7423181be004a107c5990512423a0dfc8370b1505c6067801282d71d0442e40d78ca6163432640a5804a004a039c7230e421c7c38e8713186a30bc61980a5184210c425c85a101ae297c0c382c100e62f9412485dd0c12216c39f877b021e05ac029871d01ae297c0528c210b020df41bd8041019a27220b5c71d0e4630bc0528c2108621c8461985a10e3e30d40398be50bba1c4c124860910ba1d0441787e910b21cf43c681bf1b1a188460580d714be0b040c3816b097203a40b88ade80e71c7406b8a5f02d61c8c61787211866029461085a10e3e30d42c0837d06f60ddc1b880730c42302c1078c250bb63614134822101be03ac0748231002601f402280cb177e00bc09a42698e461c840d781a70b9908c638e8723185e1c7c61a85db0e4230cc0528c210b42035c52f82c1097210c43898603030e0c8442d420f8e3a1c8461980d714be0b040c380a5184212e43918c2f0862083c118805300f201d456f89c9049e0b9c3b3876b0e7a1d043c687e9105e05c2118c20f0e3a1c84619871f186a01cc3108c0b01ae297c1608723185e029461085a1097210c42c0857706f60dc42018221070a06640d383c1177e1ffc12681e70e8a1ee2039c71d0e4230cc06b8a5f058206fc3918c2f014a30842d084b908621c7c61a87130b0215dc6c686910bb6220c61287410ffa083c1e08073070a100a107c71d01ae297c0528c2100820a8c4e440d782d61c743918c2f0e4230cc0528c210b4212e438f8c350e260dec1b88231041e03940718c0b15be0c1415d869101ae21f4110873d033209fa107c16b0e3a1c84619871f041e30d2118c1bf02d61c743918c2f0e4230cc38f8c3517ca17746c6820f8c4208c20dfc7230e42029410781be80e7014c38e8723185e1c8461980a51842168425c84310e260b04348887f0e7e035c0c3876915be01cc4e4824f0181035e029871d0e4630bc3908c33014a30842d084b90e3e30d438982b501ae176c4e48075184906fe30e816b0e3a1c8c61787211866029461085a109721c7c61a85810aee36142ee85db17ca30940df840300a601d403c89c915be035c16082bb14be08c60728c0a837f12340b5c71d0e4630bc3908c33014a30842d0871f186a30ac30f816b00560ea472685971b0d05ae38f871d186a1c846198c2b0c3e1c8c61780a5184216842c0857d0aee0ddc0df8c250806014c13482311b1a17745f2807500f2272456f834b02d509a62bb85810e3a1c7c61a8723185e029461081bf184a100c0298721186616841bd83771b0a17745f2807500f2272456f816b057e0aec5df828f181508c63918721041f16442e141bf8bb60e1c6ac40a58e3a25143908c330e4630bc38f8c350b0215f417d81bf184a176c0528c2b0c3e363406e83d11ab216442e2801b0ca607641378d4104d21f2c14487271a2a1e6c0d140dd8b2e036601583aa814b03741cd83850e3a1c8c617871f186a06fc61285db18b610b428e872118661c4c1bd8377078e0cac6c285a3177e07fc0fe81d7041e014c1f480d910061cf44158567014a086c03f40a58e3a16041be837b0196029c0528230841f1c740df8c250b020df41bd80cd041e272206ec71d0e4630bc38f8c35037e30942ed858106fa0dec19580dd019a32944e48063041e039c56f40dd804615f42c0832b07a2167c38e8723185e1c7c61a81bf184a176c3908c330026037406f862118150cae38e856f06fa0dec1bb837106d200c41d8817f220e30b45a980fb14bd06fe17d871d0e461c842c0857d0aee0df41bd837706e20da40df8bbf06560e4c20183d10b8a164424780d10046004c01880cb220e272401f8a5e86571c743918c2f037e2efc17d871f186a15f41bb83610bba2f9415189c9007e0caa1b0c71f0e3a30d43908c331856187c3918c2f037e2efc2d183dd1b0a36342c88516837f1c8438f85810afa0dec1bb8361096236340df859f07a207fc1c983950512194a0dfc361096236341ee85810aee36142dc8517072606fc201451785f60ef438e8945128e1c8438f865304de350413487cb0e4e1fc428b83c71ab1145e00d838c837f0d8425881d907ba0bec1de871d128e119c1c98d5900360e2c3f887f30e4e1cac3d3874b037e037638e872118661c7c61a87130046036400980df01ba302c56f82bb056906fe17d83bd0e3a25140188033075e01246678d2f185202440df44b18e3a) (ReplayFast.packedGroup 6 0x118a5c7c029036d2e2e05980ad16eb09540664b7385860aa25b6c49908a12dae14681d496d307b40ea4b678b82193a594c29703892c7e14f81c49633119c3164b1789fa034c52b4b0d853209b2585c17b01652c2618a825106fd1f863f0835e960f327c64e837e95ef33d4678837e95eb1a042d64aef852e0702570c46d0c592b7e14b904a95931a043144ab3805a166c5598261074e2b1e22081e8958b15e42c1818d03220fe403e4abf84de06e2528c1d914a12ae63ed87ac94a329440dc4a3f893228fa55bc43b076d2ad60f681d2839f073c3814ab3805a166c306826104ba06da558c263015d2a462699096951f033c7944a8d88a22a2e1de8a8989220ee2543c03300623ab2542c03300623b1a385c2c50e160aa2541c7d105f52a0630c846308c212742774a7f881e28f253ed057034129ee36a86cd06261bda53cc3190ded29de16486a094eb103c1e483b694e718641cd4a7183a616fc2fb42ad871a0a740d042ab855a0d8c1554a6f853e27de8278663044627da536c1e3038929ae068847d08c5299630c80d109020e6c23183a5093a0f0c2774a6389023932530c2d30d41296652c84628c9319242ce44ef89ca13bc2c24a5f909606fa52ed06513d1296e23f846114b3003c1d54a578c321192061c0c300f5295684f838c94a700cc2c04a5184de412a527c01b0e59292e0158e4c82b705040c6815b0b09291e3089104948b0a645134a4188ce425a51fc29f020d28f61e183b694770f1c1db4a3980560e924f4c1db13d128de21b83a6946b00643d84867853e413a3efc86710ed1e663cc87de946700ac1d34a31878e0ee2517c593004e39341d384bf0a561612516c4c30d4128ae2c9858e9453008400c8de0944f09e48254a2593c61b3a511c1db0f0128861468a1d83b2075250dc8670b152866082907305f5285600d87b094271ec4508c7d3209521962cd8864941b110c0654a09850e06ea503c1eb05511c2638485f2940b21f415886e6940741641c44a0187ee0eaa4ffc34102fd27f605b806e93e710ec4f949f78df217ea4f9c26103d1210637c884093db07944f4c0190341279e24884050775278e18e86f693bb088c2fe85f693ab02dc00b872d0eae01ba4e9c2791393412c4a2d0670349229600e81a08e27184438948a390720cac330489b88da114244cc831115922363e387389117055404048818bfa17ca439c59b005a0eaa433d09308a1219601681ba90bf114442ed0950721215630890b6909b033c42e48458bfa179a1abc18506ad0b9e29282e68f2b0e0c3ca40e1830a03821aac18506a920ce0c290c28ef712dc3bd40f78e2e03da1e0c1850781209e16590ee90171c84888438987020e221c8c38107211a4638c86908d1f1c643474151830a0542380c7150e011c0e38a87028dfb1c5437e46ff8e2a1bfa1c5c38107150e3e1c0838e871b0e041c6468d8e321a32372c7170dc906860c981a0834b064c0d241a38326068a060c189018102f60c480bc821f061c08746e78e2e1b9a374c7170dd1181638d86048fc320cc405479990661e62005c7e100151f563f087d48ef31f843bc475b8fc21d6a3a8c7e10ea11e2641387888eef209c3bb4759904e1d623a7c8270e9d1f1e42f87c69037220440d48219136208240fc8a5103d210e42a88668f0f21543c3483f90e621323abc8730ead20d644688448e9722343a5482f91162192416c88b1085162e41f858a8acf20d42b3482b905e159a414c82d0acd1fae41585668fd320a42b3435f8fd60d7a39cc7e906bd002e39c800a8e531ca400544518706114222ac38308a905ce0c18172817f062405f4897832e4182135c19704d507160ca81c4838306540e041c3832a070a3b2c71f0ec91d0e01387428ca700b4329473d83121cf209ac2cb02690a6e012829a91231c7c86f487f859643ea43ac029214d03360c880cc818f064406340c583220312065c191019503260c880c882c306340b0417f831605fa0bdc18b02f521be38d90488def1c7c37b46a58e421a92351c7210d451a8639086a08d3f1c8434f4179831605e20bec18b02f91c4638e87108deb1c7c37a46f38e3e1bca378c71f0de11bbe38f86ee8eeb06443ba435986360d623f3c35f0fce1ece44087b28fdb0d7c2b38af50fd921760aa81448fc71f8c1af47ef86be1fbc3f6485b8846215e01883ba908317f42fa4837832a420a3b0c0510ec12066309858e8f8b22943e2481385b2201e1058206900b065c8444803846a00bc0eb480185e608223ffd053209d1d9e65d82f30e3e1c743b3419f832e09e40cf4763904e1d8a3fecb49011e27123fcc6810cc11fc627d83da8fbb086c20147db90aa21d23ecc19321391f0e42a889084db065c136427f832609fa3dfc02d036d1eee03882208f73414c3f947b5832e41720e3c1c70e6b002c39a87ae8643065c19047a98b16002c39a883e8f37088c83c47958d8242ec22a4793a11607120a6c29702991e36420858a8f17173c3c0c19521651dfe047809116651d860b280a1001635a43b0477b830a0af408746318c62190c2c747758892098c0654765863e1bd21abc1730f2a22943b2878b017a0d5c0a84771887e14942c246078e36181a3b7c71f059e18ec35040f786161ba2078c0f7001e03c23b6c5690ada0ffa3b5c4c10aa210e42c2451f80521f6a0a9c18900c6))))) (q (q (q (ReplayFast.packedGroup 6 0x359629284029ab314ac2c24d5183da06dc6a4c00d03a9283601983ba92ff01ec506808092d30c4c1034923846e248a4b2c02919bd248e10c82048803248c4b285dd12d10ff6200857507f9249649285df0bb624a2492c9250bc225fa3a8c7510ff5337e0cb8193032a3d6c11b8cde9a8313143994cdf8326065c0ca8f5b19be393a671c235005e338c3a3430f84120c3c1024d39845634be12e82049a4f08dc1024d1b85d6055c09f4d1589821dc2686c23703a5342611b880099ff107c1dd4cf585da081a679c415077533a645b85a311b5339e1f783c50b09331e0198cc699c7074c1028337058a32fa66fc197032606547ad8033116608dc663c1d3058a082419b8cc704110d061a08cdb8aaa05fa66cc33b02fd333e10e8206998f081465fc259061e0dfa65dc235005e074a65bc1ed0b9132b60f581d2994b08541024c9f805e327a643c1910316327a459c1910316065c0ca8c87194a347c656872f19c231a44598c9f197122ce0c8818b02ca02dc4594cad832e06540198d1e995300cc2bb4ca5832206340cb829b1921326e64d8390993f08d40554c97804601ea645c20b031606346458cb9009a01446488ce10436325c10084de9937425484b4c979a7e014467088011a92033c2e78d05009a324400380090046004c0198d1f037e419464b4c8b991606440c5818d0402327c0568011027e326c670829b009e324264fc4171a6d29760ed81c314ba1e9a64dcd051916088c11a8d1f19361e7482981c303b631a264dcd1f0416325e4f48c68991706440c580310155321e0cb81931a09321601580ee98f708dc1044c778aaa05e2639c4bf0aa2161262dc7070ce927ce2fa85fb13e6074a629c06f00921d2c3aa4c518676153c09e817a8f77096c3dd4c01804230025d0c195052a2e82627c0cd04aa0812626c4c30d4530fe25f84570951202e169880a987b0aec310868c9873154c1a186730e2130de18e86f4986b098c0664bcd83c616b45e681c4986716c40f44c3183d230be37a8c2d948e1bda615c595036918ce319858e879f0f3c2e44c2989f20f62612c2050672081a610c5250a56118a60fc08100fa096c0654c1d8ae6057c5fbc47d17eb03d407782cd0e652c261f983d693cf1d7c88780a113ce041a150c1ef05420752039c073161129960398a64945f01cc517415b80e6056a540c073150113be03984ee8ee301cc3b8476b80e61daa099c0730265209e03988268f8301cc3e04a1f80e6287a2c2c0730b090dfe039837e978f0b641044b7786e22e22595c11915d92c9e02687b095f32fd45fb86ab17e52a56010829d871e0a740d14073978e01ca510c3ff004e0fe23f2c547066a1f924efc46d10bd084e109839093af2a9c07c89de8f272a6c07d89d68f232be45bb8117187d1d9e06984fd02811c8e54a8b2b023e2c9a32cc0cf0cb11c8617982068e3f0df43c8471d83b216b22bec835065616b451086608427064c109456f832a1e4a1bdc1e303850dde5878bb901f6282a1b4c2952095053613d838e80e74144693814d0e421c7c38e837706d234e41bd8d790b1e32ec3b386110c320bcc4008d75054e35c46b286d104460a5c269904f00e61ebc3d690930fa2115484b904b0cae30c21bdcd391a4e0ddc1b482a5052a01cc6b685cf032a1c8c38f871d0bea088c827907920a61ab44a1883886e3312c08b8b04829b1c8438e837706d216345e3814d1aea19dc82882a4829b41445e3871d0e461c7c2c6814d0d9e35e432a8d6d0b9e17d4111837706d2349c0ca8d39054e0a5c039904f20a620e44a186ad126d05362be8bc71ada35e42e7814d0b36164c2cb8d710db241445e387230e3a17d4111871f06f60ddc69381f71a1a24743c0414d978e1c8c38e85f5029a08f4663414d8e3a1c8c5e38d51070235b46bc85cf0bea088c2c6872120a2349c0ca8c1d06e234e42b78675029a35d22b7c71d0e4617cc2c683b30ade004a60ecbc720a235441c08d7905b2008c64d804d002a2f1c6938d6d0b9e34e40ca8bc70b1a1c8438e87b121021f4c6ba826d051a19da2bec2f30e3a1c7c2c686cd19761b3c16c84d30e4617d411185f3080a414411e8cdf215e32da2b7c7210e3a15f42b7837706d2034c83d84a8983741940d14c198042188430f827e982b00841c64c1395e220a2608c3bd071d303e236838e981700cc0ea4c05a0d2300e3e8904a98030e3c14e8ba897ff088c1024bfd8046055406780f497f70594028812f2226041a5fcc15502812fc65ae8b3f01fa27ba22cc01308b20eea5f7c3f107ad2fb637187ec97d700cc1dc48a38532228a5f3c61509512f9601883b697c7124422a4a5f94be17a25ebc02301a242fa5eac20b13d12f4601083908f2f0df43cb4bcf83ba070a156c02105592e9e5d3826a979b1cec4244abf83b22afa1b8c37106d20bd25e5c29d03492f1e391871d082a17ca5e2c7d304d92a2e849827b08da2f0c545838e978711b42274bc1891e03c25dfc2b10fd52ede54585ac97630a543da49fd809a27f25d4c0210341275602689d4974f421c84b4ba58f3a414c0e24ba3906a16b25d0c73503892e7e2e6810e870f0e1c1af4b9d85921a8a1adc189105620a41be85cd017e0d6c0874b9b82c20c5c07943118a5e0c440b04b998a46141a5cbc02d074d2e5626384bf07692e4e65e8cbf0b092e4630c84fd01a6) (ReplayFast.packedGroup 6 0x337c4598219042a0dfc19e8427035215ec4a641a99166337c10c821506fe0cdc10d81a9034e0bbc399800303ae0044079831101d917160b080f0884f000c66f88b30b2a07b442885c50eba22242008205042a109a200c22b04021002444c2070412086410a823306fd21464598cdf000634e4200842718f51d760f68595059e0b246a481b8884f08640f6859504022ad40e8800d066e06e4161837e880307b42ca8205040e3544615823305862302001ccdf1166065c0ca8fa100060f741eb895f1f3e109c20085951f4e0f8c72f86f38436230a213c195032e22cc66f8fa100060f744af8f9f07b23e9c1f18e5f0436009410389250102149c3618764880310ec4a54003832e06547d080030e090a0e164837e800706540cb8fa1082a000a0dac5952205000e21381b50e0e065c0ca8fa10de63e9c1f68e5f0886109c4a88e490df206d466f85891f5a24542fb822f047a3b04141820b000621442f486d91f5201be2cc8726800706540cb800700061d64466806e850706540cb8fad1f420f6c26980070b12081c45d840105b20a0c04786c105d6224c78e8789025d1bce2138195032e3e841ed852509a61be40da8d8d1f3e337c00185890fba081c16c88f51f5a1bcc3608949112622247d385990b2a09ec4258fa91f4a0e341c8875d0db20ef44c18667076925460cb81951f42109c6c68cdf088217ac1ed85250fba17b4102442792de109a4a5c5ef194a07a24a4c197032a3e9c7cf8cdf1166163c4a4852b0fba100c461c8c3040925260cb81950c1e185c7d48fa30db211b44b949158a62361a213c195032e36347d08cdf07b6149421382071c961f72213c195032e3e841ed85251b1a337c4598e4b0fba081419c84031af2109a379ccdf0626083c37948f5832e06547d08cdf1b1a14943ee82050672134c7cf88b3000613e42018fa3084e16647d485f988da326a141c195032e3eb466f88b305ea0dfc09d828311ea166436c8fa8836b36340cb81951f42337c48a894906ca39044a58339040a06d41e985250bf211043ee41b5832a065c7d083db086e337c0da8595129b07a42fa494b929208ec10449499b1a24540cb81951f42337c4a88207041225242f7844107b614943ee4949832e06547d0894d130e06540cb8fa1040e337c1ed84370fba14c43688fad12ee252c355894892ef1ab435b8976929b06540cb8fa1040e337c4a68e5907b625ec21b8fad0fba14c43684e59832a065c7d0898787a617ca4bdc3db12f610dc35887dd0a62261a4a8cd8d122a25bc4a88e4b888217ca4a8c195032e3e841ed852519be22cc3ee820512a2065c0ca8fa119be0f6c29287dd040a24546bcc5951a2a17ca4b7c197032a35e24a8c427080524560cb81951f42392448a90c90a9a1b243884915832e06547d08e491f3e337c1038209043617c41ed85250a9a100c388857b087e13e436288551f46123c2c78fa90b2a06ac2368fa50d3e24544b785a712a139261a3833d0411363666f88b30eb608542cd802d0432363472081b49c8f133426486529c830cfc8844d8d99be22cc6c64e3d8da238ee36a86110ded36361bf8d8d03720b140da4d8d8502337a3adc02d0b361d6a6c3cc3712d21bd26bac55706861c424afc95f07ad35c62f98d1d8bf6345612b81e899d31dac2a88653097e16124afc02d0b3635c2494c3d707b6236e1db83bb11af152468a48cd816e377a463c2c70549230e11d8207084f009410d86031246109c0dd48c1861a0dfa45bc6d90c59214e5df86e6909f00343adc207040a06dc0dd824d061a1d6a422c4d10e651d762c4861f0b42178a213c30d084d1d6e19c842784a60dfa141c28319bd06d646f8cdf11662114117823b06fe06d4141c029049b06ec16581b6836b065c0ca8cdf1f4e082c0da8845045e22cc46f823b06fe248c72f823d1d82088c6ef80b7049a17cc2fe884f000e000c2c4806f0bce1d6c429424d800e000c2028d75013e01bc3a9875c836b065c0ca8cdf108a08bc45988df04760dfc4918e5f055e08f47608007000617c42f6895f036a082c10082831bbe031405b88cd1186231c46b88c100de0c8c17c84270eae1fd412681d905a607cc62988db0b423e92126c197032a347466f8003037222dc016824d1f3e36142b14283832e065466f8923034e0b3c2e28fa5032e065472f8ec11bbe031405b8ce911ad06d60cb819519be248c72f8ec1040e3e9c0da82830b1e377c06286c7016e1bc445d41b599be065c0ca81bb036a00b40ec81f31bbe3e7c7d283bf125136161df838c92bf065c0ca884e9247086c0128603059606ea422ccdf032e065410282090416086c4918d851b0e2114427c3dd07ae3e82422c197032a3e9c4af884507b61db44274d87832e06547d38e5f1aea155c427c58f067a1be416c8197032a16243638fad0e22183c7d486d90bd21af43e1884e9b0b065c0ca85fb1af310547d04d7599be22cc0cb819507ba0f8c7cf8fa1005a35c65cb813307b1248e0cb8195040a3e9c1058209080a3e841eb83db07ba17ec422c4d305b2065c0ca85890df21b247d686c1111217dc425884491bf337c10c892312ca282245dc8bb11be177446b4d6d80660eda6b4c0b7009124a600183e3016e0e343a8c7510091248e66f89231ad123d649488f500c2237a6b4ccdf043216541b5836d040e0c340fe80290365)) (q (ReplayFast.packedGroup 6 0xf74225857f0ae2134c2548a19076a26f453883c7194e0a7464a4a7188b2112c027804d196213fc30d49a7832206343a1829b134d015639880551456163c2ca89a6938715fc2bc848f0bf30dd40c6836f0bf1269e2bc836f08b2112c2bf848f06ea06342fcc18f0bf1015626984590af215c422586150a0a0154225857f0af206440c68743091e0dbc1ba818f053617e614580f0853b00042fc405587ae0f740c5818d0002286452f8055194e0a744d38011027e0b64402826d09221f4c1da827b077a0f1c1c68c94934f000451d8c9515161f4c4d3429d86ea0dbc1bc8367051a0a5464780331ada28ec0ea83bd192a07640f6846d053a323202ac57f0ae2160c2bc8001009a334402a828d052a32d40198d6d147607541de8b9303b207b42368cb3053b09e414e4055809a3344225857f0ae20dd40c8818b031a160c2bc8367031e29c424883bb076a00cc1e382a51726123c3c9846d00aa270a538c18b031a001c04b9088934f062c0c6826d012f0b6426f40898322062c04980970112269a52fcc91009a32e24dec5830af228ac2014881819e33c222cc459137a297c4ed804d1432220252fc459137a01440278c81143306440c58031082e02b24e5c9c500aa2b6a440ccc909f632c23fec7fd184d11665418a5f137a06440c6829b0e861164664805119e213fc6be8d810b9e0dbc2bc86f51a1e31bc2c184151102272c6948033046e25245388d6c939731bc6be8d0f0afe0dd40c8858306f206f40ed81f5136e1b646bf873103d20f446bd85f3076a0efc3398a0f176526de5ec808b136d22062b8836700121c442fd8223046e288c69444599506297c4de8191031a0a6c2b88367001213e422c8051196633346308cd50b9e10541eb83dd1102129438885fb044608dc5118cb4910306440c683bb076a003401983bd00f632d41058a1888b326f427d84f9150606440c68cf908b222041e989ca910333740c8818d053634042e78c6319ae0dbc1b383d707ba220410582f5040d22062b88367143227a41de879f076a20fc25285e70e22220222cc9bd137e349c01983d300ee1162541ca5f137a06440c687430afe15c42c185791726354c02884fb19c9297e4de823d06a9294e6358d0714ba348250ecd47034128660ed82ac93b70dd41b7837906ce2c1c27d8c82937f06440c689ca928b251413549bd93723584661804d00a2326467689bd14a6348a4dec18b031a034c69b813f05b226f44df49cb804601f24dec18b031a1d9c4de8d76937f00245d849bd8b9e35aa4dcc191031600c411e80aa93630a548274999847a08224c7c6170b1d1c7e36c8a5e86ab06440c5818d015602c400683d300f9066e011819a85270c2c373415182a21c7c05e419b8322062c0cd89a3031a2a7c4d882931682263c4ed8b1303922cc400680ab190202240158c95002a0dd41b7837906ce00a46468381116606340c7800b0e4a1fec66f419b931e00ac64a8c5f133226c450e819b13b60d523a8ca8304d90d561b3837906ea0dbc0148c8d18be0e0400a88b3031a063c1aa8a3500161e8c3fd8cac8337317c4cc8293005200540c889cb033632440c889bd137e0d9c1bc837506de3234826828b0f9a1d2c02481d903ca32842c885c90d260aa20cdcc5f136200ac64a8029001a00540c6818f04de03c4233819b0ea20e3a0cdc36706f20dd41b78c8d032207640e9819b040226e24edc03f18bd263e0158c95070200340c8818b031a063c4c789db13e226c41498a89002a22cc1aa8a18959f0dd41b382a8943b003c0c5818d05b2045c09f8c82852726c4006828d159e088c50e8292959f00340eb429380520a4c62f4355810e33a46404293805632541b3837906ea0dbc646800f0316283c4d88381002a22cc2bf8571031a07fc567874b0096012407c82b301fa2dbc14981a316721e8c51a8ce91902022c3b08c831932050427d828b0e6212a2149c015031e0e0462b88b3031a09bc18180f108ce30041c782470ff6002c6748c8101161d841aa8293192133a60068c86959f06340c7879d0fe632b255ec46701e1283e0c5818f162603e450749b18056325400a83750322062c1b7837906ce063c6478abd18be00a464681db13622c4c5078acf19d203e40e04ce9831a063c3d787a704f6337e8328cad871e068c56cc46704de03c2567c00d0322062c5674a4d8322063c5d98a4d007e26fa567c223011a02ac6404abd86ea0de4656499986ea06440c68379031e26644ed803f157a2b3c56c81c9195b00a40fa4ad9831e06344ed818b153e03e456c4acf831a062c54f8191133200340558acf011a3202615c2cb05860752504c21914112ade26d8454932726a407c8992930f093c21a860693070b1412981c903f925ee2ad817e92ef136c84b4973898e12fc1dc496f88a2259684a838e92a3036c040494d875a33a45cb852b0ca5252e3068ab703d125260198d6d077613041e84925883a0f5a47ac4c30d3d237e0a78048919b119c07748c3888e032a460c155027d06a60ea833f058601ca001c003046e06a245dc21b040d21d643a837e91270f441dc41a983520822428c46701e5109e29386f48353000c45981a9045608cc100842711be0dfa3aec43f1cae100a213ccdf000607ac4b28311850206ca0d4c0030066337c0018cad040a000c66f88b3043208541bf833703a2) (q (ReplayFast.packedGroup 6 0x2c14581899b13c22c0416e82e311071c5c16084bd049e10d43f786db910e218c34686d90c0916f6353857106ce0d6c38886550af20dbc37a818b031a167c2de82dd05c61b6c4418b03022e2e1a441c9fb0caa060438c82c1097a1a3c441888702d61fbc6098af902d206440c589ab130e09145c285ed1665304e0c8818b0dbe045c4d5898708522e142f58b7a8dbf06440c6899b130e10a458085eb15f51b6e2bc836f0d4e1bd40c5818d16ee2c1436d86df0e62362a5bbc1170a422e224fdc18b031a063c4fd811713c12be638c82c1097a304c34745bd8322062c0c0818d031e2d7c4e68c4b15ce299c62487170a420b0425e868f110622140b58987188e17ac6208545085220c21adc57906de1a9c37a8191031606342c18379031e197438a8b77194e2d7c4e68c4b15ce299c2a3852119be093c1258245188e2f2457c81e90b7a16fc2f78c491876310425e80410866023c1ad4cdf831a2b9c2bc836f0d4e1bd462585210616062c5af8547066a063c5338191139a1c540c0858306f2337c1af87ef115e431432a8ce9188e07a46788c490b7630ec21984bb0fd933c60c68ae70af20dbc35386f5189614840c58b5f0a8e063c5338191139a1c540c08657097a31144188433085230ec1d68c4099d306043f78863031e299c0c889cd0afe0dd421a89870fda167c25e86a31891337e0c58b5f0a8e0cd40c78a670322273438a857f06ea060415e82b305820ae45e48c17189230346568c47086a337c3518bb10caa19ac62190c5188a12b444c4cdf8b3e17043038c3b10c212ec4184cad8b060de42de81e88e7302fc1be873896ef062c0c686b70d5a2dda653c18b031a1aac595cb2b16c9325e31e86a499170fc40138bef07b204cc1d34c7384a2088262bc011076e0eec1de849112dd309e78c81651d71224e5bc889298031e140954be3a15a026a5ecc52902c12f1e52387108aab15540bd4bb1859e1904352425b84b603325c9c0510015122624284890b092de61dc84390775175e2eb862c96df05940804b45956e136c87c4b398a4a0ffa589c59b090203622adc55b0e212a2611c822d06fd28060138a0095070694538c81304d529a61e283a894bf10dc30c8c210c32295c6398462907b185c27684a50b0a0eec5ca801108c11e6684b90bb0d7d084e1c0821289bf0e0c41e42e9864e0ba43cc817288b30f1c2c985c6800f001c2bc857108b2112c2818501031a062c17984de914b1f544db419b841a2292003c415000d0226044804d00a2320a044cc81009e32c2003ca19000d015638385f2800f0f5c1ee805503220634003800900020224665804d00a2328467b8743053613fc6aa8d831b12173c54181bf07224194538408980aa06440c6858306f2001c004819b0e8607a40448c81199a013c65884ff19aa297c2e788390f1a414c3ea89f5134e32d24fac295136f413c4d8c26d055b088c5e3408980aa160c1bc819b03d206440c68743000e002402680510112328c64184ff195e297c2e7883920a6269c4d88c8e83370f5c1ee845906ea0dbc1bc836709a6066c156804d13ea26dc53449f5809a0f5c1ee845909a626dc14e8ca6936f06440c6829b13e90ab62bf85710b0615e45c9829d19a1066e1eb83dd00aa15fc2b88191031a160c2bc89b70b32100c4fa8b93033632cc544807b04160ab24fac0550b060de40f4805101122c4c6ab89a713e92c4e02883d70af2160c20183dd031a063c0008b13071a0e441df846718c6033c598c02301dd2c4e0288a838fee42443fd87a508b2134c84b8a7188ce06440c6818f0002008c078807b01de09bc10580cf034a335a4dbc3d707ba11640c5818d031e000426989b7150601340288c951906297c5898a7107192c4e1df8c5e95070f5c1ee857f0ae2160c2bc800119022e4c0278cb114be2c4c541838c9627062c0c6818f14e31fec3fb87d52122425c23380cf01e204fc13782d904d526de1eb83dd0afe15c40c8818d0b0615e414d89b7172632cc5388a89055b0ab40f28c60951315e42c185710afe2e4c541c3bf18c1066e2bc85830ae215fc5c9805307a231841df819a94e306440c6820b192d26de0448191031a0a6c02a858306f207a41eb83dd000226dc6898d5714e20e343f99053179e269c6964a719aae0efc63a49b7811201440c8818d053601542c1837903d20f5c1ee845909a6269c4fa8a710b9e26dc69984ff19b926de02a837506f2160c0f489a703ee43fc4db4a71800e002400081bf20d24164848896597c625924dbc5cf011206441b7857900021bd468c8bcf03ba1e9c4db90650bae06824fac0091a0e339469084ff03ba1e2c6ae49a7846e17da4b2c38d0ffb0ef41da408b88da25945e1405580aa269c2bf857108b2112c25484d30ffa022c2bc8a470a0a06440c5818d0932115440b87d507760034008807b027e0b645868c8a937b1264402408b88962864669857f0ae20dd40c8818b06ce063c25482a9137a29c44fa808b132603f44c44a718322062c0c7808701fe264a4fac18b031e27d407e8b78937b06440c589bd1382021c5a249bd8322062c0458095133d1ff650c8459089615fc2b883750322062c1b389bd009a32ac64884a90552126414c87fc9397124440249bd88b2320465c8cd3089615fc2b88375032206341b384a90552126414c89ca934f116402a89a707ae) (ReplayFast.packedGroup 6 0x1a8430e86390c8d0d3e2bf857106ea0d9c33386a3178e1a82191c18b031a0c8c1948b4b054e197208dc18b06b6045c0c889ab05fa27ec0c0818d02362c7401f824b057a0d3c32e8473170a1c6c21a838706462d2c1538b870b460f9c15e824b007e062c0c6836f06f2014c0308723021e08843be81990c121d121c3c2bd070d11ce0c8818b135606042f585ed16f602c459984290efe0c9462c8738869f27ec15e81910316045c4d582fd03021c5419483868237062c1ad8117032226ac4fd8353030206341b785790dba046c1a782b305820ae45a58b87167a32b45c28435054e197423986550cd62dfc2a08701115a20c45bb85438c761bda239c18b022e06444d582fd0afe0dd43b786a314ee2ddc5c4859f0c3a1b9c44e816b130d0a9e2bf857106ea0d9c33486a3178e29da08dc35b022e062c1a9818d02360c94191832916662d2c32e81c90be211cc1ba8367054d11ce38383db1aed046e1ad81170dba06440c589ab06a606040c6836f0af2046c122824f16662e1437285ef0bda2dc45bd865d1c7a10cc2a186f50e062ddc44c411b86b6045c36e8191031626ac17e89fb06a615fc0c087ef0a2e22842e686e116e211cc59e811b170e202c30e863b16ee191e3738b8882370d6c08b818b08e62cf44fd81911356060436e82fd0a2e17341af86e116e21b945c2872b0fde20744508903023622cc1b785790dfe1bdc30e864716fa146c0a9447383020d6c08b86dd05fa145c2e689fb0d62043a0a9c10f02a611cc01a8a548dff0d6c17e811706a6062c0c68b77171203dc37386210bba187459e887f0e451b962c183790b7e07a2370c041021d1b760c5871b0e322e146568b868d63062c1ad811706de160c2bc83790d621c6c38b8b8518622e22358c35b0316045c48188b313f606444d5811b006a002c3fd804116e209bc17e83530afe06040c685830af20d7c39581530f2216f45be838b072635741e885b90b1e291c30c848e8b7b06340c78abc86b706341b78579031e0d6c58286f70b7a18ec31c80f0870f00fc12583868b7b15e41b7818d06b62c1437a86f70c22062c554832713f6160c1bc8b030b7a07a458086b10dba0be456a86df8c8a163a36ec18d0322266c12784bd05821c6430e818b155206043f787e3110e1f1434885a315861b74046808f15a217c457d46dd8316063455480f9044e2b74568837506f2072442a81f68d6306341ad8b050af20dbc71d86f48b7b15e41b786f50dee184436a85198ae20d9c3988bc686b7062c0c68aa9064e06444cd89fb0dae0bfc1ad8b03058212f42de86d10a32167c3588245049e2b442f68b008d631b5c36882c10e2e06340c8899b03162aa40c087ef0fc6218c3e286df0ac62c042f585ed15f62b4404782268a330b0425e85bd0e2e06340c8899b0302160c1bc81e91602093c21a87ef0ac6228436b83530a321b943408d8f0d1f18543694519831a0de42c181e9160216845798191133610d425e871703162aa40c085db0f2214640b485668a3306342c185790a322bf41c990c907f116f638b818d0322266c0c58aa906a615c40c0858306f20d9c6c885bd0e2219742a3868f0b3e07a4580824f039d1a3e0c5818d1552151c38b8191133606043478b01049e10d43f787ed110e1b84348468f8316063455485470e2e06444cd81810e0622a445688af15e21fbc34882450dc22b4441885ef08522bea2dec717031a06444cd83530316060432a85bd0b3e1a3c43d8887223e1fbc122824f15a22c042f686ff0cb916f632a83531b221c5c0c68191133606042c1837903d23624580824f0b4617743f78ac31596221c3468c3d0c3a21fc56a435b85fe1c5c36b818b031a2aa41938191133627ec1a9857f06ea06042c1837906b61b4432e85bd03d21a8c3528b010caa187412786ff114e22bc15887ef0dce0ae428c8ad50c822bf22dec353031a06444cd8c7f008200fc57985c11585135601f8c7e86b71b5c2bf857106ea0d9c1ad87110d421844369435b8316063455489fb0cd203e456e43538ae206341b386a706b61c441a986690cce13542de89fb0d62045c57f80ff15b91ac60c58b4b01fa2dfa2dec18b16be311407f8c1689ab1a9c2bc836f0dea062c0c784d50db616f408c8bf08b7b062c0c68a9d09b303e456b44d58316063426a435386b615e41b786a70dea062c0c685bd06a61356092811f0d622aba1a9c6a70ae20d9c3888655032206344f7835309aa220c08c8997086a10a457485eb15c5135636d84bd058215e41b786a70dea278438b84d909aa06440c0818d0b060de457c88310b3e22140f4868d0dba1fb44ec8119132e093c57449d98322062c4d0824f16c10d4e2bc836f0d4e1bd44f086db0ae20d9c388865513b20d4a4f7c18b031a2d8c08c8aea93c3062c0c68b2a93b306440c6888302320cc44cb8acd086a17b457448838322062c4d0843508522d842f58b588db7062c0c6818f13b204644f7435386a20d3c1a984d909aa062c0c0818d0b060de425e8af91062167c442886103d21a3436c860516c2046457445bd8d4e15c41b3835b0e2219542bc836f0dea06440c581810b060de40c785bd03d227844418b5f139a312c5338c49188e1c5c18582c1097a093c21a86db02ce1fba441c1910316060416e82e313f6045c5c38b891356220c5c249e1832206040c6818f15ce)))) (q (q (ReplayFast.packedGroup 6 0x2d642f585ef1862197459789e10666091418581ce81ef046c36d80bf13de12f41608269031606340588a9d0a2a06444d0818101ee197429e856704ee054c37081a716aa00fc3728b1082a7046c36d80bf13de12f40c0818b031a02c454e851504d203dc32e853d1062218444f88ad032226841a9836f0af22d844c382290e061bf437a834d0d021b9c4f040f7831602c407b8b5904d2046c36d80bf13de12f40c68a9d0a2a06040a9811d8fd2202420340f784d2046c36d80bf13de12f40c5818d01622a7428a818102a6159c4188861058204740c889a111fa22cc1ba83790bd617c45b089d901ee181c2d18b11034e00d40fe87b1082a393c3e9828d04da34da0d3c277021d054e08d818b016214ec5ac85f1041103de2cf80b103162d8408d86db017e27bc25e82c1031a2a7428a819113420d4c159898713c2218442c830b0e560ac417e80f70c3e18842ed85dd16b62cdc5ab81530e4502fe134818b0162046c0c681a703ce02fc29c853d16ba0d3c32e4269831602c40c6836f0b0615e41bc871b0e2a1c5c5b0865d16ca07a428c86f683cf062c058818d153a046c36d857f06ea12dc25984bb16b62d745aa834f0cba052c4ec81e704d21a8c3528bb10cd618e459b8b3f13c20c1415c832f106509a60a589d903162d840d381911342167c2e08b11007e030439f88610c0d079e0c581911342063454e85830af2014c031868b16ad052e2c183790295069e0c581911342160c1bc843508662d845aa814b8b7607a205fc11b031606340588a9d0a2a06444d086db0302160c1bc88310fd6159c44f87b7218244dc13b80bf16c207a465685bb16222d5415e86e0817f046c0c5818d01622a7408e85150322268436d83530afe0dd41b785830af217f412780bf0c3a1bdc35289e10b3e03dc2ed85dd16ae1c8c0a58b5b02a62cdc15c862f0dc2014c3458b5482a7062c0c68a9d0616054c029864c82a70dbc2c1857906f208842018595034e0e4c2e3414b831606444d0818d153a0dbc1bc862507822cdc02982210332069c588803f057a079a05fc18b032226840c68a9d11fa22cc1b7857905262d9437b86390c762d6c59b82b906061b840a940b18322063408d8119132e02fc5748435049e062c058865d0e2a059c29f86db06a615fc1ba818106de15e438188ab115a05ac303859f04521bd44f08513106212f44f7814b0d4908a61b785791c79052e30e88a7056222b40c0818d0a261b9c4188305096e2b4c3208ae4817f062c0c680b10cba1c540b38191023604644cb853f0db60d4c2c1837903d2167c159870313c21b4445488ad115e144c6c88af1017e27bc65684d5157502fe0c8818d132e060416084bd0d2220c437184290fde2b8c12285ef159902c60b38191031a046c08c89970a7e0d4c2bf8375031606042c18379017e2ba40f485ed0bd60acc5668ae3016209cc4f08245011a10a46668cd50e2e1c1c5238cd30d4233444f786830d0a2fb205fc167031a046c08c86db02960a9c0c8818d0232265c566808d086a093c38d88f1024614fc36d88b3030212f413988310ace1f2443082690452181c05f85a301f2071401a87348297046c0c8818d0232265c29f86db0be22b8c047827302960a9e4f782a709b1052e25e814a84e706341b785790a26143c5768ae5049718c437b414b832206344cb84350e3606043f488090811046e0c5818d02362d7c0a58c4704960cd4198865d0bda2fca125c18d02362b9c0c58b5f0b060de40a58c4703d20acc1b8830b0a42063c533824b189212f41608273032227341a98181064619742a38703115a22bc41887ef0852091462085ef17e50c8e0c889cd03162d7c0c085ed0bd62fcc62082450a8a10a43f642fd940a1a42159c36f0af230ba0a5c18f0236299c1258c49097a0b04139818d15ce06444e6818b16be06041b7857905660dc437a86f70c220bf40a583030dbe303217ec18b02ce2d7a0a5c169086a093c3f6835f02961cfc0b2873c856705a41858521086a093c25e82c102ce1fb2125c2730236063c533818d15ce06444e6818b16be0d4c2bf837503020dbc2bc838704960af415982b91792305c6068cad054e311c32e84350a8e0bf437b86a110160dc432a8c3b0a4212ec3f242fd831e299c0c68ae703162d7c0c0861d0c8218ec62183710a3612dc42942738236062c5af8353031a0dbc2c1857906f21c6c38b8c5d188e0dc461681e88497046c19683870496063c533818d15ce06444e6818b16be0d4c2bf837503020dbc2bc837906be09cc28b873f07d20c8c15887b318760d6c5e4803f0ef6310c17e86f70d4a0dc42cf85bb0a4203dc0f38c47033210d42ee80c117d2014c110435b82360cb41c3824b032227341a98cad06b610d4623432d83162d7c0c68335065a19741538c16870f063408d8ae703162d7c1b7857906060c2c606854306e10d6e0c78a67031a2b9c0c889cd03162d7c2bf818106be09cc15883231876202c17e8c430a3612dc0b487ec86470fa425d86e085fb187431c83710a421b9a125c191139a092c1278bc9195a311a08dc3530322062c0c0818d13f60d6c08b82fd1356046c2ae85650ac212dc25984bb097a2df45bf8b71170e0c8c1a7865d070e11cc3f7824b049e2c743728b8488e715fc0c582bd05722c7459e864110150e1e2bf8375031622bc45087010caa) (ReplayFast.packedGroup 6 0x1eb443b89f682df06547598eb9070210541eb83db07ba36b400d816f07223ad413d84f90b16173c75f465d89f230a452f83da8c9b148c2c24647a1b2114231cc2fd043a0a0c160435b86b618e47594645894a118231dc1db1b6d0da613c83688c7300847778ec51daa09e414a8db50c67412c0ed8c1b0f9518260ed8db48bdb006c6d645d781a215da2d9c2130a7b14f42a1c3910ff61fdc3d288430bae069229ec5d90baa143e0d2850f0c59084e0108193070241a43c6821310861e9431685e10349148601085d90baa0694570850f90861e82259cef30b9e3bb21adc4b30c72150c28782790c660e142c685ed0e0e087429e85210b3a13a420a86f707ae01546db83dd0b6616bc0ed8bad06b62eba2f6c4b30a1e17b42a1450f99a2143c77c45ed8c7218cc13c863b0c7218cc2c684670bda10541ed83d716120fb448a864509da1822322c5ed1dfa3bdc49486d90046004414a80f318123904463463b804210541eb83dd17a209fc3fb81db108636e445b8dbe8c7332e42878ed68c6732d42878ec68c631e3414a862f8e761ed4310c2ad209d18262c2849f073517b60c7818d01e1174677e85cf1ded1736248828d0cfe19e22bec467073514f6383853c896717b4383852109d2134c001838509aa1744259821d0afa05bc2ce82d905e217342368cd106fe1a6c14a89cb0581173629084e90afa0b6426985cc8bdb000c0b785ed08ce11b46688023082a0f5c494801101ea05740aa83590c0f081c61282f48bdb17b4302c4d3219117b684b880d20b22f441ee87048967000c76d84b31d5d17460018ead09663b322e6c5cd174e09e466845cd843a16342ce852109a613a484b857d102e0b6417887d504da0dfc146869b0ced14862c6852107b1171e2f8867c8afb16345128206843b087467a4567844617ea2b2c2e509b620122b1c3f30b09158628280b08abf09e42aec2e509b62e9a2adc25500f5150e659850f1d69150646b83da8a7b13e4614852187e629ea28ccb95091d145e3998113098b13141da429d81da2cb407a416f87023aec20a846d07ae0f6c1ee84d31b5a425c14e801b02dd144e40b89768a1f105425283b507ae2c241ed843f1079142e26983dd07b114261ee83bd07d1136675f8f0b0967008425944d5842e08bc10244b78a4e278a259c46d070210541ed83d709a60f7414e816f212d11ce0cb8c048867005c6294429832e228a204c38314350fa61c08a5482ef065c0bb43cf8326418a0b5c24702d50f060cb8b928427008410943878b3625321b8c3c319cd0d7e0118c1c86b70e0460c4353805629921a7c381149d0d260c98a3484ff0e0413f410f849e043a19ac01713f90cce12d8c4e865f331c727432d8b260f3a194c22b19490c8e2cb8a5a83f7165c015848d075107e60fd837303f10c2e011888a860b338c40143038a9230fa17fc595196d0bf630a90c68583185462d42b3888a30ca158c18f21ad0a9e2648bb085270d242ad4277869225ea139c4cd101509a62248c34849714c461b42298b362e5a108c5350ec9079e00d83bf071d073e18e852d0de9069e1b283730549043e21a80bd0e82043a0c0c50b0ad214220b5c0650421054e13c873708a1052e01583a882371a042be410f849e181207bc5910d26170a058c18b031a050c05890c919d902fe2e7871e816315fc1ba8191031606040c6836f0af2063c1a9811b0162049408f89d1132a02fc555871b049e10d407b810f0cba08a419486f50e062abc45388ab223e144c17f82b102d61fa43738607097a18742cf86a51559043e07b818d023602c409281910316047c4ca80bf155610d438d818106de15e4087814b130e21840d388308297046c0588125023e043c07b818d0322062c4ca80bf155610d438d812706a615fc1ba818106de15e42cf814b0caa1c1c37a8d91155e144c17f85dd0fd620a439182b115e21b9c30e86a5155a168c61e8a9310fe2a620a5c59f021e06340c5818f13a215fc2b8837506de15e41b387110d462ab416085a1153e052c0a981a78a26143c557824b1549054e087818d0322062c4ca84350e36063c4e88181173e20a20a5c18d0322062c4ca84350e36063c4e888eb116615fc0c0836f0b0615e401a83d10f621c4c37b8aaf0a260bfc2c587eb0ba20ac4374410f831a062c0c789d1096612f4553834f155903de0c6811b0162047c092818b06de15e407b82ff05f22abc54c86f70c8a18ca07bc0b10236049408f818b031a14f432e853b154617c454b8325031e274429c8aa7069e2ab41608191132a02fc5558435049e06042b185a1075a2a7a05fc11b0162047c092818b031a02fc29e853b0cba17ac55140bf823602c4092811f01ee02fc0c5818d0b060de40f482b3155e0bfc2898717032226540c789d106a615fc1ba81811062159c44f82770dce18740a58a9f0082043c55686a10d1e31fa087c18b031e06344e882c1021d052e07b818b031a06444ca818f13a2052c3728aad15260b0401f810e81ef062c0c7818d13a212ec25e8a9f02962ab205fc0b10316046c092811f031a160c1bc81e905662abc17f8717032226540c789d106a606042af842908662a8c54f85eb0bde052c32e8a97155a0ca412282c1039d02c608d83530322062c0c0818d06de160c2bc83790db602c454e89a104d202fc4f782c101ee157c21a842916c2)) (q (ReplayFast.packedGroup 6 0x1e943ea8a82842711b413c821290770b644cc481d88da0c5220ec41d07b600444cc823d18a202ca405c1d303ae0b140ff479f9eee164c7c8415388da054a3bdc58b107606fc13d883f20ca30542f385a51751113e22789ec8e2f1e7c2f346dba21e0484083436185320d82348c28d07f51a3e2e985aa8bc720fc2f1463b838a41c41b445ed8faa22520b7c9ed02de30522dec20b07e516ce0ee81e51bc9156e2c884d98e0e347402a444f841602d403f43f3847a08121add09f03cd0c5e1a2817a862b0f6c1eb84d307ba326a0b7c5df0b5503a61ad816f01d109fe2a58b9882df32a40078315101503a61ad816f01a203a42c6846704fe118424e84a3070a1674011835f0aee0c5c18a858507620a2c16582cf0c16172a1f6c15501dd09fe068858d08c21274251846309c620cc0d2818d166106962b1858508160f5a074c26f04fe3acc0108ec51dde16cc6dc81db03461e7482981c5053e05bc068858d04fe3acc77884a508c20e142ce802301d2069410b855b04090696010826f12fe082c09a81a50f46220c13d867f17a221fc867427f82de034413783ed07e609bc20a802107b60f5c27c83dd04fe076c6dc8dbb0ef636fa1f9cecd0b663b2a1f6c3811d5a3aec65985ed1d72065432e87171d7e173c0df416f82de1b840b7826f1dde3acc2d98eec82df09bc0b7802107da21841f981db03461e7482981c304462184335816f03260e0431885cf082a0f6c10485fb0d9213642e843f39b6e11b46dd43ed87da05bc1c2858d07e60b3c16186790db61a421f9c023062a0a2a1f6c16f004209bc24885bd0046004c1d983db07ae134c1ee83f307da2f4413f87f72122113c31d868e8b7b09bc2de880d08a220720b7cead0d0a05ba441c7a1108618ac777487f8eea032c1e485ca82bf057c60f487b801a0c5218bc579062d218e1ed83d70a92149428248619d9a11b476348598826158a429c1550a0d20f616786a490670b346a04831877e079454a47c5831a064403d43178b0606343e44315862e0c543e2836d062e0c54065807a90531cd411b828b03de0b0c0e8481d9df216cc77b480b802230ac145450f8db2143a404c6d90d7d1fa60af80ee8fcb06942f4879f907e1e7a2d9c0210b651c5e82c882f072218b41ee86d918523afa2a1c22f06fd14862c687168427008410985210a851f8e84384508e3f2f2c5e845bd8042003c137906520b206945e8820b07ba25421adc35b0b7a1c7a040c15f010116f62de872a8f930fe460f47c58102110c03d47b780221cd411b84d503ae082419b837e8ac70fb42b1471f86b62f5c38f47b38b1a12744b984608f331c1c366479182fe09dc1a285fa8eff301c59a80fb14851df62a781788edf1dbc59d80f914911dee2e782128edf03fc07e89ea8ecb0d140bf4741831e0634076473f84aa032a39ec49d07962faa39cc1d9051a074239bc1a318061e8239ac237061d1c7e1ad871f199200cc3738ee88e3f1c7c0198cd10dce3bba38fc6fd070a1c7c2ce47238f4a1f54380471f8e6a1c8c38f4735804600cc0108013082a315a395c237065d1c8e3fd87f70faa4244019845109222fac2dc81d5051a289c76a471f80420e3c76a83bd17d612440a98eec8a17142c84b47178e0e19da380c7010345054e13c802108a2054c406906520b206942f08bd08e0307645b5904a8dfb1bf475946ff8db20b943cc46fd996606f454386e7882a24a236fc2d30d491a1675d846d1d6918c60c9878d0f4a18c2335cef708da3c12318c1db13d2199c3c0457d832a18c229ec5230a560f621adc66b1dde15f4335853d06b63bc436f86e10b7a119c2c6802301a20e6c34280f50922128c24e815f0b0a182477586e383ba1ac2370ceef08da3ba236fc5bd08ce0e142c68ecd08da3b1c01180d107361a1407a84a3093a057c2c2859d0c130f2430582b10e660b542e5453d8cd63bbc1ad857d0cd63bc4762829f1dda14f40c983810f1a1cec30481c48dbb132434f46b1853e071455c87f88cd715f41ad83850b1a103433584670d621b7420a8b0907b60f5c2ce85bd0d360ed424885490dbe236c2c28011093a118236fc4670dc2334436f8dba8dc3119c2368cc91b6e1b7e46d81db053e00440e286850f5e04243bb81048dbb119c206858d196a3b3423684151d8e2c241ed839b09da1b72358c40d070a334c78486b108da105477d8b0909461b7624e85848cd715f41ad83850d2219ac24886db8d620e1420a83d7076a16741ee85b117a217dc3f9822320a6219a368c27915bd1ac62068cd3082a2c241ed83b50b3a1a6e1e585b10b0a1a2e2a685f28cd71a44335868b082a0f5c1ee8bd10fe6414c1958a6e8d1710346698f09082a2c241ed8f0709da13e42c2868b1e1919ae34d866b082a0f5c1ee8bd11b6e1fcc0ed9053163d1a6e77d866b882a0f6c1eb84d307ba19ac2274691881a0e147678cb5082a2c241ed83d70b3a0f745e887f721221a3c2488499076a3b1c1e584ed0b091a3e2698ecb1d9a32d42278ec709da13e42c28ed10d171bbc24e8b950db23152342c02301e5103620683ed07ad14f60108ed504f214f2341c2050446070a335c80d20b22f42334c1db13d2070c333c20b17fd15f61ad858d1d5a3af475d8cb302de119c2368eb50afa03440118491093a128c07980f508c60424294829f0b0a103c08290730eee) (q (ReplayFast.packedGroup 6 0x1354612828290b313844108ceb19de1faa415c21b103b22ec14a879b840a0b643cd47df89320a643ef87f88d2f030426b80e108da0e0462b842308521cec3ea81ab13ea3b1406783c11e4110a600888ac86fb0f6c42c83d886bb05940c442458d0212642144189a1f2425a060caeb09ad02860008165013a2dbc06080a1031209141f3837d06ba20aa26bc0e10d2e038430e84d7103a112c08a8385032e0e0439a85551ebe3acc4f58b618036374a070c0e115d616640678f47032e0e040d585551f823bbc4f5801b1c290b9e008800f082a1b9c1ed83d707760edc1bc85710afe0b9c30680550951150650c854095d70e145464ae9882e28644944a8d8022105437383d70af2160c0c681910536100a524c92913c3278419749cb843630944e548ad902e1fec546838e903b004420a86e7103a006c63248298702014452447358b3a20a439a4697870a18742ce859f09ae2bac285c011019e335c37344d788da004401081530922265c13d826488d30ef41dc42b384f6424c2858bd081c3000c57482b316c2038468583850b3e167408a8381158a3d7c14a8321136e3e243bb85551d66059451f81070d2e3e1a132cc11077103865628b591a4a008408a83810aaa3b14028816507821ec440b87fb0f4622b407084050ec2088c102820b13da378a070c27500420e04394910f00220eec1db8c5709220ef4234846b08aa041c60a8a5b09ae09941ef80e102512b161c2800f0f6e2b1439a4b6180062ba45b082b296c70f6c59f83d696c30e142cf859d08962d7608a855b8022105437383bb0b0615c42bf88630ab612a234bc4910d2d2be6091845485670e041598aaf004204542aa8af90b2235bc77787b713d63f0257cc1150aaa359c77587b713d63ef22aac0110846266442d823d01660cec2aa49eb852a0044028816513631ec439487d31362279a475c021070201444f5816511d62924394872d029209bc233910f0f0a03c4084810302021134132812e8567112c008800f082a1b9c1ed83d707760edc1bc85710afe0b9c25482b300a92ba65748b5d1532033c5ac8af896bf19fc37c867496bb033c225859f16b5201624c829908aa2014407880d05b20cac8329059040e198460a820b0b4e2ea25adc011082a1b9c5ad83bb0ae215fc32a84a896b7004420a86e70776160c67e84d910c52d660ee8295110e1e9c3d690650fa22ea4599c81304d92ba65748b33019e16440088b5799f61b9a5aac3e316692cfe1e98d6d11ae283259dc3cb166f12841dc4b35841a2752599c011019e33dc3734541924a105c6b6854114192cc616486a48d2b163434a4a7d83ba29f2597c0d11fc92cb67de85911f812cae0678f2e962335843db8fba94f70bc41044a4f8b1a29ea31bc6370a411a5e2c687b70e0e0b0417e86370d2e1b3c17882a48f3f1e7c2ca8a4e9533033c78a4a97832e2a5a0cfcb1104162a640cf4b11840e081416c8223112e41c45e74b0981a23f22582c0d115392b8e2c98ae29607033c7934b0185b231ea57fc29515fb221c838826c95f703440678f2295f333b43db8f20844b033c79a40c182ca028404e822501811a563be869504ee1b52452c295110e22944db87ad102e1ddc3e88455020e049413647b78f6e1cd2579caf32056164c8044af38b22165c8024af19f0616648184aed88da1022557caaf0b2a16648154aeb819e3c542ca8f4295d3033c5544ae79552034c5554aad819e2ab2572c0cf1e892b8e068903c95c303440678f4e95bb033c7a94ad7819e3d52549c0cf15252b5656a85950b32411256acf950b223e42569d0290b2a3e0a568c0d120412b367df88a91dd92b2e814859120612b0e3ac87a2957b03447bf4abb803e1ea2557cf850b223e02556c0d11e812aae80f859120452aa67a385911e85229639d88a493d7059417d81290f0e0b64095820909a627aa552ce7f0b363952551c0511c892a460678a90953f3fec2c88ffe953b40442cb904095331e743d090530fa22f3c1568896952f1ec44cb4a959d2a164c73f4a939ea616447aa4a919e9a16447a84a8781a23fc2541c7070da929de0ee8a1d179d29be1f190a294cf013c0054a6582ca041a0d5c01103551cd6008873494bf0a544dbc7af0fa626da52dc3e3009e0fa252ac25d03d1293e3cf859b203129260cb8a43a142002c1ee881715220f6244cc8991f2506ae11b82050356074a51ac707046e27ca512c04f0f61286e0ec8d0c903f207c2704735846e1cd410281d304b20882502c36920e2221a4fed071209527ee0678f3093ef04bc3c487d293df1f4c13540b5816a01ea4f5c3db13c3088c202876093b30a5413348eb91d601440b284050e5a41541ed87850416134c10382d9025d27460fe81b2939b1d7c04d49cb801e086c3e2832912fe036c0ae81b303d60dfa4d0c82d0b5918be317878c93370b643da499784f222b2414c7b71052063c2bc818d0afe2f024c3c4ff07b525ee14a8a6c91d701444754951852a25360ed88f1974a068a475d0550cce1d82463c0510f5122de00d83e8915f03447c548ad8f461f4c54143218b9e0c82454c0111105229e0ee87a30f5e228e0d08667179d221e0ee88868f6f00443db82371143075c16281d2913f097c405489da0fa28fa44cc59b203522562698ba691171c1c2fa4887852a0712442c0cf1e31220e643830490ff) (ReplayFast.packedGroup 6 0x185420a86e7077615c42bf84a88c5f06541c0862e91672a647b481a901420e0414a85550b9e05ec52f8acd1d661ddc0b28a3e8aab065431742ef878222b20d4c9fb11662a2406885550142004400782ef03522a3400d850885df2a1c7e38e1b032e0bba4fdc8b301a22dea459ca8901a215540508011001e27ea0d4c011001e065c45981a91f452a2654480d1032a00443738509003631ba544caad032a03441c08b2f02f6297c7748e0f00a228524fdc9fb1efd1426008841515160edc28483d69337124442d4929814206544cd42ef9af602840088ae912520cbc3798ef5080a088c74a804d016e0d3c869809e84070dfc54482ef04052a3663781a91bc927ee80f8d6103523eea4cdc00f07022bc222dc45b0b1d25260f68d0c83532ad40f681b9035206da39acc2b00e5162669186f31cc50c8614a83208aab0e140688555151a2dea2aac0d10e6a16240508abd155a358408a85550de63ba4744805107c62a5c707473581a21cd44fd859f070a252459780d10e6a27ec1c0801107f608dc146899b04112b561df8e0e93f70284007838115aa27ec57d8b59832e2bc68458b7095ab2b545788fa3032a02840088d3b15d21bcc5ac801f1ce52bc656a80a1001e0e040cb878d0e762dc40508011070234a457486f316b6007c7324ad581422dfc7d1819515aa007c5788e7296ff02840078381032e1e3439d8b711f751cd6068873496f7004468786e69293004437384150b0625225bbc6f304361f12120c423048217da5b8c29508e62afc0e24b6b8ca22d7632582cf18992d6e5c98ec696b30e044638ed695ab04541c0878d17262b525abc58f0c323d2a588c2951e552bc669d86f295cf211c2d441c7852a071a566cf8922063e1a3bdc38107c608343bd4a6f870229ba509c7b114bd028606880a093d71ec44db47ff852a284a133c2230ffd06ae10d879b1175028605082670e6a02840d5801b15d6383a0d5c1ab159a0e040508195070a2a3455680cf13d62b562aa8ee8959b028459780a104ce2bac7b54aab852a1d4254bc01b0f6f0efc1f444219ae213642a984a88357099c05083850842099c05081ab0e6b004468786e71efd10867b08a8d1f75099e06880a104ce34ec00886e7165d099e21082790042099c010842107021cd454b80d1022a066405087b6952f014454b473581422bec210861d070a03440cc873484cf0a544e9820b040e081416c822304cd108606884209523129417e4a8b80221b9c20a800707b527de1058061040a088c04d40c1802207540e9828d0181156e25283ba884327dc05084211fea2d747f2442193ee108414a8b5901422aac050802103260e04008841d152201440b282fb20e6041c2488cf2884327dc2ad8a8a882310842088584958b129c21083ba8f6f15547638cc90f6d156e2cf8115033202841c2859d0ab62c42545c9f701422aac050841d15162a4677a85911df12a2e050802103260e0454585911f9635fc4f04a8b9f8e35ec4f0c9e116c527de4fb80a10022167c2c88ae716ae02842cf80d3152127de06780a1155a03445ad49f5883a3be2475c5270a0510a64fb826c82f7033c2aa40ab82f602aa173c4a719fd028605088eb05ce10a400d8e128853028447582e7019e3d147f4800303322bc423689f508521f541c08011159a297c14a800b1516049c13649f591d6066405082e715e211b40678003158a3d12173c44b0b2a0b9a4cbc4ff07b123ae05088eb00423e0c01080a10022344c37348eb814223ac4cb8ad51d662bc423684290faa1cec7b488a913ea3d7a56ac8eb132e2b52572c0e91c612b560508fe9159a2d645658a9f88da10a4549c27910fd265e4cb80a1083a112c3358b5d083a033c755410384de052422680f10212040a475c8eb01422a4c578846d00062b1454c4a939526064c47580a1158a2b92549c8eb01420e042368acb0326033c7a280510f62229c6b587b71f7d23ae4758997882a0c52475c8eb0b3e265a475c46d014223ac549499788960e142ce80cf0ab50ace159899691d7000c0508ad511d62a7a5b2c04f1c61227e3d781c490b30e041f1804d21410f8618e86ce8143216400180cf07c216640508feb165611b42aa8ed5113e2b161c08b9308512aee2368fea913f006c6f9485995d60f8234bc051157502d60a480b487c30e141f0859f0b3a028422580cf0d2e156c7b446978042000c06783e101420e0434b8b2b158a3e8445387b100a2155476a4697819e0e141f0859f0b3a112c2ad44d786fa13cc27481a487c302841f080210036373a1f0c003019e028422583e10d2e0f8c1c084d708da10a462b8859172615540748e2e90b3105459546978142004434b80210ec734143738f688d2f000c0678385089602841f0859d0702004426b846d0722217c62b87f7092242441dc9097077a0f2c2698697092e15540018ed519720df452d8e2e8d2f000c0678b2b1e22370c670841706fa3a9459a8e3e89af00446a186e71fd5125e02883e887c31644067855b1fcd0f7e1c090a08713108c1208cbb113e02ba141c12f01fe09b2070c787025d030611189e681430e04070846d09ae030434b801f003606ac0088de3052a15f44db85cf0ec61ddc13d9093212e114424884930932125c1dc83bb10b60ef4202838907c20f7c06788590142330c2598ef11c62087417e82c10436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aae05a8f96951743fc81b466b804211b43358a448cdf2bac3374875941221d240fc5710afe12a444942ef8702006c17747d7903e1f5a337c197016a02841c08d6b0de63a3400f866f1f7e297c3d880cf009e3d12337c0a10cde163a544c16513cd29463e88a511741289624c8451052a2892380c701031302840c48011151604544948a88953301447744a8b802222043738aac93f709e44fd4a1587022852097c165025d2a260c480b515a127ee0cb834920aa1f4c53848a9852a1c0a0c4c189115126c602782828cd71f5445641898cd6000400f80210142163c3078615016a05ec4d882e513f611b454484db03112a2608a800f184e05945bb8e3493f73e546c586f31d3926c66c88f990de63a7a335c0a10b1e185430780110142045449480b502f626c40cb80b507020044396800b0f0a22b4236866b208e059455e49b180a23bb21a7c19715550a0e0cb8381069e0bec0bb87850fa20a0a454c0cf0142004449480b51e89228e0678f568abf11b42af471788da137a2b0c3670af20dbc17a85608dcb09ec0f346b7974a0682284c71703410996105822314ed06a60ee88a282a70a6458840c1852a0a647e640b581a2054c050801104ca045405a8929165d02d600880a104ca045449480a10b1e054c05a82651f4206a40108193070205ec76a8051172605943948817221e28fc7f689fb0c1e2aec4bb40b584ca054c54488a9035200840c9800f07023b5402881650e5a1ca439280c121a641940ec8ba904160834102820704460b6404d8129016a39c2132c153035200840c985091655054e068826502a60454050858f035200840c98011070224a40bd866f1dd23eec0288165052a26c2337c01107f608dc39587010ce219bc0e985f50dca0ee2132c153035200840c985091559054e0d4802103260e0413286b70932054c52f877721261ec43a8caf9147d054e0d486b704ca0a6424c856502a6195422580a116fe1d424f5c05102ca2dec17d47518b1e1d4430888c795323f123a8c7011f811ade13281a90042064c0508381118e084c17485cf0d6e163c30885090ea11ade55b8a6485d3126414b819321021e342c5906908e61ea43bc873b21261f6c13a8a3f10ce1154331853f01261adc17448c7835200840c988c70a121f1a463c2650caa1c06008872b159e0fea132cacd022a112c0508b710142163c1c081a904ca2b3446387010c22084c81b4701822a112c5b88700918f09940d488c713d6084c7eb49eb84ca2b344638a8b035200840c98011070215044f58d9314923c22545cfc313d640da463cacd0142163c13281a900420e0430888c715162b325bfc11516e1231e0c98fc32076173c45488c71de12b3613281a90042064c37fc5090dfd1a7601085088abb0f2c34e85c284cb06a4050858f0c2a183c5668265042606a4010819307021424190903884cb2b34050858f0c2a06a4010819300220e045bf846d04f2054c62b82650aba12447e283b9082e0ef4768838f17261fea5bfcacd0142163c3078615089606a4010819307022dfc544c011022a2a225bfcfc1207222a426d82e501c23bba566c0a10b1e183c0d482130ea22ade0d48021032614224f5c46d04c91c06190903a84cb06a4010801104f2054c38084910ff60992455c4db05ca0386028816501c20bea380c7d50f4a004438047c7819e3c82323c8670932191a381c19700a227aa0b4cd731599059e24c8a3f10ce0a7c55b866302ce05940b481c50e06090c45587c7044d2896407881720a61f540e28abf15bd18be00f8a248a17033c79541a98a1618bc54581a896f741cc0834b71802224a257dc2e5215d142e3178afb0a152d6e65a86f31c592bee575862e95e311b43ef4a8d8e623caa4e5c5750ada10fc28283d48c5f18bc0d489cb15192b363798e90957b136c172812e956b12643f18b0c9397004455e8949156a272c5664ab5956a1caa566cd370e55272e0018acd15e211b43ef89ca95e30454395823706ce0dbc6b7820910aa0bd2566cd670e55272e4e58a9912ee203482c81e718da1caa55ec0a10022003c1c080cf16ee05ec79080031f42398c762801f07c621641e0849708da205c1de8fc1077221542488ab71f892ad60678cec9397028488186ff014222cc88188a913963a4254ccd770e552a3631786979a161cac7af46938c1e1a4a317c62f15d61a5a545c11508960044544c0a112511a4e349864e9253105437383bb0b1e218c2b8857f17cd1a5e0d4862f0d2e24a2543c21b041d24a605089290b9e2cac52f909314ca440c42a86ff0ea2126444d4a65819e3d2a4fdc6151fdd24a60ca80a1001e0e045788b2a8ea3033c7a346ff819e3d2234bc62f035227ec0ca80a1001e0e0434b85cf02f62ddc2598e9300a2007c3d88a5f1fdd1a5e0ca80a10d2e11b4459800f16ee39c474984db0dfd1a5e0ca80a107021a5c81c8d6f02f61bcc7f58eef1d1e0a541728051003e1d4234bc195070205ec107821b125239c434b8ed493f706a431781950142163c42a89fb0c2a2994236819501420e0452f817b2126114424c8ef11ae6014437987b1003e3a42532c295206e297c0bd84990eee299477749fb814234dc2c786110de63fac738846d1167007c537462f916600443178d050dcd18be4598011052a18bc2e789fb1a321b9a4fdc0a10b1e06a4459844b0022) (ReplayFast.packedGroup 6 0xc14236808b032e0e041098499053219ac55a845110be27ac16c880f102e443c33887230ea2165445185888ea32664756472394ce3ab42ca8b5b07c63b2a109c46d04261b847c3859502d2065c53790328dc3065c4148a671d7a334c2ca86f30e01084e23682131f8609e4236838106d20a843ea8051115a00c477846918b2a2dda338ca3f02422af2182c08b0fc60c143388015003e006c0098dd91b4e31e42ca821b109d19c6182859f070219c481b8abd009e3e147478d6f155e1bca338c1970702299c0958499053227ac75d8cd10b2a1bcc5558abc8257065c3f183811fae3e6c784829500a2059441489eb05f60a84233844d0f0e09bc095814920ed0c16010819707020c1481b82991c2a3f040ed8750860b00840cb838114ce0c1424c829913d6284c76645cd90ce0ab458643058042065c1c08fd71e1201443d8834f0f460b641038bd51c490bbe00a90be8543065c3ff408b8b3e022c15085cd0ce200cc8818595155e342c6e9846d05de0c1475946718b9a167c88185950b222d840cb8aaf08da2b4c7af88b31ca60a543f183810aee00c4074805113d60d3c24882d905fa19b610482c1059208ec15245cd8b3e065c3f183810b9a00cc3159103159616446b78e15060a3bbc2bb8b551d1d18ae019802108da09e439188ac8b9b18542cf91030b2200840cc8197070218ac2368a93102e21ac45685cd00621f4c3d8850b00a22b92315c021032e0e04596862b00623bbc70a8051142a0d3c3d182d9100e27a2315cacb032e1f8c2bb8e8f0a1608343d189e91c29173623682790c5611442e6904a85430a84881455f803e157a159c2b30549157e00d8d9718ca135a150c2a109421a6416042b3858a172a150c5910b2a112c1c289c309ae105402a83db07ae182c274840284270084159408b8116157c2ca859104261644150455f8116157c3368727207119b6236866d0fa619c47e28033160209b444b828d16d23e22338c197052a09b41b4904b05b23e2413780290376266410d8ef31c323a4c81a801b10b119b60cb909308a2124442d8e190ce23bca2afc731054310542258115153e065c150846d1e16389c00d83d710c60f7444283b48543105408a844b07b60f5c43184d307ba0ed484b83bd14062032045c7e309b60b9404585950b2219b42af80330d220a8459d8a7505ce119c23687331ade2aec2c280230fd119b62c88595082a21846b68a0d006616e424881d5051a1592045c66d0e4e0b9426d87e3011600cc566869180660b944bb88170faa1a44136408b85ca065c225808b08da3f0414a856504da12443e9885b1c2a1b84338c0511429022e17284db12ee0d7440b87d504da0a547e08ec50846216c01883b70922378c1de801b0115157e17283810abe11b47e08f85052a00842b2834f0922014442d8eee8abf0b944bb855f102e108c42d80310faa0edc248826d077a25bc14a8f5e8cdb1c9c20a8ad70b1e00cc6b68a0d0ce219b40ea85bf0be52b5e20a844b022a0e14430841507ae0f6c43189290a4a0ed400683c916ee100a430c44b022a2a7c2af846d05ca136c1eb886307ba21841da8295077a09b43e9827b071a305400d8dd88abf0b944bb835d102e1f5413682951d5a157c7664ad18702007c027834e842740e47c4821320692a7e20b8863153d2b362368acc959f059414a842886bb0b9426d805106b92b362bb8abb9d1e007c02782831c2917b62f686be9557013c71b486188da112c54f8deb10c2006c0288282953f105c42b4a8f8aee3a4a545c0310aed299e0188ae894a300cc83a4a4387b61b142f9496f804225ba36dc6db101d0d2e1a586609427062452f4195832a284a0c3c0cf1b95060e25f86788203060c0c38100937b34cc3798e6c91470e0400f8a669013173c4044747846a0c3c3a34803853226f23a3c74710060cdc17a4885877a125a345c3d30d1614120d4c73b03511f8e225866e8e031ae438080511c711e6e24c86b08e03007c3804751838a1ebc0c4c1890f611c0e0268e708e03013c35cc381148519be09280b50cdd1a7664984508cdf004469f86e71fd118be10586218f36081a285c3810c5d0496310850b004219bc14a80b5024a0e0400887030d39142e05080b5024a142c00f8d7d1f1a1bcc74b450b816a0494570866f052a00447c6850b00a21a765688ae91ded19be3108701024a0454050801112523eea310c0b5024a2b82118c26f03b208c2285c19701420e040078a5105f50ba6310906a831312643374125824a00842858381031212641748abd14be19be3bb90930ea10ba60c4850b024a126414b802107020ba452f909308aa19bc35986b90cc60d2c835466f816a228c0508189024a19ac05a8aba831319bc0c4850b024a00840cb80a1070205ec34e8ef1153e2a2c81d86ff80a20b941a7466f8312049401081970dfd0496285866f031202d452f877721262aac24c8a3f08aa2214092906b0f9a414c19581668cd7126423687e31489142e380866f0312065c050838100222b34010850b05321264335817b151e43fc567856513d63b42567c1970e0219bc566869d0f8d2a3e54789eb1d99142e010819701420e042858a9f1fae43fc7ec82e509b605ec0708ece959b02d47b14a9f80422a7a55ec4990532065c17d817720e61f44083812516192aee2c7861115ad2ade14c84990ac9)) (q (ReplayFast.packedGroup 6 0x1ca16dca3505b5040e14a8620804b040c012424191d61b3a0d8c033048232ec0b3c26112950096012838102ce06c4045803305b708dc1fd81d30e1627ca0d8c1150e8e06c402882b9157a40ea0d8cef1156e3bca0b3c02502ce00cc0458a3482cf0094019808b032e1f8c1c08167057215dc749903514b60ef45f58189846e0fec61c89f282cf00940b38cc30e5600920b3c1150e8d02ae11181c6804b02ac1c0802500a22af40d88fc2804b02ac0128ec51f8600c441d81970fc62c343e985770a16398a012c0ab01161f8c1c08189205a3bc4018801305b60b6410482070446082c0e38a77009e059c0128e9085b70a5457e82da81570e0405582b9011606c47e286150b1e0ba416c8615022a112c38386d50d9e149c281856d083e1362174c1970702014417d87d104da0a3407084d305723f1430a83c110d61c1c18285210d9a3f0433f86d708da189a0d8c381115102ae04587e307020ba430a858f01560b640d889991d8a082410382230416071c53b804f1d6622ec71841b19f7a3bac14a80310026081c0d8820b1f021adc190c1db1c2102ae174832101563b1414a826d0f9a414c5368db4815718542c781150fc600c456280130a82215411e8209061e081417887bb015515063f1803101160e1483a859c8643022c3f18fbd1dd62b4401885771d150ba617482d905ca266477942e98fc60ba47e28ef315a200c454742e987020ba476283211dd90ba626d803105d21f8c2bb8de31362398a174c295133615920e3c197038d079e14a82ee825729b43dc81e68207040c09582e90116065c019844b070a0e0440f89e085d3299c17487e3070218dc55e42e994ce334c395412b82060e04095854100660f04456846d0fc6065c04580510e5200cc00989e106f219c4393859905d2088c40546718052345a335c7e320e91506019812b0a8219ac39385990df919ae3f180130cd619c402780290aee38aa338c7e30026065c225838100521a141ad8dac8cd7022c3f190751d6d199e1df81e51ad104ae3f18541025618de01981150aee022439542e9806605943b089e7080a0a345b181d506ea07fa095c19707021c9417d90650fa208dc104820505b2082c13687391751040e17486370116040c533812b00a2013c7648ead1d9e2d6c57885991d9904ae1c08abd14ce040c04581971fa63d94767882908da37b40958a87077e39ac52d8fd482070aac04581990cce040c028804f196a3b247678e2d09320a642b28ed109ae36bc0fc83bf03ca2ecc2608bb882070e0455e86670116065c1c08fd31d9e20a439290651bda27b440981028ccf1f8c018841707b6134c333804f0cd6126414c88030db61152335c5771cd5199e20b83db09a624941ee808b032e0e0433387b7100a37b2333cabd1fa518de174838103120a545338637032a1884028804f1d7a086c71c46378702062414a808b0fc618dc0ca862100a2082c3158f028c6f0a5431b804f032918de01889250026188403b820b1d3618ae0ee86b685d318ac1744103832e014417d87d120e6119c0b281028c57022c200c4150e0e0f5c197c0550bf6110468a43058e0e065c02882fb0fa21634070826d09a60a3431b86cc85df221c0ee87ad0d6e1f4459942e988960454045841507b60f5c292868b0a0a11043868d70850700945bb416985ca200a0b3cf8703123d7a094c26f021203ca045c7e302ce0bbc0458499053215941c0819713d6059c01981150896084c094859121fe24a4779412982ce084c0458381032e126414c89eb00661f8c0098abd009e04a42368ab5115a04843bc81068253008c71b410381c204a4081826a8117022c0b38381042605a42c890ff05063bc415c903a850700cc0cb87e30702004c14182b91b2a292215cc19711550a0e7868dbd09b60b94141804f004638e20b4c08b02ce084c019838102d23bc41e088ad08da40da109c033110505a60b380330116065c1c08169105211b46c98a4882d3299c0cb8f0919a611b4315832f0e023af420088ba82cf022c0b482130036008400f80150b2243fc15c8499053215946ee89bd0042007c00d859121fe126414c85651bba059c16c88bb1b550ae66ed82890ce1059e58687cd0fa6443c829832b2126059a109c169011616440cb838121fe084c24c82990aca27ac0c48ed114ce3f12109c59121fe065c1c082131fb2136c17280e11d9e299c7e142138b2243fc10982b885b70e041a78ad100a23a447c38ef1004a416a15cd03b0fc60e04172834f15a201447488a8b1de1084e14a859121fe0aac08a87e30702299c10982b905b61b84233844d05d20b6417282071b2a3c347ce8219042a0a243799077018a3a845ec80b7138d0ba61c0834f15a201446698ebd0de638e216dc19705b609b416c82e5040e3c34105805120ae27a216dc1db0f9a1f2c82990650382199c4f442b99c521bfc6de4213832e15944f58f0c83130a640cb81890f5e1f4c174416981160c141098015003e008400d846d0b3e19ac0b4849905322ad422882d905be0b6c4078817221e414c19587d5020e0414080904b02ca0ae413786910ea216540dd821b1b311a46331866110ce071438a82430fce1d120b4cddb0b2a05a2338c5950376086c6d4466b94ce19ac24c8299156a114416c880f0412443c8298223020e05944338dae8cd7376c3488da88427) (ReplayFast.packedGroup 6 0xefc02683e3103926460c8818f194235546658d83016e0f8c4e789911365262e1ba836703c6262c1df8a0f054a29324c5c1e3197a262c64a48cd86f2160c0f48c71133a23341148c6a919b06440c6829b18be26e46308c75003e0044006818d031e233442c499d937206446308c67031a0a6c1ba818b0b0615e41b383ff14fa318c1528c6902ca0a545a68b0f0b4a2d0206fca8f137200a4009899d0ca6037c3914a938322063c41080b7119222e402288b0933b267454b8a9f15562a4c69080b51a592aae63580b518e92a4e0f18a92953f32f405a8ccc952f355405a8d8295272a3c4c5499d8322063414d8c95016a328a4c5c1910316063c00b80b7117226744c580f900052a3e1ba837903f929f617984ff016129be85484a894b7414c3d84a4986ea06440c58367031e0a541528a0b161e26bc07d804117720eb45264a358ec2229a4c8c045132128560ed816d82da0712509c00d075120a650988291a55284e0ed81e31a21280e1c18a02942300840d14a09872603ba501c92908a927ae3a08e8301dd279e3b08a1090770dd41b7858f148e165441d49e1831606340a049d5831a063c2408c848f570e8423141c3813e1eac0e149cb8032076c4e3c80b034526f60c6818f04de23345d349bba20615824d8c5950b26270a4b7c7130ac125961e38e4c912b04fc0a082d9112924a60058816924b02dc1b3837506de0de45838d0f1aa606442c185791afa088420183e3041a26ea475c57f0af2123c0c6818f01de00a44e145618ae2158245bc0510ec122ce6618c6d1042326201dc295053e351201bc191031e00dc4d78035141500de0c8818f007600dc4c648ab8d022f32454c7db0fb9228e0c5818d019e050244fc571031606342bc8141027e0bcc280480b8ec21e8a03bc80b00ed1e3e06881248007000c3c7488580062c9a3b8c0030ee1220e0018aec8d73000c35c487b80062a5a38bc0030e2d218600189ea90b3000c42c44978006125a41ec00314f91dee001877a9073000c5c947f1800641521adc00306b502fe00180be8f53000c3d444df8006137a204c00308111ca600187288e4b000c392472d80061cb217dc00305f51e36001878c8fbb000c83441bf800606fa2c5c0030b151ec600188388ec3000c3d8400b8006002a1f4c0030ec101de1c285830af21f741b7837900ee08820cbc003142901de43090c907a6001c1c285830af21f7410583dd00ee004c019803107d2065c6328c6718c600843f88c6f0c6e31a20cbc003002600cc1c0801b107a415c00d89e919ba1fc469481971a3d20f66818cd70fe2343c31b8d0487d3000c1bc837503ea001c2698381107a006c43d8cb301c2059416c83e90e5a082486982230136010402190d090f7000c00d83810322062c0c783e90e4a41944f48ba9196a010c0228165131120f6003838118ca0084001883c81c3000c0704861870a217e2c1857907f120f682a826f0e8120ee14587408f3318543cc482983ca078c68148218006275240fc02905121d0240ec003116d203600183e890171f8c06881251a750f7e00183de900f20145008a690b092016243848b0b090446014811101e51ffe16987fd84b207f2139ce4704e60f1c41e87228fd3164c2e4447b8aa212a20eac1d504a6075a213c6f1084e11ec37a47e7898620f2270c7eb104213823dcc59b036d1ede29a86f68f1f2c9c44f447b88f61bca3c3c681077e2f32399c2c70e6502063e285850ac602023bfc16511ed1dc61c187b081171d3c13d804b01160e3a3b7c0ed01e614bc0b0476b82f6004a3a8c76f0efd1d1e291854d0b0904be028812e8a8708ec2a14745a006136c80647399e2a3e2426d8f7e8e4700b43c7470d9f7e3ebc1f18e628e173eec7e284db1e411c262f782048e0314941e985068dff0604282852507ad1bf6309801108c200342cb86848de7184c23144cd899a1a7a370c41f0e11028e03e843d0146307a36dc2c122060bf416485930d491b5e309847f08c11a4629184bf0a921612342c68507511a2e46b83ef0ed60f6a342c3ab11ae118a338c3a9074e12fc6ac46098c1218dc3f1801b0042007c0128015082a0f6c1eb8d971b82319427a81e10ac518261c28608856b0a2415a4637852a10541ed83d709a60f744db827b21262592304c415052a18844db83db07ae086c84984d30a4a115420184910abf10fc1da454182aa25fa285c02916b1064e0c98b34899f10e44e54177870605da262c57b0c111006018887a86bf03441af437d80522822191c6130645065e1ed83d709a60f740cb41e182aa2e541e580ee83bf07840ef8e5c834b069427a837c8797133c2624197832e0e040bb83e909221ff21e0c3cb0ee10d76166828a85d3134c0a341a586fa13ac0d24129820a04a4825408b82122142012c025002a1f8c85f80250036022c174835d043620746f1435d81160094182c01b003e367a118c1bb046206da174c08b004a006c0108dd28117009400d801f002a022c08a87e3002600c41748305043622ec5bb820505b2166411183c1215636bc6f5846d15e20d746f684011bdd0f06012801b011642ac6f34305870236646d182950aaa36942e78dab10aa369c57884011b510ba600a801b0042007c1c08dcd18ca365c14a85550c42085c6eb85cf1bba157c20a840d172a0f5c0f483590bee03d4077823b059a))) (q (q (ReplayFast.packedGroup 6 0xaa201ec4530073324462f837506f20d9c64782a503fa0a5401b403586aa017c01a80690ca6119c2cd8015031606340c78c7105b612346378c6918f21f7c63e89bb019e2c541378894806b062c0c7803d006a00e44f8405f80d20d542cd801506ea0dbc1bc83670102017c033839305b62c1c24c8cab1376033c27fd12907ae227a033c01500d2166c1ba818d06de0de41b3818f05b603bc58380cf093226ec655405f802a01a400b805f0726019c24880690afe0dd40c6818f05b603bc0788c6f019e0a2424c85610d4a31f430a867880cf01a42cd837506ce0a9415482db0066172a02fc19103160634033899500be2a82033c1910316019c02e89a481030d5427f8605010113fe1aa84ff0c0b01a42cd857f0ae20b6c25483b10b971cbc4dd44ff8322062c0c789a913f200d462f435586aa0074218c01918bd0d561ba836f06f20d9c646815b802e3192040c191031606344d4805d154d01de020809c80d30d54034815b00ee15fc2b885830af2100c011808082b701a442f860502b505d626988a282b701a442f815b143232f20adc431192a0d542e587c502b6354c0448ce502ca01a40c8818b02ea240c45a83d309f224046ae809111f2080447e82e51a6905d61aa815b1aa60224672808509fe05d416c80b109f234d41728d5c8b9710c40118c9489ff056c6a98069137232f427f8ce50112217a27fc11500d2059442f8d57010a0054002815b1aa606440c5818d06de15e40c780d101de120c6ad86f718d6020c27f89ad09f21b646ae44318af2160c218806882b715e42c180690862056c1aac85f00d1056e64a8c6b14320d541c1857f0ae2062c2c184ff019e056a27fccbd01620b640c8818b19ca05d40b2808313550d561aa8191031a0a6c683801918d50d560c8818d053601a41e98191031613fc65e8355015a172c111802f0416294a27fcd57000e0e0c3b086b919ca13fc6ae87098b9e162a35cc383000e002c40b8d07031a063c07082d9040e082c3f8826f148203c2034c83b00d2005400f801b18be025e0c8818d00f901a604b8069132e0f641eb89b909a613e420286b9199232c40128cb88d730e041f4836706de0dd41bc8af70fc615fc2c1803b11d6291c1e843e981c20ab41f44069812e062c0c68069019e1d9c44f406999da1c244dc80531986059403486b9070222ca034c191031606340348aa100c22692034c19103160634034806513291c263848c988d730f8c6b540df8932280a055c16518021cb204bc18b031a02ac04b883b070202ac466800713121ae40448d370e82348c1a78015003e037c64c4741800e31b40cb87d304da09ac146826f0e8200341fd46b9931202ac41d88cd000e134c492881f113e26fc4758c91003e15fc0c6818f14061ae4248849908ce35140778731001a224a40fc381137e23ac40f898b003e0084644498b831a063c0058761102e1f4c84b8ad904d524960558989113e20ec4668115137e34ec00383810322062c4ed801f069e34a464f8cc90ec21f4c135826f0e8200a44928c6e9313033c05548cd831606341ec814101a61f8c6b0483b8e0a3532055c5710322062c1b7857906ce0bd405884d30a0e0f5c1048405044602ac69a8ce51aba0b948578cbd193e42ac69040ab86ce0dbc17a85710af202c4283820904460f5c20283810156338441d801f07d2286465c483b937e3242055c36706de0bd42b885790162141c1eb80ab107626fc657483b8412088c1eb84050162134c50c89bf19062bec64040ab803e0e041b3836f05ea15c42bc80b10a0e0824003883b015608dc66e483b803e0e0411184050322062c1f4883b05ca335464f81c71a6520ee1a78a19046e32d240ec20b1a4d1c2601180df8322063406f45cb8322062c056800d0f890b6e06889d4826b04fc0a082d909a626f206fc07d00ee1f12044c0d309f6278201dc03b148e15fc1ba80df0d420b6c01d80890772004400683b517d60dd40c685930b86172414e81350e110b6e01d80890772004400682db0c3220ea16dc03b148e02241dc801111d5037e1ba808917d60d9c152803b148e18540da8a911456270a044c03b148e0dd41b380890b26165406f82a9094a270a06fc03b148e022406f8a911361037e01d8a470112165406f83030bf10a2e3d189e882eb33940708cbc81bf15fc1ba803b148e1a8404485950b1a15e452780df076e0034008883a81bf0dd41bc83b30be217ac0ba85ca807700ec01982da807b06440c5818f134600f44c440898afe15c48818a6e807726e41ba819103160d9c5478089054a00ec6348c6718c231c4632829503ba2814587890d135e31e404381fb17420084635403b81122a3c40e8a8f105215fc1ba8367054a037c507828b1a7a347c1df803b1a6a18542c787130d4a1482145c37506ce0a94414857f06de160c1bc88cd1a56340c1df8d210e261a94698828b03d209e45d585a11759037e0c8818f01bd23360c8818b052a292458789af011e2ed240ec82913720dd40c88367031e32d41528cb9052a037e52689af0082282a044ca8f13720dd40c8818d0b0615e41b3829b01be0034466881d07ba100c1ff859b14fa06dc044820b054a262c4c88ccb190232e40f18017052a24345d0499183162a4c6508c831922078c0b28295161d262e6478a93196920761148991131634846478cb51a5a) (ReplayFast.packedGroup 6 0x28c451d83c7100f15443b3449f8c2e118c23084e3093e04d227fc481217a16341ec83a9072613fc22f40a7814e1cfa402c68117461ec215ac02905691f1612f80c48f7f0a5c53647b98512083c307824b0ca11eae2988798865f1c1c197479385a207f2126c24d0ef7150c10242658e420994400476780560e9c1d484370afd011e08480468193097c0644145877e1d020a0c14119b205123adc02302aa213482d8cd902811d1e37288a68e8717dc1a385f28e830a5c455473d972213f417980e7028905365368bcd0f5e188c0a640a3801a028a322c4810c89025e04b84648e6b173c3bd472f89062e42395cb9b01dd1bf641980ee8147055405146e78706013c00b82fa84ab095446146c7863e03d2193c3270de11aee2cb861314b10d1e1a387108d7311e406c858d14d512d62c98965211a116400682d3145a28c21a9c33706a50bc617880ea86a3184c241839a864f0c744b44173864e05ca15dc4b505750d3616a884482a30d441a6815081ff14ac21f8134807b110c01e40fd81fa1ae450b80ff14151ae607c80fb177103f658d89e501fa2c3a19cc30d067203aa352c7d121221f0c13590970c4a1afa2c2c02d0066074c60587230f720cfc2c246a1806629d439e8135094633fa34dc011001a068c1c7826f10a11a4623a81348ae311fc2b8436186c22c32345cdd50fc63742342cddf1bd609e46e6467188ae194215dc62305761a3232ec40f026919362518134800f03440158481000d18e65068b790a9604d2313c54b0a4611d409a8133146d181682785f9a0fa041a2e5c61515050f3621b83cd074d09fe230827f08c9063e2c983a707ea063a2dac36b05961dba003c461000e1a122c2c0070e69150e00385428b07001c338457f800e20122bcc007100d15c600386fc8ac7001c3a34561800e1a4227fc0070d150f0600383c0834b001c0d244ef800e21d226bc0070e55080e00382028957001c59f4489800e2d8a208c0070821114e00384d68863001c32e43d3800e158a1c3c0070d350dfe003863886f3001c3734377800e12221bac00711b50dc60038c8a86df001c4444367800e235a1aac007070d0d4e0038cbe85ff001c42742db800e1d6a14dc00706e106de003895e80e7001c0394191800e0d4a0c7c007145d06360038a808317001c2774133800e04ca0bac007104d056e0038a1e826b001c2c240eb800e0dfa058c0070a4616143a3854b0cfa19d41da82c90b6a325a04bc0070776152c5bc84610f661932044c5cf0db21f7442187c30c4e2d7c35d4075800e01a41eb83db07261a441da405f800e01a402f90b880d30fac1eb405f8d220f6a01ec07504b500ee56183348073165c3934007800e05d401c4007800e124401d8cf300720634248818b002205041ba836700660a94006818f00d20de402f81fd012e056c2cd8011007202240c6803d141213fa02fc593078e00f61da83d3074d00d62cd87be800f00e401d808900d206340c88743006a0dd41b3818f1432001c02f803d026a05dc0758c9d016e02c40158b15006609bc15288c513cd04d601a8a031a7503ae01c803b0112001c01a8177052a34a401980b1807600e4044811500d206340c7888100562c5407580ee800f00e400388a280bf00d4634817718dd017643981fe807b00d45018cc8807700f401cc069005601a41b7836700ba02c417a8039078e00ea01cc36f06ce017405882f500720dd4154837900be12ac034859b0b060de40db820103d2163c36385f480bf01a41ba837903fe0d9c01c82a90afe15c4605815b012e0b6c254405d80d215c42bc805f00b9025e04b813480bf017c2b8857f007213e425480690b060de420a83b5078e0f5c0f483951486163a02fc05f00d1056e4148c7118ca077463341358316063c1bb4097812e03fc07e90d0812f062c0c78a1701f22c6a040c20d13d900e603482db0071019e3838521039217d201cc06706f2160c03480390b2607a42b885790ac2140c20a805480cf0dbc2bc80690072165c37b836701621e6417a405f85b6158201cc9bb05b601a201bc00f0f5500d61b38375006e0aa401c8015006a01a404b82db00be033c4dd896f073e17e201bc03700be00441fd405f807200540348375031a0dbc0c789ea80bb0b6c281403780be019c01c837506f207d402e803680cf0dd41b382a480bf01a40c68191006a1d0c636405d80be0a5402e405f8072340c00c8c6680bb00e4682801918d100f603482db019e227a01cc18d03220a6c01ac035007200f400e815a807b00e42188c88807301a42c9801506ea062c0c6836f06f20d9c0c782db00723244583803d03f601744dd80cf026a2c5202ec0690ca6119c2c9857f06ea32ac3508a2505fe323a01ec3c700d100e603482db002a005c01e83c7007100f600b8c6f18d215fc2b8837506ce0aa42548c7d09320a64033403980d2194c23382db0b26062c0c6818f1376033c58a826f007900d61aa8035007201a42bf857106ea06440c5818d06ce063c16d805f055212a402e405f80d20b6c2cd80811375017602f806701f61e4c02e898c810300540c7818d162a033c077846704de01a416d8017031600f64f0813f09a60b6401e40678322063456d805d1389017e0c8818b031a063c07f89d700ba264a01ecc6f174e31a201cc35500d200e4019836706ea0b6c2cd803d0b96)) (q (ReplayFast.packedGroup 6 0x4542cb89f4822b034409381ef014208640bd822b022a0d14050801106f216c44d8900b044a077414b8b1f093205942fc45b7852e18ea2d8c01106f2045405080cf044a16c416c82e503aa40322d8c0a115fe26c208ac115014208661a9801106f23eba08ac59f0b6205ec1158165022a0a540088a5f0c421ddc0d7821b04322dbc08381090922224c2b989730b8916c60088379014208921a2c0a100220de4801431b89320a640834127824e07ba120cf710b324022115c0a113663b720f7c01106f202847ed41d78fce0d243d141a98f4a06a20eac58d0481068e14b8562824f03440934137852a2282093c0a1024e26b42ca8137051a004414a8f5d03ae302c2dc8d6d0b1a0a647bd85b7137d049e2d8813705320a5414689ad0456028409383531bc1049e13c83830142049c0678f1f028601444dd4143803227ea093c01910fe205c1c180a10b1a004460581d703aa084c0ec85b70b7207bc11981a31ada0ee407587a30f4212441a283490fa2115413584d3024e0b64103831b028626fc79e422b851a26b42c880a10b1a00447da822b203916c609b8299052a0a344d680a10b1a00447d890150457302c0eb85b70b7219dc2f88d6c826f26b42c880a10022003c4dc85b12022404c13c8a270f9a1f2c8328e030032274c0d1820b041a076c54a8fb1040a081c109822b04463b7c4bf85c3026e3cda2d8c0cf137226b44de80a1002205ec4d5822304120b6413687cd0fa6443c3c48dc51386124424c83b91c1616c46d9888b025e0de43a249c3820e05946d949ab8b2202840088e091b8a36cc4d58a26937f17c433b49bd937226b400c859101420d4c4de8f3b1e3e18ce13c8632937b16441a980a1002226f413c8379201126f600c83830142279c39b805103b626ee761841d1f5d26e64d68595014226c600889b0936700441bc49b186f23dc24d6c0a100220de4802424185ce1c1c12085ca9357170c3e649a581e603c4067835881cb00b42cd80e50502044c1d4437386e60dac11086068d371a6c07a44e389c604d24d1c3e3009a20324cec2790fcd265e3408bb70ff119ce1da86730be5265625083b4929b22043ba456380322532263c4c70ac5264e082907d209d0e2629189730711228e0158a628fcf079400c81a28c7f18fc3f3475b819e1d6a422c5270ded02c62c680b081570144055424587060912054c4fd01511ee620a88a28ed7086442246398b321ee22bcc0310ed513fe011857885730e0c15c435b87020d6a1bfc4d506fd0e26019863882230a04088402f805e0e22147c2cb051d13ee27d84fe80f7008c03d46bb88fe1aea4c8c021071d25a619b8b728e03152c38046938b221a4a440c42317c9214630b8850909f149442740ff898e03fa38fc0210e3d077e0ed81de86af01344fb415182a20d5a1adc01b06b50e1e1e483868cf319e42a98676904f0e0c41340ad8022003c05980ad110225a45ba48a185323eda440c01111022e2a1a9c01103a70fec11b8d2703a622841a98208931b414c8878105008a07124c5c20d13d126266fd8edb016e39da4b7c5510aa617ca314c89704f218a43e5471b894204d2374c0190a11043e03285df021d147628e871b0bb62efc374496988860e9a492c18b14ad05f64928ec6827b153c19d813d02f9257e27983da851f096414749298a4a152409a49259d463b040128ec2920714942a5911a91fb134470281dd1bc123e62a584e9081604d2475c4a507691cf6466871589e204d237ec54304111a6e37e84608ab700c42ad45c380a22a2221cc0d9146610e42bf44198ada10622aec03303a512d6016859b16b101ee0aa807a829f0f1c2c985c30aba1a6426484b48097006c0a7906520b2012c084869a879b0f1c1e64317815a0c5c05740a98e7a0bcc4008013028e02a41a2c34519b51b1e0fd802b074a14c453c86c711211a8e38a912c883310646b841f784c207da12bc25703d113466e88f7503c63d7212bc2571a5d0b5626882d50d45236e75881db1b6518a641786288fff3eec80f8a051fc9063e013818e87d70fac09a46f3870606fa27fc0d3005613fa361c47f0de501a620580688c9f0a2410782b50ffe193a04bc58d012d0c3618680331cce075436148d78b26001a466c46508c622ce25184790269228e1da80ff07ad1b0e61580ea89f313e43b446718c261b0c338489f8c3222562cb8006911300b44b248818872111c05640f7875203dc220837690eb007c42c43cd8b260ee41db83cd0b2620ea23dc3b908f60eda40fc593103d217e22085828ef3186400340378b2e11fc30983a3006e0ea21cdc3a90b1a0e6a34ec1d90e451a2e00c8a148cbb107c32e44ef89321a7451f44b18056122c079443d8a5604d2053c43d014d0c460b2823f8ff2041c11ac77910f1049600d8021024a00541c280330026034434541cb8a92141a0aec23f13e60d0c0eb41258036007c0ae803320ea03440928d9a82bb12c410d8015065208cc11a84ef12fe02840ae801301d6072c1884605853e1812428c00f001a1e5e252817388ca11841dd8b790a96148c4b98134817b02f43cb8172909f152c21b8134908b085472480ea90870e0c394483b8aa2160a313c3c70b26129430b83b9076a003400889650c4e1192094d0730fa204a2414c5950b1d060e2648182904f24a422847c38b9e1f743e18808903f) (q (ReplayFast.packedGroup 6 0xe0413580e9116e1f4a096c4f3025a140c76f901506e23ec2281c5031dca014450145039406115402890931da6048c76144f39e6e3cf44018f2c825b000409687830f0a414c4088455202a219c7d84401882a261c0b081cd089a113c009832f01de0d64200877a89d33cc40558ed689b311b442e8bc2896f008400d8dd488f7076c268446983c616aa227c41502c207344c3844d065e0f6c274872a839b0b3428b4161889a058419781cd01e90cbe20a832e82c3113420a8161065f2e5421883db00ea0f5c29e84f3091e1ee42548a47065d1136006837882c310544c380f301ea0f2c229816117b214cc1ea442f882a15341ed4421882a0f1c2c98421142628ea210c41500bd10760178389878e22021b9c545080d0ce67b48f15004a3dfa11cc383200508b67f48025204101ce116823900e60ce41034371853e2fea1a2c03307110cfe2368499104d0c7e02c801285bf016416f431383ba0a7c4784311987235d41dd42e7806204e216fc4a5012d0ab63d187af0cd10a9640589e884e3008c2a04257804e0fd41d2410f83ca0efc00d837b14ee1ebc3d3874f04f620b40248c15021e16aa063c443018d08ae028834880770f8c106803b033508962cc881883df028c2c041d5877e35a20cfc481090616720c3c59d0e0e165c2c9832f09b215d42b683d7149e163428182f30d9e278c390415f8d0222a432f41519c9e171c5064143877a10141da412780b20dc2091c297136d04560b284ee81430b947b34059822a166c050805900221d8a080c3c5093a0ee2050c17b01a2033c08a859b00b20284008837902020594759410180b204542cd8f148143004408a8a7f0b260d4c12b80a081ab295410240a1820200440eb8379022a29fc02c85970b26166c05081270bea17dc2ab857f02a2222c09182ab00b204542cd801114fe15fc1bc80d50b262d1c0af8143030e0ee423d8b4109862d3c2d08f80830f016408a85970b26166c26683ad03f22d3c5a48b0f0b461134457415f9206140c2938b430bb62d420a8c1810e723d7c0a18b7d052a1c3c5a582a505920b0c1628b87167a2c742d186231131049e00881d706f2045453f80590b36003c09381810e72050c0f782e7026a3d7c14a8b4b067e0a941b983f702bd050e15581231695049e111801103ae0de408a8a7f00b2165c2c9859b0142163400782250dc217c42bf81270556054426989030a06149c29483a50d9e095416c8c1f0286080414c880315362c944cf80611549054615586cd0daa0c4c16c8891074a13341d6814305322d245a98657169d050e8558f64824f004408a8a7f0b2e003c0f786db026a0eb41d289030f55040600881d706f2045453f80590b2e166c0078101044a1b842bf8353024e07bc36d81d5075a0bb41d2889112061e62093c2ab169a048e14a82991ec904060c087391709036e24c831081ab045402c859b00220de47c1405981a204542c9859702020d4c008837900b2033c0cf8fe51fce3e847978fe91fd63fbc0ee81430b9e061c3e14059822a165c2c6801100b2034c400872105e608942f8812680b30344080801106f2045453f800f0af20d4c2cb85930b36075c112841f0afe09c41dc83bd072a0f140ad81f90db61a7c28682ab01aa307c02c80c70a4e3f9c7d0810102a204542cb81dd02462f7c5ed89b517c2187c4c440d5822a164c2cd81f90202165c06d80d51fce03f43a881e503ba1a1202cc101022a164c0078c1f018e3f9c0808151055604542c9859b03f201640918fa309323eaa0a8c019003a366a091c1dd020204542cb81a910923fb42d6865b0d0226244d74059822a164c2cd81f90202067c2cb8fa10456077400c8b1b136a2f745e98ac1146a14fc217808700b2048c0a842718022045453f8225083e15fc00783ad074a240c138847b0f5604d2138c011022a08940078a7f083e15fc1bc83ad074a240c248810106a6165c2b984a1149e17c4102820b1f42040408a85970b2608ac0ed89e90f3a414c58f8fec845737dc6fe86e31bf5089653f859307760edc1e2842083df0f1459b41d798ee05e42ac83ba833f0e0c7f2414389b63fba098c777063504061a98131028607740cf8100830f0ab43c041438022050c1bc87c68287050c068801106f23eea0a1c13102020e0c4d982791bc6075c028817b1d8904c608081150b2604c406780d11e4a3f1c1c181870286379a0c3c1150b2601447de841d1d9104c608083690fa604c44d981150b26003c06887ff070615e4775805106923842098c1150b2604c400c81868263004408081150b260de414a827906421cda080c101022a165c2c9801106f240aa080c1150b2e04044d98fc08203040408a8597019e00441bc8f46824f1b5425b86ce820304040f78887052a1ebc3d3906503ba066c08a8597001e049c1de839501a23a6470f844f0d15049e3bb801107721244083816501a204542cb8127204504060ee81ef0022221c14a88a50f5e1e9c3d684910932124c3bb882d0fa20404825826d04e209d416f84690b5a16ac38c868d0c0204c20f7c1ef022a165c4d9903083df089413c81ef140a2c0c6f481d700a23efc20e8eca83df089408a85931fa204542c983690fa62b740f783491c4507be08a859300a207bc814422581420e0c5848b05140a0e0c571811484330c7c3db41ef822a164c20e8efe824f) (ReplayFast.packedGroup 6 0xe0c16e82e30142006400588430156205c3af818512ee026c28d80b901761a8c3f6871917190386097816501c104be78f8f1300320d3c79640e181c204bc0418be2839b37147068165039a1264705867b1be20a341728428839b2d145c086ad170506960238383022226cc20a8a6709120f6c1eb84d309ea13ac0e681a50806110421f85f7076a088c2488455101e205c84890530faa1004110804d05f6005c16b42219d8636cc769837b052a088477044019b3a3984737837b052a08847404379809a280a0fac1f511f9069622689b3082a069216bce0d1c0e0a6e2e787dc834b07840d241f589a211ec0f28fb281c71054071842107ae10641f781cd882a01a4210829b026a0ed4250842e838303d40e680ee82cf119c09440e3808e112c0888415076a133c1ed8d6507ad011e20a804707b503562df8166808f00f407f83850222113420a8a6709120f5c1ee8525008e2e5424780e30e62164418183350b1e0ed43dc84410c6a0ef426385bf09ea06e406a85fa81c700f407f8047082a2e541eb8525070a123c23383dd0912134c08889b3089a299c87483b50a92218c2b0830307a6110403787270bee17cc3398649096e18f43c882230df20e443f987f50e96414c44781c101c604fc16c81f50d823fe481f8fcf110e3e3a0fac5d103ea173c7fc90ab1f9d07d625b8e97207a38743338f8c838307e407682d702ae150a04ac41509ea06941e08994808f011c20a83d70a4a0f74244803d01fe0e140888a67012a15b42a4854d09ea100c1da85fb032e0ef406ac223096e035460a87f320a609ec1c081c1092e17442c541c19e463cc46e481db052a070206aceb5092e3c5a04ac111082a0f5c48a80470a4a0f741bc8489007a03fc1c0850507820ed404a8fcf1f922a146f28fa30b9e035473281a509aa128426183351f9a17f40cb8f6103ea16447e58a450db242d43e541f58b1e172430d81f50596035a0cbc595050503560c988211ec2082c2ca82fe812b105402383d707820444292803d01fe14141c08a67012a17442be8ed6812b10541da849107ae0f7401e80ff01aa1d6413d80951fe637d400d838d08023fdc14f8196880300f400d83dd01fe26cc22684a107a604d473984c50801065e01e80ff02223fe42e78df5070226343d840958eee10541da8491007a03fc1c089b3089a0a540828107021202543b08197003e0fb46d04095882a0ed41eb80ff070a299c04a8087081a100c063857b0882270433984a8881b10542448a67081a069426a84a101960aac4e040d5882a0f5c01e80ff022226cc53387af0fa6035414a822184da412c16c826f040e082412882230eca070468d813f03b201e428f822081ab0e047fc87091fe5011e20a83d70a4a122401e80ff070204444d98a67008e386c7e380d50fa610642828ff11dea0f7414a826d05b2081c104820b0eca208409f80791d2910662a6841881ab00f407f8e1b0036299c77a841507ae0f741c0827b071a0ef41da854901aa10be0888415066a110403a40d589420f4c4428e94808f105401e80ff09120f5c1c08111008e388470e8de50b9e035452d842e81ab088c2fb844101a910be82782951be9011e01e841501fe12241bc83d707ba14941c289b3089a006c1df8d850fe61fd43a59053106a223c2188a85092e3c8c22785f70be61be42298e65085e02dc023445394ce13d43b280ff082a12247e481111f9e173c1eb84d313661b0416c813f00f2081a227c441158e1354201443186f62774234442f803636143fa87570803013405b806d029203ba1b8c56b0a920f441da4335822210542fb85f3085e0d1a197c4ed09c508ee2a68d70807b00f407fc41507ae04444d9841504760ed421f83db09da0f0407f849f00eb01d46b8423b8222105425284a3093a0f6c49484410e8500f620a83db0e0a044420a8525065e13d401e806908420a6c09a8d71076a128403ac3470e2217dc1b28ac6807b10543828e0309563ec4088901714ce3b7c197852509a60f7403a89b30476058c7ee8295066a0b64103813f041600f40aa84031cfe110421f80b7104217cc1da8c3911890cd62e7829504da1f343e79053111e29b43608809201e1be480985fb0e62088c43390148477105470184ab1f6213d44d98a6704760b647ee829504da1f348879053020e29b4248900f07820ed211dcedf07ba081c104820b044608ec0bf813f02aa39fc0268335016e27343aa432f882a1c1429284ab09a6044453388630efa14141da856d0a9a17cc20c8421070e16fc79b8edf0806405c7d88e0302ca24543018f730032076c47b8b2116461ab40704075882a0f5c20a901100d210846b88075076e33cc2a9829a80eb40441f78421207a10540348d71089a00cc1ed80751f9238742a681e3053604d41da83a90922128454e86b1208504464d9811084d70a7c1358866859f0a7c58f826b9572198a088c41502220f5a0b0c01f134504b6096801d002e3742096ce5100323672088c415130e05840e6844d089e004c19780ef06b205242298033086209bc2008111050a0b0c167841507b6134c229856b07e210341ee898714ce0814103822305b21b243658d710cee163c1e083b5092204b41358021003612dc6ed88031b9d09ae1c0826b06e213a44ec8f2286e313647ac88031e6509ae1c0826b09d213640558eda84d7))))) (q (q (q (ReplayFast.packedGroup 6 0x8e209bc1cd023e01841c19023000a3eec0c290251c1e3f9414b81370c663dfa09bc1cd023e0e0411c8187078e164c09b8889045214ac14183fe830f0e0c0e6811f030a409409b8fbb070208e403090230922407c0c3802d06aa166c6b885531fca160c1de87411c1d061e1c1901f1f761b8c7bf4185823e0e0c0e68381047201848118615220628ac2cd87ff1efd04de08f81cd00c204dc30a83810472440c515840f0b36061a09bc57b0ada12a408fc1cd00c20e042488619093a128c252858f00b2043c09a840f023e2e44231818505363f6c7d7813705160b64364856720f10a6e2488061039a129424e84a3021e04d40c2811f081e18642c783c3145629fc2cd88f5001a07e41d284410be617dc37c822305360a96152897d12b2169448d42a5854a243c2d08918854b169c2d18956853740b41358fbc85170aac1c08fdb026e3cd44cc87911dba08d60b288fa830b103c1c080331ada29fc80580630469047e24e84a3021e04d420784a5039a01841c08491023e0a3415580331ada29fc11a411f8c32163c030810f08ae293c37c849d094604d420784a5039a0e04248811f11ea28b416985af1456302c2fb900b1f5e088c135411f88ae1274251810f026a129430c81cd00c212440c286d30432047a0c2c6190b1e01840878457149e1be425281cd09220b64240838120160d847ed411f8b1e293c37c86a70da6047c17b86f6823f103c2c78381023e402c81b8fed078628ac2cd8d6d205a3e1c5028fc2823f103c212828b030a0a6408f8360830b0e047ed8fa1006629fa08fc663127a250449d88ef10ee14ec38c81850a2a047c3bb84e1097a0412145c29f04d60b3c49e8937128224ec4778325048614ec38c82bf080e06143f0423580ca3802110c3c307520e8c0068437147907d64b889330c4a26120f0c4a70e3506c6340897c834b003c02c83a880c3291c030417d878e00da030c1a507020184389900480c3184403081a502fa129437c838109221c4c2c7900b03c206c40318edd0cc621dc3bb810702ca1cbc79a41e18c3a0e042cb824120163ebc0ee82ce839b0e0c023406182fa13e40be861121fe01845c884fd0c861b32030d0ff0b2216641c081cd1e6a0184019803103f207d463b877f1db9018687f806100b215da0e6c89f02f901860be8611112a0e040d2817d094a402c308861d0922291c802876908ae018436782d9039a09040f080d71fb619fc14c834b161907861c0900b000a09bc4b4830d06263eba0e6c4570c222d74338406182fa06943b4849d031613f43768bd907fa0e0473e9007081e21542fd85f31ee231cc224820d00c222f20d2c4f902fb020c0bbc3810e2608e20abc317019a2dd41b28b0a827700142c3820d03ba1422097c3ef07d504461eb88f907b1043e30c84e514d501961c09009077a402c1e48447200a133434087f901762374436803f1341018e1c082991fb50186032806100c62482032c8f300ca23b2071c3831d12383c05b8ee881c31ae409a40bb820a08d433040b98b361de2003c617000d02ae230834508c9028686584a5068a118204ac0190549020e041844d1366105404a81c08107011c05584150106119c18a4095814202e40558111082a0f6c1eb8525008e112c04a84190a0a10bc26983dd09ae020c1c28a6702aa055c09d875d040e08241da8c73092201bc4ef80e302ed028605c80ab010610541ed8095083204441eb8525008e112c28284d307ba11344d984d714ce3e947608ddf10f6326c02684670142397a05cc41507b6025420c811107ae1494023844b0a0a26cc22680b903c20f4a05cc04701061824055841507b6025420c811107ae14942258505085e134c1ee89b3070a299c201875d08820ed42fb85f30922088c3b286f913be346c05c806f18e6081c16c80bb1406013473a8e7b0b9e1e5205dced91b62043c75740b99db60de473b40ab810610541ed8095083204441eb8525008e112c282842f089a26cc26b8385003e006c05c806f0a3207040aa80aa812b135c0418047012a007c00d80b9032e02ae6cd86091b3102560888047010610541ed80ab07ae0f041da84910a4a112c28284d307ba11344d9838513be280c07080bb082a0f6c1eb84d714ce1cc404a80e39d9a013473440e1808e10541ed83d701560f041da849109a60444041845521220e0c30480e10e623ffc14d900081c304440238083082a0f6c05583d707820ed4292844b0a0a11344d9838501770cd4254830308820f2c1f684028157011c20a83db09a60f5c29283dd09ae020c1c2844b07060444533856d0a9213d420183b5032e0ef405c80ab08da02ec60a880d0fe61fec3fb827b20a61e9484884550932038430486690b1637fc2e78df881c305f40288a8d1e5102ee05d80250c6e3c3a05dcf11092e3aba05cc021003637343048dce8157425c84a838a814305540e04083834a011c22583830222105453384d707ae0f6c37f886307ba134c3be856d0a6e15341da80e30bf617cc5f7822304aa17f468a89150b76065c05080831dce3b0c77188db0f15020e028808281433cfc78f8dc51e723c4c2e78a228107065c0e680a1140600640418f1302ca26a2050c19704460e0c249849901c20b641038ccf0416150c15780a11e7e3ee47be822b051502860558165014102ae78f8f391e26076c2e786e88143) (ReplayFast.packedGroup 6 0x52c1c1902100c2409c3298f7f0aa2069403b90230db203d409a86ef09860cb448e895b130a169c80f40f587ba0e0c00285870a660fdc744820d0fca09bc01580f4829715440d2816d029630820b6c551093a04d20a5c58d0ecd010646a804112a9047e08f895c824f01a419783d4823b049c83f410d816e2312064c08f0c0901de0e6805c80cb016422d405d80c2124402e806500ee128c252803101920eb406a81c90df217ca064c88100c901de02e849d00ba01dc23c80c9029601dc02e8479075a06c402e807708f20364064c05d00ee11e42ba858d00b2233429480c9075a0e740e040c980ee016402e858d184211e451c407780ca01742518031082228f409a406580ba12741588065030a032402e8077094612740c281350702129480580651cfa0ff476e8061201a04741d6806302da1bec700850d0702352c6a78383016e22c446588c9021a10ac3f5847d226e11c4468416d80ee0e0402e84a52016019473e8edd200e07640028491059e198c7d7887710da1d3c832819b1ee207b40f58e01200a019c62680b711b223742d08048823b017403b84a3093a061409a850d0702129480580651cfa0ff476e8061201a352c6a781d9000a12440e486fb03ea35b47d78e01053e02dc0b688b11196233c25d842b023907d6248806100ee017425184a503921be41d880d50be507261c0900b03b20b3c7d780331ada035403185f7068e07244a3418580ee0e0402e84a52016019473e83fd1dba018480690071a96353c2128e010f8a02dc45888cb021a0f9420788cf023a1bec2a288e3052622d203bc05d090201da09bc0611c32384c36c8e1711ea04dc708407780ba128c24e8077075a0f0c09a818503630e5c0c7c53301a207020c2c07700ba128c24e83c3026a0eb406c858d00b20e74231817f8a5207020bac5970c262dac29885270d7501de02e8065005601da084d02f20521b648154077834a194c72683a9074a07e42c68c211ada10dc3a4406580ba1294032807681e30eb42fb407780ba0e04700810901e1019602e806500ee03c624e84a309020d7c12b813480ef008c0788381200a017480581d9092201dc01981f91f5e1ac4112900880ef0e0476e805d2016019424e813918ee3cd40b280771f5e0a7c15588fa80ef23fc00484911ada018c20288fb020e1ccc3b988e521a601da032c05d01e2128c24e8061070212441d6810920160f44031857500ca120c06880230ed2214c0e041098762128c24e8027078604d418f8108826f1a044c2410988f22802078c38100ba128c0788edd2016076424881371f5e0a7c58f87af0eee0414083810902ca03440118f3507da115c3ad413786be1a8208fc04111c503c61e3818e80bb0e0c1c0823900ba0f1c2c9902100c2409c44080f1094e063c07187c503f600ac519902312ca14ac36c86ef11c103c61c18381047201741e388811dd2164c81081d90b0e124481280f10bfa182c3ba811f147635b40068fbb074e160c14f8b1f07ba1db43d787a70eee212c08385e702ca082c03d8f40823f0e0411c805d078e164c40340f1870208e402e83c709720b4c0fd8a2c80bb0e0411c805d091a03c408f83b101aa01741c0823907860eb426083bd00c204dc4b78134826f0e0411c8597070640842b48a01026e01d4439413787063a247078381047207640028f7f03f2066c3ce874b00921074071405d87060e0411c80f1204a407c8108061204e408c47a86d90d022614377852d0de214c41b6836b00b9047e1c180f1204a407c1c0823920420184813811f204623d436c8681130a1bbc29686f10ca60dac09b411f870207ec11c40f1870603c480f83810472076470781fb070208e42cb8383094e01841de83c306ee078406c80f98c1e14c432586510cfe09bc2d688490f4a1f9c31c8f7e81e30e0c25084a72042018481390230db21b7c07c80f100660ecc01881fd1dd20db4129825f0de224bc470809112d503c603084a709421b7c07c8381047229fc0788067156607da078c383070208e453f81e109421b7c8108061204e408c36c80f112fa261429886f112c20c742ef892681e30e0c1c0823914fe078403084a709421b7c07c9021204e408c36c901f1ac6357c34380f102ea0eb42bf850d02fe14c43788873023d05fe1c08383130225d44b589350bfe0a3c49584710bbe44dc4b187eb06ea14ec4bc417587060e0411c8a7f2042018481390230db2407c1db8355026e26042d0895a826f1bc408fc36d03fd03c61c181e12042018481386d904de188c078811f0b422604296896c823f256c296895281e3078425383810472044c2bf80f10a6a25d207cc3832042409c81186d9070208e41b1836b058a0b4416586f1128623a449a898501f2188c483897502fe00c453f857e80c3047c0e68137030a0e0411c803314fe0184033c1e91a2a09842ae40618702073408f82390056061409b803302ba29fc1c1901f20420184811896f0afe06c414583ad0ece06941d286c700ce130c47a89290f31019e1c182a500ce4094340898503ea17740ba89268517269c09b41b1823e0e0c0e68185203e0184811828b00aa409447a81b085170e040e6811f047204dc0198a7f12de15fc4b6818500c20e0c81183ad0ece069436389810c3e18944be863f1261061e1c08239004e038a0c2c13700660e040e6811f103e)) (q (ReplayFast.packedGroup 6 0x177c48e8909039e0c741d185970de100f61c08383007a407a021c03700ce010c1e180790b1a01641ce839908c2118c25181350a521a6a01fc03f0bed01e6240803701b1010e01b806700860e8c1d3800d14fe22cc1dc405d80ba2fac0fc4043806e019c02180350446163402c8079001a0e9404c840f0bed026623c88b3124a1cf413f83b480f3165c02c858d006e019c021804107720b7c0308077094623d42ae82a51f7a40b40848a7f0bea0a7c46681351872149c4a1406788ea0f140d283a3074a00343d9404380d2049c197841301c100d601a82230082088c102820904ba2954306856d087617ec1da88eb067a018438840358446010401b8383039a407c0218ee9006a00cc3ba8e0f1f76078c102820904ba2954306856d087608a466c81f90132244a01fc41f087100d653f83830446010c80f8a551296019c1308263006a3dfc2d984d5007d010e0188423147a2ac40f44041806e0e041c18593078e0e8c1d38229001a009c51d8a3112e601dc22c855d04d210ec459803d0706383c7bf8fbb0846076c01fc0e3117100de01b803f00820f1c85c8593083e1d9a01bc037039a0e0c80f803f013a0fdc04f804300f207e4063c59b050501e60208079007d010e01b81cd070600fc1fb804100863eec03ccbeb141a107c0ad4043839a0e0c01b803f1c1e01d448c83f7019201040e18ee9000a13540658043018e3dfc08c890914ee01e4111808d0bee082447b841f027a056c08f411989aa00dc0e68383007e408401381c3041617744bf891d043205dc10840c78b36180a04fc09d019213540f4409d839a0e0c01b8e0f203e070c06380e3008602741308ac6808707341c18037008600fa04ec1c3018e010401b81cd01c6234c01f814b072623442568397072a0ef446c83831d12383c80f8ee91ac6357c1ee8381001200140ec804908661d343a782490eae434c423806d0b5a146c18381ad141a1014099809d013e235429f83310232137441288230fde206c344846e835b076401b81cd07060ef470781c301c60014024874f0f5e00241ee8e890866082c3418fba8297070c0638037039a038c46c8383203e010401f8beb1192052c2d288b903f20b4c2cd802d0ca607f41538259037503260208047886e157a020c1cd070600dc01f81c300ee01041fa84410886116480f8e0f01c6010e03a88b8806f00fc01b8043087e0f1c02381ac8087010c01f81c3039a032403b84a500820fd4220844308b207d47778e8f11ea07b20fac59708fe08820f6d02b1c2a02dc0a54043806e00fc02181ad0191010e03b8042835b034c0e4843f07260f1438a845e8087187401f81cd00c212940208043087e110422c88f5054a042209bc0d30392117c23084f10b1a088409a8a2114d1010e30e803f039a12940208575087e110422186ef12b611644708043026d010601f8047078e0102064c03f017700ac240839a806f00fc0648037087e0f1c02340378386073401f80c918ee1294251807700c201042ba84410a0e116401b88f50dde0a947758f43021202ea064c1cd007e032407a848101a214942a581ac81930ed401f90b9087e0e4c06881cd0392117c11d8290807f0e040e68fdb019210dc01f81c31dba0e0c80183f90a4a14ac0e481ed08ba00440698faf0c2e3cd40eb818f852a063a0f6c381039a00fc1c1900306a607220c7c2ab04690326064803f039a0e041c19003077600440e483f8819300fc2af409193fe1d94496403f812210dc01f4091839a0e041c1900307fa0d7c1fc403f839a0ff402983810706400c252900b00ee12440e18edd084a10fc22084431ada3ebc14f80910682063c064824f007e240404c8604807f023404789931226253c01f84bb057a0f9a064c8cf119222e445a886f102a0dca048c29f1276231404880c883c314ac34841c38846070c01881cd070208e451d83b7087e011c1dd41c38386215a0e4c5250a56117a0e1c1c3006228ec51e80468387073401885d707f9010e021891c8133026404888b48363110c39f40ad8dd6153c056418f92ce241404788d8815b02b482d418584961bd418c886481eb120407a417988fe184c22e416d801202dc0f181c28297236446485a111b904ee0068a30823f0ee4008814102f103e602c858e81eb034422f40bb82ca241a023c04107260e5c26083ad008e128c0c78134808f01041c9839509820ef403b80610706011c25381e1025e14c4707901f204e408403a891d01f21b64811407583ca078c7bf85851f75011e02083ad06ce0f6c0238041075a018402fc76d00e9011e02083ad09820fdc09a85531ae1010603b8383008e12fc1cf83a10a5620ec02080f507e222cc6b681e1203e3eec812829f00be0a945ce893f12721694486405f89aa2b1a020c0470a5612fc09a8553073e0e8441d856107ba01dc0308491116635b422c81e10fd217f44a6867f00be0e0c2c3902720423eec7079025053e02ec3308041023e21c435585e281eb011c295839f074220ec2b083db07fd011e52581cd008e069432983dd1ada03d459c876d0276118c2c683b7001a160a09dc383000a3dfc810901f1f763a2409d820d0bfa29dc11185f681eb011c6b681cd034a194c03083830922009c1fb83a903c216342cb80f508c63dfc80f8fbb204a408c2d986b081eb1524280849d1251011e1c1804703f6) (q (ReplayFast.packedGroup 6 0x3d04022802f1e6a3c8401d8f431b8e01e47a3807f0b363cbc047898f1e91023e3a0808d877a02ea03fc0451e863d040178f351e4200ec78a807f1e5d01e62b881790646040442783ba807712947a484911e8600ec031c4a5094612742cb847f02ea088409a402f80c600bc5568a5080c701147a08f2100c63d0c79783511e8e0a546e3801b077e29b40a689fc80cb01dc5ab40639e423d042528f49092201147a1802f044a00ee7a386b103c6371a017cf2f1e2a01147a18f4119d601e4019802f17d60ef41a88f470076018c7a4403b800a09e401082990d0229144e484730f9a1f4c3e588350656046c13d882f0b52197c24a849b071a2b2421686a906121472017cf431e2a01e403280331e8a004c6e38f151e860794011802f1c8600ec75340799e4201e403fc351140a3d1a03ccf21004212940a982ee809312941a840459e5e011478a80491e42019e019894880933d040228f150b2a012430c8f4b00ce01de2e78f4480cf00142854049808a20a478a40459e8201240228f3500b70f1c4514045894a3d2414c802100b63c8401980450b1e184c7a3827914361cda022c4a51e92016c79080330b3e2aa413c80451b8d016e033858f0c26016c7a340678b3e2aa402dc2790346371a024cf411b8e012413c805b1e9201847908063955a00f2030c01912a1016e0248dc704f2068c7908019053220744e940499e820d447a34045800a006c24880d10532279c82587cd0fa61f2c83a8013221e09ec8328f150046041450887d91c86011402d838c807b185c0504037892204a201ac707058213240204009886e10f2002c381006e073400284d71f5d001603c8381006e07347ed862f00ce0e0401b81cd006a3dc40048faf006600f40028fdb009201dc252855d181608cc14682a913a60dac61582c920120184213848301ad01260338381006e073401a8f7100123ebc01e800501560d4430b90092016018c4e940358702073401b80091f5e00cc03380a50702073401b80091f5e00cc01a80771a1900d61c081cd006e380473e80091f5e0ca4019803516f203341098edd016e08dc45f4009870200dc0e680491ee200d403c8009125a247c128821b1cfa019c700907500623b74062810c80cf034401e4049806a0e040e6803700f2413c3d390650091002601a8381039a00dc03c904f0f5a1f443d390650f5e1d640de803d1fb60aac136885105b2019c79a80d305ce432c76e84f10122380409f89e902923dc400488bb1cf900260048005016e01aa033c381039a00dc03c8035209e1eb43e88fdb04da0b640de82ab00ce0b94336900c80cf06f401e84a505560e040e6803700f201848068491006a00f4252900b00ca18140b1826b0df224b448f823d04023b740b28fdb1e6a019c108813e80f30e040e68037052a3f6a024c9e91c01010633a8b310cf900de01e803700b900f602484050706073403c8ee9070208e401a80371c1e010403b8075007a135c7dd81f902da166c1418e8880eb04ec1514041839a0e0c7078049070208e403f8075007a01042f7845880ff07341c1804900f20e0411c8035121617bc053823708b222e47dd803d030e01fc0714049839a0e0c03c8381047200d401b80051c1e0234006803305463eec01e81e3009215d41e18229074e0ed47bf81f92042165c0308a7712221bbc2f0891c8093073401b8381047201e4046800d054601241028a550bed012601a81cd070600dc1c082391c1e01e4046800d054600f40198fbb06f61ebc3a781e3000a08bc065807f01c6012445c83bd00ee0ed203fc1cd006a00dc1c1800500fe082c10d8a771efd02360e68383070208e47078ee9006a0edc1dd8a7f147601dc01e8d7100ea242c48982551172023c13b88f680f30e040e68239006205ec211823d14fe41fc19980ae80cf00d483c89470d5a250a02ec05d0056019c24080d109460e941d583c3075a1634466817f02690176015848101a20eac2c68460807f016404b4035870200d40e683832006088c01f8edd0062108c42d855b016617ec0308292807f0e0401a81cd0706400c11180851fb6082416c803f092201dc25184a50aba402c1558cd91f5e0a5c47d8361011a1be446287750be900fe1c08fdb04120b641c190030b0e135c1028faf041600fc0698b17201a01742c7846509a60a54700826d0f9a1f2c3e7905320ca223c53689e90d7e2bcc36c879e80bb0e041c19003007e2c5c8068fdb0412081410584d71f5e0b642c386170c26402c804906b0f961f3c425888f200e1b6435e88410bc900fe1c08fdb09ae3ebc042838320063cd401f801100b2163c0eb8617031d00fe1c08f351fb6082426b8faf061e0b641c1900300ba00fc52b405d87023cd41c1900305ea0cec19e805d0bf6402c30b827e80bb0e0419b8e671f5e0a7c11a40438ada0dc201fc4d300122b3a01ac223006e0e0c0208035008600f401f83c5045201e40e68beb1efe01742d988810bea0a9448b834d04ee239c07d88f6807f010c01a82230082026404e803f00b20e7411191290bed00fe1118035006e00fa04ec037007a08a45f581f9054a02741d3800d0771027601b8beb0452165c1dc83b50d3e00341d2809d081602c41ec409d87063dfc3ff90228133088c021803501e201e603b855d00c2010401e81cd006e0e0c8108fbb1c1e078c48c89110bb6) (ReplayFast.packedGroup 6 0x640fbc0831b69045604880190106045470741f5803200746d18a051b4d03ae2a18a7b01d5067640b87d5101e414c594819d15bd070e38386150b96211436741158122006401080150106380408a87131be638440cdca051c290456515861512ca045470b4127837e07fa048c08301222a640cd8083024d066e54c8fe5148e06fc81141278386407a048c083024e02447768eeb03ba36d476a82ad035209ec04f884903363b743898a051ddd066e1df868f1b0902460938083148e3b5477780911b69049e093808300a2066c0e38fe7037e40ac38980252009066e02887710fa6020c0cd8593220643fc15681fc8337014407a90910106291c0cd81bf004a40220cdcfdb03363fac6f9889b000a12441058c2506fd066e7ed8feb067e3fb2093c19b03ea020c0f681f704023a24093901e84033fcc81e81dd02ea09e4389904083ef164c0fb82011ce636840508279148e3a62100c20d000a383a0fbcff31c3a076c06c87af22062ca4821419b83ea020c0f687710f5e07dc0cd8e8b110e39c20cdc7710f5e1e8c3898201041a066c08c81dd205609e47f342019fd2221c81441f78ee21f4c3d787a30b2608047388d9f03b6440c0fb42018b2643fc88181fd03b6262c7f48b29206507fe815903703ba2ca20fecdf31c2a1b4470b41f5810607d40f68e7d1dba053c3d19007041a066c08c81dd200a291c80482791fb507d604181f51d12020c0128e7083ef2ca474841f5810607d47749021029e1e8c4c58e0e83eb020c0f680d90f4607d406c87a3045a262c42c819b08da077470a8a471c2107d6776898b1b6907b60288b6483d33a2c5238e8e83af0a5409d41d591be04120a2c01f0299045e14b814481370b6410482070446082c04d811700d504460eb8110825f078c0ea4111825e04420f3c29702d504562338114837f03643e98279037e225a0efc2950289049e106812683af104c4af41cf81b2048a0e6c1dd0219072e14f813a838f01440e1c0d9114d06fe4098118835b083438f418981b21f4a06ac033031234341fd823717d6035418885f4834b1f0414e41a3853205aa0bcc1e302f106564ce87a501e1064e03184a50c2e432c230847517321534020418f81b227ba0c3c031079905fe82c80e28087129430b90cb04fe11840218b9882fb002c3fd4179852a01fa04ac13f10260016002809482ef00141154175800a271a0afc00502bd05b600284b482d700144f3415b800a0fa2044c0050111054e002870880070014001414f800a22120a6c0050329052e00281c6828b00142aa413f800a0d3a09ec00516b104ee0028860826700140c94127800a20f208fc0051071046600287f0817f001405f410d800a2e82085c005069104260028728820b001439240fb800a1cb207ac00505f503c6002878c81c700140df40e1800a162a06cc0050ec1002e002800a819b001441040cb800a1ed2064c0050f51031631e82c0817b001415040bb89a603d2043c08712c902ce1e385930ae211fc0be8a3b0e020e8a058c4590972053c53040a788fe1b5c3618175039502960158964814300144e5409f800a18c203cc2790345018e0318078813b164c854409780420efc3f381e504de022a049c005079d023e0ee807e80ef076c03f40658b36440a02bc08f10c9001e26b809300ee019402b859b2206001a049c0051e42019402b84b51e5d01be2cd860f05121234349864e80af3c547908dc70032015c7a181e71e5d015e7908f151b8e001c7978731012d001e7a4805700de3d1c6e38f21000e024c7a1809983c61e6a049c065005a166c790800711120f3423380310c8e13bc75384990126209c14180171c8501be032802d0b363c846e38f2f052e08c40378f430f7e1eb43e88adf04de1c8c12c81fd05a2023e016848d134a21ca037c0651e42001c03781d916521ebc8498889010f119c5b6406f80ca1c8c1e388890c821fa202bc0051b8e3c5400c8f2103b6001c7a480651e5e0a5c59487af0f4e1eb43bb90930ec220b43e88adf20d609e47a381fb077a1a2c1e38f430c5616ac24c831b048e015c21a84550a7e021c05e40659e6a3c840038dc71e5e023c0328f4708da01bc7a18295025501be2ca800708da0a0c721806f00623a9c43a8f4480df19ac0034065811e01bc032408f9e5e371c7908f15011e025e7a3809184f20182047cf351e2a3c846e381db1e5e019432a801b0e623d0c1df82950e6e04ac536862b00fe2f3434582750f5e0aec13d887d071a1ef42ec816a80ff00142b740659e6a371c00d8f21000e3d240328f151e5e01fc7a3814508da3d0c2ca82831c863d141f1887513be266c753407f9e420a5c6e380651e2a166403f91051e8604ac233864e80ff18746758cef0c223d2c7a285cf000a0a5c23987b50f620be4170905303be2ca2032c01b03b6019414b862f0d6d019600281db000e006c24c829f163e0b3c2b186b70f5e414c180877721261ec451f810516da226c22a8547021611ac13e86b30fad01168388a6c80770014239402f8b222062003c0051e8201147a1802f1e6a00ec019807f17d601e401f83bd1e5e3d1c0478f150b0a07640328805000d01de03b8f4a811f371c4ce81e50f3a20d457a8007800e3d2203fc03b006600bc79a80451e863d0424884a500c63d247a38f2f05321fe41958aad0f9a291483a8f148077)))) (q (q (ReplayFast.packedGroup 6 0x1e43538173006606ec10681c91f8501e6068807882e7067c1728051042203641098bc480f30144041821102e600cc7e281f700f23f0c24881e882e708440cf821300a203643e980830276289c248803f02e642a430990388427020c146829907f63f0a108c083040d039e58b84fd1722128c0734141809a008c74940e781ce0502106c05105ca062209fc05105ca04fa0e0c1c100f9082613c83511f81081e01080191c0106260c48b0c80f303643e980791f863e841a88a451f81080676280051d6507f676e80b51dd9056676e80211d6503be0ac80ee83ef00f40c1803483cf00cc0c641a198ee1df452b40f98c2e189c0d080f900850686252861701a6432c23084e709e211d409a83c3034107260c1804283831294068804680fb05540f7830b00fa23ac10b88c282b3006c00f8d9a81df37c400b8e6e81cb08c40688481162605641ac905f01ca03ba09bc0d114a10176240805d17fa070c4198136837700cc514415b8c3220a401a40bd821a056c05e418b83721ff40dd410f8052043c3d78b1f03b2219c1118877053e42a402c861910aa04fc05e82d904de06cc4f186d30d9e1be4331849108c211dc32e818b0bee11141da416382fe0e3a0adc26f0d39052e1938c228167184c059806282870a0428f40e98296079c086813f04860c9417c82b701d100d685480590c32129401a4139800a025c00381390922075c0e58f6e8273047c3fd90a900b2186452b846109a6119c0ad8143071d0406251802302721d6c0aa83b306060702059c0b30ae204040b141a78dca03820d2c0d10349060e30b858f018b129430b8059007e432c2308523018a0ebc32e8699030619d41a185eb0565031602c90cb0c2e12942308523018901d6058896500ea182c0d340478392011a03ac0b10c1601d2023c04707f1064e259811682c729fc0b140438326010a0acc48100ba056453482210c9a04da0aec03302ba0fec5038d0c831b42a453f8059007e069c0c641e9853204ea0f0c2d904de16541be851f03e61bf20acc57302b102a606780a8825f007c097413789f604da0e6c2d10b69071e00f86668387033c1f641a788ea22ca0c2c5310309069630b8644833f185c3cb419d80363612002c199000906467f5860f1fd9022e00d808a81131634044417b8b32193a07bc59301ed058e069816282eb0f1c2c9885f054501d651890b900ea003420f81e112c9058e39e84e711990566069815917ed04d609a80d309ce117c2978140815f15b43e440718af2108c440823d006217dc0578205088a01c412d4113850a044a04bc0cf012d03a64468226800b03a40bd8004825b440c7f140e9800a00c40098031047a108c07441278c42082c4e986b703b63852074c205061e1eec057400f801622b2002c083000a001c067800e803b013473e400f801e03a400e80790106001400380a90e2607d2043c49106fd007604380e900f2006400e8083000a001c04e80a91b41021e074859300f2006400e8083000a001c04380a9220636a2043c00f00f200540ce808681d301e40418005000e0084054812c80f301e40418005000e05d41328083000a001c39082f301d2049c0b18f0282eb003c03c80e9024e020c0028007052e200439082230416274c0ba87131e0105d60ee8a1d15dd01e6041800f024e03a42c98a47220636d477780791de1058e38980a0824f03a40418005000e3b741328eeb012e3ba4390820b198a33043538a471b6a3bbc4f4846d024e1e8a074c083000a001c05480e8824f09ec8498bd11322114409390968263058c17441278a721444257842b09c103a60078083000a001c074826503d209e40308d9e81d3003c0418005000e01344008223029502a61798801109a230427b87648143185438383e10385025e0548b16801f020c002800710021c84111820b14ba37ca002c00501a2003a048c0592205003e0418005001e024400c8df31b6a0064707805902ca440c87f8e11110e28143d78131206d025644e8b1e8123016404880951dd607748818ef121fe16dc777409580b2014406c87af220643fc09340919daa071c7f3400f800a034400280830022003c0488095079a3b7204ac0910022003c028809503b6042c3d783cd00b23f6c8818b2920150256008800f079a3804048c7e3016a4082002c0050122020c0ba809500323bac0508ed503da281444380231dde1ebc3d3857720ca15c404b8edc812b020c048800502ea027476a8edd012a07b4854802f01d1025600c809482eb00140fb40a19dd6073476a4005800a02440418021003a006405040c5870e23aa050ce011b3e12040c883f50319001606280910c3200142c7819f03fa1182024d02d009240aa002c0c5012201440849053010605d40ed8b2901ea1f4430c81bd220a0284002836904de082c0d2903682eb014407a87d102e9068632e88ea82eb075c1b4849106a23852062c0510212414c0488083037a03140ba81db01420014137820b034a071c58f8ffc82eb020c04880c500a203643d1810920a606f46fb81dd02ea06840e2826f04160a7c0d28dfc818b186446b80c4834b129442882c105fa0b240d381a5040d031602880d90f4604248298df303b63f6c5d48fe90416262c58f8e711fda3094252837e806b1184062803483ff1cec3ea85cc83fb12440eb41158dc63faa048c1150122) (ReplayFast.packedGroup 6 0xbc76281ab1c6207b400f80e8805f025c0038619002a3b5414c80130066019c092858f10aa3bac6da803f1dde0efc248811b047e1f3408481211619005600980150b3600bc07c80431fda385c14184d71d223f0c023c04d002e02f2021c015005e03e4009802d016601d426b80431fde3f9c6f98fa11fd2078c14f85cf00fd010e00a802f002600b426b859b05060a640728e631f8a378c7df804d002e012201ec137002500be00a801d8172004a00ac03d005e004c00a80670b2a007402182ab0b1e0a0c30983fd008e40ec7f68e91206e40cc14a86d907c6052a023c013002a00742ca8283008e016c3818fe90b9e004c2ca8283060a032202dc03d005e01dc00e4047805e00f400e80771fdd010e00980670305007601e8013002a16547008fdb0506007473e8017029900f6009801500ce3ebc6f1801b0b2a3e842c782830c2e398c7e1804d031207840d1402f802600542ca90a8802b004c1128043002a00bc03084a50c2e163c02c90cb08c2134c233803d1fde3fac0448fe8807b004c0cc802f008600540308617094a163c02c90cb09a61184233805b037a00f402382950c2e12942c7805908c2119c86584f109ce214423b807d0cba04d418288eb077a11141c785f704ce1fca030d00b1fda0a540d580611d21016e806900701120902021c097000e005401781bd002605940ad90a90556402c34a90331fda0a540d58e9107fa0f8c5a14015802a00bc009829f044a016c0218077853e004c0d5811700ba007c031c14f02450186026814480bb3a4c2e78e8c80b73f6c80681ff01e200d62e79006802b00bc0de86550556004c42a90a900b218640cc829f012e001c0d0805102ca005414f801310aa00d4021cfeb1be61e1c7f34035853e004c0d5830501b2043a00ac0590caa401412080150d0212445a786dd08c100be017803509ae3ebc7e18fbf016a010c7d780b50c2e1294230846710a221d40e08e62806b00bc009815b02ba3f0a017c013005e00d47de805b1f8a19547d08299055600847e08fc502be032c35682d911761c341fe814a80b7089400940358caa0352017c01310aa00d47d7802f1f4100d6009865502b900be14c80971f7a3f04003805102ca08fc2488de306b6119c53940159fb640148048299047d004e041801300b6005475980131dd6135c1008ec501f207740308ef0802b020c00a8013005e06947c3402f8026016c00a8f81006a004c7b48297005e3e240318f850d0207fc43c80f10cbe1ad483580451ba500be01a80151ed20a5c7c08655037a004c15580631f0a1a048548dd303f2078c5de809705aa23d434a80fc802b020c01a8005002603e400a8fed00b6001407c902d0166281481b40158026016c01a8005002603e400280b3053e01e400a8fe71fd637cc04688aa802b00bc003800501660a7c03b8127002a01740fa4079800a02cc2488079022a3f9a03cc005016600bc003829f00ee049c069810103e900be00280b300ee0a7c03c8491012600bc00c8df28127059402882e5017610a203cc165053e072c083801920e61eb441b8e1080ef001401bd02f1fde281481c403581061a5c0418037002600d407c84d71f8500d6009809d03ce00d47e140378106004c02d8037012e004c26b8fa11f8a3ef40598fc1053209e43408a4500761f343e5832b105e197c3548ac8806f004c02d80d1000e014432a8013006e029c26b8fa11f8a3ef47e082e502ca0a64340809308521abc314403780a2004c0c6800d00663e846f18019006d018614f84b300fd012606c81528043173c7df40138106004c26b8fa11ed23f6c010804901a601847f684a50c2e11840c184671be61d1c7f340618026020c26b8fa1053e3da40028fef1be601dc2e78fe88093020c7b48fa1000a3b54003802f1fda185c2c7803d810601640628042805f014406c87af163e076c6f940138106004c0ac8eb309ae020c7628083052a0bbc3108eeb041600bc4e98eee8027020c03c801310a2012404b8f871f12135c01e8f5e8093012426b88510106018409c8fc280c3020c00a8299024e3ebc00a80231cc6378c0268109037e1d2c7e081c7005e3ef2024c0150106135c024800502820532024c0d301ce3f12009c07901a6020c0098f71012e3e2426b8f5f052a374c01e8f87094a185c0c184611f02119c095403d83fe3e0c2e780f0802701e40418013037a0a5401e8207024e04e40c182ef1c22018413c80488273020c8058e1700c209bc13c9037090600bc5fe9033205a1cd47484127810618840ff8127041603c4017862b0097173c814403d84220a5400280830c42082c35b81db1c31004e03c80d3010604e41088013094a185c01e84611f5e060c2338de31f7a0824418401381a6020c26b8faf1f860a640098037009a398c26a804b1f82274c10582708097020c6f1802f1f7e3ef42e781e5077e012c0714037853203d40df8fc1090600dc1a841398106025c46340798106001c03c8f7102a23d7c09c8f8916c204fa09cc08300f2001c0a88f5f1ee242a402c81f716c204e20a8c0831ee201440b98f8905ca067c06c820d0fa63e1c13684a50c2e0a340a8419f810604947b841738066020c854803f05be12447c38299024a04ea03cc083000e01e40b98207027d05ce00280510106084406c81d70fa612441b48351207101e60688083000e)) (q (ReplayFast.packedGroup 6 0x3a24026814c80cb20ac03180290122416c023808300ca40847748e8915aa0582031c003008e018a032c1b5203d018e0419002803f007c00d8da0808f020c02380290006018c3c7905b00ca02a4012800680cb00a4001804700c61e3c82d8305052a01940f689b7000e02744008223209e1eb43e8904b04de019c745814f1dd5019e0f183bf01150196182814c80c74014700829514da06ac3d78e7d002e053c0388edc809740a48158e8b01be3baa00ac37d00c60052023c0630b2a0df400ac04b01d5000e0098015000a000c013c071004d000e00180150b360044088400380ca00542cd8003037a011c7f2910300b5019600a81bd008e06d4034405b9fda3fac7f380991be5000e00a859b0022044400140118056121c534400380e2019c14b8015037a011c03280690b3600ac00180cf05e62004111904f0f5a1f44825826f0e46062c55982d101e612c42c784870cba1b842f987650d8a051a001c015037a011c032806900ce0a5c2cd82830056001c0f680030022383c6da80db1c29004614b8015037a011c3df81e30f5e1e9c3d680d9105a1f443ed801720963a3c137805b0022265a033c0650b360a0c2cd802b1de23a4470b804d00cd01a62cd8283010601d2001ceeb1c22000c745406580ca0052023c611008e12340bd40478b3612340fd82b505122d9a017c1d90125005600981bd005e01a40388083005e06640238eed005e01dc2cd8283010606640238fe91d1a384c814804d002e0052025c21503e22e3a022c089017100be041802e807301cc102403782ee0ab2017c045010a00dc2cb87270072407c8138fe5204a0a5c017808e807300ac0228037091a165c3938085009602540de82ab03ba18740fc858f014200e40c0800709b62eea050c295053e064201cc02b007102560ee8fef20760a544438499012a1eb403881291de60594532404b8b2e1c9c246802b205e3f9c81682970932159400380cf02521eb419081c4806f011401b80a10095027604e8db4814302b400c80a0815b066c6f940a1835203c42e78fe9140a40c2025c037008a02148158fe704f20a54025803a806f011401b8085805601dc246896480ef28ac30d802b12ca121c245865d2172129c3328175097101d6015807680df0f7406e4067852a000e00b800280b7166c015805a808b009c53380670056009c0238187006219640038f911eda375c1728295008a09b2033c0471f31017e0188170808f011c02f808300cd016e02d872280d301d402b406780e212cc0b68ed480bf009c1c4805f00923e046e981791ed1017e018802b20b60474033805900bd019e015803102e201a2023c0470142021401381bd0b36015c30d858e80b707340c54057841e0ad402b82590f25011e0428027008e173c0de80c700de016c0418e1500ce3a3a02dc05b018e173c2cd802b027a37cc7388703007d011e05680c70b36195404180cb008e3862056c0831fdd028604280a1004d016e0db805b05b502862cd802b12ca121c245806306fa150c32e824d0ed617ea03ac48d03f60ad406e82890b82061406b406980d201d2049c0170125015e1448056810f004c337406383e6050a02fc41b0159009e01380831d65009e009802700bd01862b480ae80bf020c7bf402789ae009c0418f5e804f009c009808300be291c3898f811ee2374c0f183bf0036024c72980a90671017e01380830c3a3da46e980d31f0e1c9c0248179155d00e60fd83c701ba10fc01c8083019e02cc894805e804f018401380831ee2004c6e9801b1ed20ce404182f30e4202a40508e5300c63e1a030c0270106021c729804d1ed2374c03080d50f5e039c0e78f8681cf020c30a8a2b12f63e02043c027043a1354075836301063da40548295000e26dc0b287770636041c0438f8680ef0a8c4b280b10eda11042bf4027804e020c7b4404384f6424c1c8838f08a20f741de849103de0ed2013c02701063e147b8846d1f12374c00d8077000e012438b888301c2058c269849101aa0ef41da841f0eb5009e04180271f02012407340279f123e1414a8103136e082c06a80270546010c7c140e782f2374a072c2eb199d037e236887481ab394c030814e81a7012408b40d18b9e384a065ce9122063a4a062c04d037d02fe7f781531fd102f60be8c0e8177082c16c894481733aa40278e32816b008c0e1835d17f902ce011848d03f62ff408981c2815714042ba8525183d00f6028803c814f17b444b403d81b200f204ec14f1b3d007616c801c81270134049409783ca0efc07080f101c609ec3d2882d02dd024e05b81d4811b14ac247406180c2374a044c04d154501fe0038051037d01f61f1813280f305fc0ce401d8932007409880de80ef047c28940758062105c08e815680cf013401f4061802e394a02dc20b008501267c485cf1f05010e1ee80be807f005c064403d8fa629c408c40358532126407a8167104d000e0018abf02d500ce01a900c801f11b4007402f8b9e408200ecb7b01e9004e0388012802b078c086401381fe0054009801d1de200bc2cd90a901f100be00a801d1de2185c42884a51daa004c76e81fd015611847628467052a36d40958eeb0b2a06d4019401d802a3b54009802f005a166c00e803d1d8a00ce259813c805f005476e8ed5005e135c0c98ec4805f005476a8299198233140098097000e) (q (ReplayFast.packedGroup 6 0x1a000c0031f7a3e8400080079ebe06546f1400180063ef430e8fa101c620b40028faf000e119c4398653087e002401d828d048a00047e182730cf2378c27f8e63009200fa004c4670ca60ef4137862300c1001e7de8fa1000e1f7c7e140078006102424884df09a6187422591030e1600147d780111bc600147d7802d00be033c7de80091f7e010413b8bf9009d00167d0800500323d7c1c2800f00ce001c0388fbf00960164011400f9f42001400c800e800b006c23680051f81006e0018fbd034e378a002c0031f7a378c0d3801b1ebe16643f1846700520a2407980050315006e6f180031f7a025c7df401980aa3ebc00c80311f8100660238fbf000611b401480671bc6001c00d805f007a21d4731804301c1005e0098fbd0092000c6f18013007e398a009c0131f76165c7d08283001f01147af400b80023f02004c0131f763e8400f800f00023f047df8009009e3ef2000c01d001e378c2c680010056004432c80cf00be00f400b800b01f606fc01a886b0eae3d7c7e1858905fe185405b8fbf04163f1403586d9005e05241378b1917e9005e2c68019002e16247af401d804a00747e04025800e112c308860f1f8a1c2c0b48fc2803b001c0078de3003a0b947e2861500a23f0c7de849905320e2401e813b00aa00647af401d804a00747df4025801e18540288fc31f7a00dc55a401d8006001c6f1844b1f8a1c2c36c86a500721b9c7af801f1cc5003e7d780571f5e0094003801d1f8211b46f1801b0016003c05e83df102e0ef41ee889b09220ed4051870c803b00940038de300361f8c30780531f86013400e40518006184430a8fc1048a3f0a000cfa1009a00040098fbb003e3d7c26a8071007a01140288fbf1f82001c13c80a901ca02d41388fc508ce082c2874057809a004c7dd83850fc62a2c01e805100b50136731804d00ad015600180131f7622241e382290a560f742338595002212347df865d1f8242e42488451102220fc02e820b0bce17a42fe86d9016201547e2405d805a165443282870499015e038803c80a7014c022c071007a378c00c8fbf008a398c02b8faf004a016e00380a90045015e38980b31f8a0ae4003404580fa04cc0378fae8063378c0148a870512083c731820b005e00f402280311f5e207c02b402f805e0332029ca871ebd013e0018e63002e1bcc0649065009202047af40499bc6398c0278007009a00f40248faf005a017a024c003070a1c3403c403d81063b1201bc46701490086001809e801b000c0ef4005859a0b440dc40038106000c01b800d000a00f4001803700423efc7d080491cc6086c14188bb150e065c390859b05b23f047de80071f5e0efc028801b06b620340c780d90c46174c57340498042000c01b8fbf000a00f40298017009a0124003872104160364066886907ba1c342ea802f10e61c4c13784670c5a3f02024c005007a005c02680211f4204243af81050ea602dc024826f0136063a024c005007a005c0268021006e04243af81050ea602dc01780cd00da05941ab402f80a60f7438682290e460ef4017403d8042135c0388ec4806f135c0108fbf1ebe000c7d08037000e200411e8ec50152001400c8e6300b601f47e087131f5d00de26b801300423eec7d08003006e3f0438980251f5d00de00284d700423d7c00c806304f200f4762402180ca000e00184d70041000e03884b3000a00540018049006e001c01182ad0066017201bc005002a0124038803709650016002808301a1001600280831c3100860108fc4801b00341948068800b020c0398005002a378a039c005065201cc034c06906dd01ce002800d86d607ac0e983531a4e08dc684800d03a2086c16182c70edd01a617682f0800b0014034406384f2018a034c4d71bc5019e0128fa080cb0054002c005004d018e4cc80bb07e5018638e872280b73b140628e6280b3011c5148ec51f82012c054807e80973f04731870d04f211b40d640238026008c0aa806101561d6a023c0131f7500e617284db014d00ce026810a803b0a6400e8188801316641418013005a22241e382a3090a1db407b84a9001242e200fc58d050500560098003003e018c001801f002a020c01981de803f007c10d8039002a06f40238283003f00a400f8045810e416a00fc0390096011400f8015001603c40a68ff90b9e3fca01cc0cf0052000c032821b150e016c0aa830b00b200e483b80ed09960232032c04b0052033c82d801f0106019201cc1af050200e2032c0671fc9012e3f1802920b600540de804b0436016c03280478b2a011a032c2830095016e10d830b00f606c4102404b8fc600a482d80150106012c259830500b6297c05f405b829e0172025c08300521f8c82d800301c2077c0254047808e181a02cc21b00520554061837d1246080a025c0ef00ca3b52023c02906da0dac143821f13a100560098083002a011c7f240158106011c00180151fb6012c10e821b040a16542cc80290a860a040d9898305a6148402d404b8052016482d85950b32000c077804b1da90056038804700d2215476a801500060a0c077804b8e0604243a58df31ce204bc0254069808e00540018df11fbe01a442a8fe080d3078c001879b0259019638180d880c7020c7ed404780c6019402381bd043603043104063808e018c3c7802920b6007c04180679dd2) (ReplayFast.packedGroup 2 0x3000200340418df28007000400a80270042000626b8083008e000c000800514563eba001cfa10016000400c8f5f008a3e82000c0031f7a00147d780f101c21e940008fc10026005c7318de31ebe00cc4f685bd007900060018fa11f7a00147d780010b36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36329 : (runProg 6 (evenMask 217) (s36329,get4 s36329 0) p36329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h37 h50 h51 h57 h68 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36329 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7731 u89 89),(R u1 Z4 1)⟩,⟨(R u85 Z1070 85),Z4935,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1975 u118 118),Z5546,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2853,(R (R Z6840 u37 37) u68 68),Z2853,Z2853⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u74 Z1347 74),Z5031,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2171 74),Z6030,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3054,Z6995,Z3054,Z3054⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4223,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u32 Z1530 32),Z5183,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,Z6346,Z2342,Z2342⟩,⟨Z3234,Z7160,Z3234,Z3234⟩⟩,⟨⟨Z777,Z4715,Z777,Z777⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5301,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2484 112),Z6650,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3439,(R Z7540 u37 37),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R (R Z7798 u37 37) u118 118),(R u1 Z45 1)⟩,⟨(R Z1147 u118 118),Z4951,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u99 Z2021 99),Z5671,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2959,(R Z6868 u68 68),Z2959,Z2959⟩⟩,⟨⟨(R Z326 u3 3),Z3879,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1395,Z5064,Z1395,Z1395⟩,⟨(R u99 Z2223 99),Z6078,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3101,Z7036,Z3101,Z3101⟩⟩,⟨⟨Z632,Z4335,Z632,Z632⟩,⟨Z1572,Z5206,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z6410,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7415 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z906 u50 50),Z4773,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1756,Z5342,Z1756,Z1756⟩,⟨Z2645,(R Z6724 u68 68),Z2645,Z2645⟩,⟨Z3493,(R (R Z7580 u37 37) u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3774,(R Z7824 u118 118),Z159⟩,⟨(R u119 Z1193 119),Z4978,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2070 112),Z5727,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,Z6936,Z2988,Z2988⟩⟩,⟨⟨Z379,Z3997,Z379,Z379⟩,⟨(R u32 Z1432 32),Z5082,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R Z6137 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3131 u57 57),(R Z7096 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4503,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1604 96),Z5248,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z7461 u37 37),Z3335,Z3335⟩⟩,⟨⟨(R Z958 u51 51),Z4841,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1844,Z5363,Z1844,Z1844⟩,⟨Z2674,(R Z6779 u68 68),Z2674,Z2674⟩,⟨Z3531,(R Z7609 u37 37),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R u96 Z1245 96),Z5002,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2133 u97 97),(R Z5958 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6961,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4043,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1479,Z5138,Z1479,Z1479⟩,⟨(R Z2319 u37 37),(R Z6306 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3175,Z7131,Z3175,Z3175⟩⟩,⟨⟨Z721,Z4611,Z721,Z721⟩,⟨(R u96 Z1643 96),Z5264,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),(R Z6602 u37 37),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨Z997,Z4916,Z997,Z997⟩,⟨Z1941,Z5406,Z1941,Z1941⟩,⟨Z2754,(R Z6808 u68 68),Z2754,Z2754⟩,⟨Z3613,(R Z7694 u89 89),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R Z7745 u37 37),(R u1 Z14 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4939,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2002 u35 35) u55 55),Z5596,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2866,(R Z6845 u68 68),Z2866,Z2866⟩⟩,⟨⟨Z303,Z3865,Z303,Z303⟩,⟨(R u74 Z1353 74),Z5036,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2179,Z6046,Z2179,Z2179⟩,⟨Z3067,(R Z7009 u37 37),Z3067,Z3067⟩⟩,⟨⟨Z565,Z4255,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5193,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,Z6364,Z2346,Z2346⟩,⟨(R u119 Z3251 119),Z7170,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4734,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1733 u50 50),Z5305,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u49 Z2501 49),Z6670,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3447,(R Z7545 u37 37),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3758,(R (R Z7803 u37 37) u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1173 u55 55),Z4960,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2039 48),Z5686,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6883 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨(R (R Z1409 u75 75) u89 89),Z5068,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2238 u75 75),Z6092,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3107,Z7075,Z3107,Z3107⟩⟩,⟨⟨(R Z639 u9 9),Z4361,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1576 32),Z5212,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z6422,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z7420,Z3319,Z3319⟩⟩,⟨⟨Z921,Z4778,Z921,Z921⟩,⟨(R Z1762 u97 97),Z5347,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6729 u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3500,(R Z7585 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3800,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1216 32),Z4985,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z5744,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2992,Z6943,Z2992,Z2992⟩⟩,⟨⟨Z403,Z4011,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5092,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),Z6142,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,Z7101,Z3147,Z3147⟩⟩,⟨⟨Z671,Z4533,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5252,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z6530 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3351,(R Z7466 u37 37),Z3351,Z3351⟩⟩,⟨⟨Z967,Z4848,Z967,Z967⟩,⟨(R u99 Z1850 99),Z5368,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2678 u115 115),(R Z6786 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3542,(R Z7613 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z267,Z3848,Z267,Z267⟩,⟨(R (R Z1278 u9 9) u57 57),Z5012,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2138,(R (R Z5986 u68 68) u89 89),Z2138,Z2138⟩,⟨Z3032,Z6968,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z504 74),Z4115,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1490 u21 21),Z5144,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨Z3182,(R Z7145 u37 37),Z3182,Z3182⟩⟩,⟨⟨(R u11 Z737 11),Z4641,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1647 96),Z5268,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z6608 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3394,(R (R Z7514 u37 37) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1016,Z4923,Z1016,Z1016⟩,⟨Z1950,Z5459,Z1950,Z1950⟩,⟨(R Z2759 u50 50),(R (R Z6813 u68 68) u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3617,(R (R (R Z7707 u37 37) u89 89) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R Z7749 u118 118),(R u65 Z25 65)⟩,⟨(R Z1119 u21 21),Z4943,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u99 Z2010 99),Z5611,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u113 Z2924 113),(R (R Z6857 u37 37) u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z310,Z3870,Z310,Z310⟩,⟨(R u11 Z1368 11),Z5055,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨Z2189,(R Z6058 u89 89),Z2189,Z2189⟩,⟨Z3078,(R Z7014 u37 37),Z3078,Z3078⟩⟩,⟨⟨(R u74 Z607 74),Z4279,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1548 96),Z5197,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6378,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,(R Z7400 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4742,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1737 u50 50),Z5319,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2550 113),(R Z6686 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,(R Z7552 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3762,(R (R Z7809 u37 37) u118 118),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u119 Z1181 119),Z4969,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2047 48),Z5705,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2978,(R Z6893 u37 37),Z2978,Z2978⟩⟩,⟨⟨(R Z350 u69 69),Z3975,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1414 32),Z5072,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),Z6110,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z7085,Z3115,Z3115⟩⟩,⟨⟨Z645,Z4455,Z645,Z645⟩,⟨(R u32 Z1580 32),Z5225,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6438,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,(R Z7437 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z928,Z4789,Z928,Z928⟩,⟨(R u99 Z1800 99),Z5351,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2666,(R (R Z6737 u68 68) u89 89),Z2666,Z2666⟩,⟨Z3506,Z7590,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3816,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1229 96),Z4994,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5776,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2997,Z6949,Z2997,Z2997⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4023,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1456 96),Z5110,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),Z6158,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3155 u117 117),Z7106,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z695,Z4561,Z695,Z695⟩,⟨(R u32 Z1629 32),Z5256,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z6540 u37 37),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3359,Z7471,Z3359,Z3359⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4904,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1870 u68 68),Z5380,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2736,(R Z6796 u68 68),Z2736,Z2736⟩,⟨Z3559,(R Z7618 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z285,Z3853,Z285,Z285⟩,⟨Z1309,Z5016,Z1309,Z1309⟩,⟨(R Z2158 u10 10),(R Z6006 u68 68),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3041,(R (R Z6984 u37 37) u89 89),Z3041,Z3041⟩⟩,⟨⟨(R u74 Z508 74),Z4147,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1507 85),Z5151,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2334,Z6322,Z2334,Z2334⟩,⟨(R Z3206 u118 118),(R Z7150 u37 37),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u11 Z743 11),Z4663,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1651 96),Z5272,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R Z6620 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3424,(R Z7523 u37 37),Z3424,Z3424⟩⟩,⟨⟨Z1028,Z4927,Z1028,Z1028⟩,⟨Z1957,Z5511,Z1957,Z1957⟩,⟨(R u119 Z2833 119),(R (R Z6829 u68 68) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3632,(R Z7712 u89 89),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R Z7754 u118 118),(R u1 Z38 1)⟩,⟨(R u85 Z1126 85),Z4947,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u119 Z2017 119),Z5665,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2936 113),(R (R Z6862 u37 37) u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨(R u11 Z1376 11),Z5060,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u11 Z2205 11),(R Z6070 u37 37),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3086,Z7019,Z3086,Z3086⟩⟩,⟨⟨Z622,Z4299,Z622,Z622⟩,⟨(R u96 Z1558 96),Z5201,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6398,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7406 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z883,Z4758,Z883,Z883⟩,⟨Z1752,Z5332,Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R Z6718 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R Z7560 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z154,Z3767,(R Z7816 u37 37),Z154⟩,⟨(R u85 Z1188 85),Z4973,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),Z5711,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,Z6899,Z2984,Z2984⟩⟩,⟨⟨Z359,Z3987,Z359,Z359⟩,⟨(R u32 Z1425 32),Z5076,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),(R Z6126 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3125,(R Z7090 u118 118),Z3125,Z3125⟩⟩,⟨⟨Z651,Z4475,Z651,Z651⟩,⟨(R u96 Z1600 96),Z5237,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R (R Z6504 u37 37) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R Z7448 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z933 u81 81),Z4803,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z5357,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,⟨Z2670,(R (R Z6743 u68 68) u118 118),Z2670,Z2670⟩,⟨Z3515,Z7596,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z251,Z3827,Z251,Z251⟩,⟨(R u96 Z1238 96),Z4998,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2122,Z5883,Z2122,Z2122⟩,⟨Z3006,Z6956,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z489 74),Z4035,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1466,Z5128,Z1466,Z1466⟩,⟨Z2311,Z6295,Z2311,Z2311⟩,⟨Z3163,(R Z7122 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z704 74),Z4579,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1635 32),Z5260,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2436 112),(R Z6552 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3378,Z7486,Z3378,Z3378⟩⟩,⟨⟨Z989,Z4910,Z989,Z989⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5395,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2744,(R Z6803 u68 68),Z2744,Z2744⟩,⟨Z3564,Z7632,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z293,Z3857,Z293,Z293⟩,⟨Z1316,Z5020,Z1316,Z1316⟩,⟨Z2167,(R Z6018 u68 68),Z2167,Z2167⟩,⟨(R Z3049 u115 115),(R Z6990 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u11 Z518 11),Z4199,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1520 32),Z5160,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,(R Z6330 u118 118),Z2338,Z2338⟩,⟨Z3211,Z7155,Z3211,Z3211⟩⟩,⟨⟨(R Z772 u75 75),Z4703,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1655 96),Z5286,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R Z6628 u37 37),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3430,Z7528,Z3430,Z3430⟩⟩,⟨⟨(R Z1038 u68 68),Z4931,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1971 u118 118),Z5542,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R (R Z6834 u68 68) u89 89) u118 118),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,⟨Z3639,(R Z7717 u89 89),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z7741 u37 37),(R u1 Z6 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4936,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1976 u118 118),Z5548,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2861 u55 55),(R Z6841 u68 68),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z299,Z3862,Z299,Z299⟩,⟨Z1348,Z5033,Z1348,Z1348⟩,⟨(R u74 Z2172 74),Z6042,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3055,Z6998,Z3055,Z3055⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4235,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1531 32),Z5184,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,Z6350,Z2343,Z2343⟩,⟨(R Z3235 u55 55),Z7161,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4721,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5302,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2485 112),(R Z6654 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3443,(R (R Z7541 u37 37) u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3737,(R Z7800 u37 37),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1148,Z4952,Z1148,Z1148⟩,⟨(R u119 (R u99 Z2022 99) 119),Z5678,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨Z2962,(R (R Z6869 u68 68) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z333,Z3880,Z333,Z333⟩,⟨Z1404,Z5065,Z1404,Z1404⟩,⟨(R u99 Z2226 99),(R Z6082 u118 118),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3103,Z7069,Z3103,Z3103⟩⟩,⟨⟨Z633,Z4337,Z633,Z633⟩,⟨(R u32 Z1573 32),Z5207,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z6418 u37 37),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7416,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z907 u50 50),Z4774,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R Z1759 u97 97),Z5344,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2646,(R Z6725 u68 68),Z2646,Z2646⟩,⟨Z3495,(R Z7581 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3793,(R Z7825 u118 118),Z160⟩,⟨(R u32 Z1206 32),Z4979,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),Z5733,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2989,(R Z6938 u37 37),Z2989,Z2989⟩⟩,⟨⟨Z382,Z4001,Z382,Z382⟩,⟨(R u96 Z1440 96),Z5083,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R Z6138 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,Z7097,Z3141,Z3141⟩⟩,⟨⟨(R Z668 u69 69),Z4507,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1605 96),Z5249,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z6522 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3337,(R Z7462 u37 37),Z3337,Z3337⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4842,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u99 Z1845 99),Z5365,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2675 u115 115),(R (R Z6782 u68 68) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3533,(R Z7610 u37 37),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,⟨(R u96 Z1247 96),Z5004,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2134 u97 97),(R Z5970 u68 68),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6963 u37 37),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4047,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1482,Z5140,Z1482,Z1482⟩,⟨Z2326,(R Z6308 u89 89),Z2326,Z2326⟩,⟨Z3176,(R Z7132 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z724,Z4615,Z724,Z724⟩,⟨(R u96 Z1644 96),Z5265,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2463 48),(R Z6603 u37 37),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3388,(R Z7496 u118 118),Z3388,Z3388⟩⟩,⟨⟨Z999,Z4920,Z999,Z999⟩,⟨Z1943,Z5416,Z1943,Z1943⟩,⟨(R Z2755 u50 50),(R (R Z6810 u37 37) u68 68),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3614,(R Z7695 u89 89),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3686,(R Z7746 u37 37),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨(R u99 Z2004 99),Z5597,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u119 Z2872 119),(R Z6846 u68 68),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z304,Z3866,Z304,Z304⟩,⟨(R Z1355 u89 89),Z5042,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2180 74),Z6047,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3073,(R Z7010 u37 37),Z3073,Z3073⟩⟩,⟨⟨(R u11 Z573 11),Z4259,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u32 Z1535 32),Z5194,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,(R Z6370 u37 37),Z2347,Z2347⟩,⟨(R u119 Z3252 119),Z7171,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4735,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1734,Z5306,Z1734,Z1734⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6678 u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3451,Z7546,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3759,(R Z7805 u37 37),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1175 85),Z4966,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2041 48),Z5692,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6887,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u69 69),Z3884,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5069,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨Z3108,(R Z7077 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z640 u9 9),Z4363,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5217,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z6426,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,Z7421,Z3320,Z3320⟩⟩,⟨⟨Z922,Z4779,Z922,Z922⟩,⟨(R Z1763 u97 97),Z5348,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6730 u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3501,(R Z7586 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3810,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1218 32),Z4991,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨Z2993,Z6944,Z2993,Z2993⟩⟩,⟨⟨(R Z404 u68 68),Z4015,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1450 96),Z5097,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z6146,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,(R Z7102 u118 118),Z3150,Z3150⟩⟩,⟨⟨Z680,Z4545,Z680,Z680⟩,⟨Z1624,Z5253,Z1624,Z1624⟩,⟨(R u112 Z2429 112),(R Z6537 u37 37),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3352,(R Z7467 u37 37),Z3352,Z3352⟩⟩,⟨⟨Z968,Z4849,Z968,Z968⟩,⟨(R u99 Z1852 99),Z5375,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2679 u115 115),(R Z6787 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3553,Z7615,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z268,Z3849,Z268,Z268⟩,⟨(R (R Z1279 u9 9) u57 57),Z5013,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2141,(R Z5990 u68 68),Z2141,Z2141⟩,⟨Z3035,Z6969,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z505 74),Z4123,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1500 85),Z5145,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2330,(R Z6317 u37 37),Z2330,Z2330⟩,⟨Z3184,(R Z7146 u37 37),Z3184,Z3184⟩⟩,⟨⟨Z739,Z4643,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5269,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R (R Z6610 u37 37) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3395,(R Z7515 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1017,Z4924,Z1017,Z1017⟩,⟨Z1951,Z5466,Z1951,Z1951⟩,⟨(R u119 Z2821 119),(R Z6815 u68 68),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3618,(R (R Z7709 u37 37) u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3703,Z7751,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1121,Z4944,Z1121,Z1121⟩,⟨(R u99 Z2014 99),Z5612,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u113 Z2927 113),(R (R (R Z6858 u37 37) u68 68) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z314,Z3871,Z314,Z314⟩,⟨(R u11 Z1372 11),Z5057,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u11 Z2193 11),(R Z6060 u89 89),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3080,(R Z7015 u37 37),Z3080,Z3080⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4283,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1549 96),Z5198,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z6382 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,Z7401,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5327,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6702,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,Z7554,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3763,(R (R Z7810 u37 37) u118 118),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1185 85),Z4970,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),Z5706,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2979,Z6894,Z2979,Z2979⟩⟩,⟨⟨(R Z352 u69 69),Z3981,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1419 32),Z5073,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6114,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3119,(R Z7087 u37 37),Z3119,Z3119⟩⟩,⟨⟨Z647,Z4459,Z647,Z647⟩,⟨(R u32 Z1581 32),Z5230,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6446,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z7441 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R Z930 u81 81),Z4790,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u99 Z1809 99),Z5353,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨Z2667,(R Z6738 u68 68),Z2667,Z2667⟩,⟨Z3510,Z7591,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R u96 Z1232 96),Z4995,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5787,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2998,(R Z6951 u37 37),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),Z4027,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1457 96),Z5116,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨(R Z3156 u117 117),(R Z7118 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z697 u10 10),Z4563,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1631 32),Z5257,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),Z6542,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3372,(R Z7474 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4905,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1899,Z5384,Z1899,Z1899⟩,⟨Z2737,(R (R Z6798 u37 37) u68 68),Z2737,Z2737⟩,⟨Z3560,Z7621,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,⟨Z1311,Z5017,Z1311,Z1311⟩,⟨(R Z2162 u10 10),(R Z6008 u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,(R Z6985 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z509 74),Z4155,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1512 85),Z5152,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2335,Z6323,Z2335,Z2335⟩,⟨Z3207,(R Z7151 u37 37),Z3207,Z3207⟩⟩,⟨⟨Z748,Z4665,Z748,Z748⟩,⟨(R u96 Z1652 96),Z5274,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R Z6622 u37 37),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3425,Z7524,Z3425,Z3425⟩⟩,⟨⟨Z1030,Z4928,Z1030,Z1030⟩,⟨Z1959,Z5537,Z1959,Z1959⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R (R Z6831 u37 37) u68 68) u89 89),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3633,(R (R Z7713 u89 89) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,Z7756,(R u1 Z39 1)⟩,⟨(R u85 Z1127 85),Z4948,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2018,Z5666,Z2018,Z2018⟩,⟨(R Z2942 u89 89),(R Z6863 u68 68),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z321 u3 3),Z3875,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u11 Z1377 11),Z5061,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u11 Z2208 11),(R Z6072 u37 37),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3087,Z7025,Z3087,Z3087⟩⟩,⟨⟨Z626,Z4303,Z626,Z626⟩,⟨(R u96 Z1559 96),Z5202,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6400,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7409,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z894,Z4763,Z894,Z894⟩,⟨Z1753,Z5334,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R (R Z6720 u68 68) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,Z7564,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z155,Z3769,(R Z7817 u37 37),Z155⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4974,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2064 112),Z5712,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,Z6932,Z2985,Z2985⟩⟩,⟨⟨Z360,Z3989,Z360,Z360⟩,⟨(R u32 Z1426 32),Z5077,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),(R Z6128 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3126 u57 57),Z7092,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z654,Z4483,Z654,Z654⟩,⟨(R u96 Z1601 96),Z5241,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z6506 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,Z7450,Z3328,Z3328⟩⟩,⟨⟨(R Z934 u81 81),Z4804,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),Z5358,(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,⟨Z2671,(R Z6745 u68 68),Z2671,Z2671⟩,⟨Z3527,(R Z7605 u37 37),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z257,Z3828,Z257,Z257⟩,⟨(R u96 Z1241 96),Z4999,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2125,(R Z5934 u118 118),Z2125,Z2125⟩,⟨Z3009,Z6957,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z491 74),Z4037,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1472,Z5132,Z1472,Z1472⟩,⟨Z2314,Z6296,Z2314,Z2314⟩,⟨Z3164,(R Z7125 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z706,Z4583,Z706,Z706⟩,⟨(R u32 Z1636 32),Z5261,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),Z6558,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3380,(R Z7490 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z992,Z4911,Z992,Z992⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5397,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2748,(R Z6804 u68 68),Z2748,Z2748⟩,⟨Z3566,(R (R Z7689 u37 37) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3858,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1328 u10 10),Z5021,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2168,(R Z6020 u68 68),Z2168,Z2168⟩,⟨(R Z3050 u115 115),(R Z6991 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u11 Z519 11),Z4207,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1521 32),Z5167,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,Z6338,Z2339,Z2339⟩,⟨Z3223,Z7156,Z3223,Z3223⟩⟩,⟨⟨(R Z773 u75 75),Z4705,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1656 96),Z5287,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z6630,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3434,Z7529,Z3434,Z3434⟩⟩,⟨⟨(R Z1039 u68 68),Z4932,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1972,Z5543,Z1972,Z1972⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6836 u68 68) u89 89),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3641,(R (R Z7718 u89 89) u118 118),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R Z7742 u37 37),(R u1 Z7 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4937,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨(R Z2864 u55 55),(R Z6842 u68 68),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u74 Z1349 74),Z5034,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2176,Z6043,Z2176,Z2176⟩,⟨Z3056,Z6999,Z3056,Z3056⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4239,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1532 32),Z5185,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,(R Z6358 u89 89),Z2344,Z2344⟩,⟨(R Z3236 u55 55),(R Z7164 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4723,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨(R u112 Z2487 112),(R Z6656 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3445,(R Z7543 u37 37),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R Z7801 u37 37),(R u65 Z67 65)⟩,⟨Z1154,Z4956,Z1154,Z1154⟩,⟨Z2030,Z5679,Z2030,Z2030⟩,⟨Z2965,(R Z6881 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R (R Z1407 u75 75) u89 89),Z5066,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u99 Z2229 99),(R Z6084 u118 118),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3104,(R Z7071 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z634,Z4353,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5210,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z6419 u37 37),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,Z7417,Z3317,Z3317⟩⟩,⟨⟨(R Z908 u50 50),Z4775,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1760 u97 97),Z5345,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2647,(R (R Z6726 u68 68) u118 118),Z2647,Z2647⟩,⟨Z3496,(R Z7582 u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3794,(R Z7834 u118 118),Z161⟩,⟨(R u32 Z1209 32),Z4981,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z5738,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2990,Z6939,Z2990,Z2990⟩⟩,⟨⟨(R Z400 u68 68),Z4003,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1444 96),Z5085,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R Z6139 u37 37),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3143,(R Z7099 u37 37),Z3143,Z3143⟩⟩,⟨⟨(R Z669 u69 69),Z4509,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1606 96),Z5250,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R Z6526 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3339,(R (R Z7463 u37 37) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4843,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u99 Z1846 99),Z5366,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2676 u115 115),(R Z6783 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3536,(R Z7611 u37 37),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z263,Z3842,Z263,Z263⟩,⟨Z1255,Z5006,Z1255,Z1255⟩,⟨(R Z2135 u97 97),(R Z5974 u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3028,Z6964,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z501 74),Z4055,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1485,Z5141,Z1485,Z1485⟩,⟨Z2327,Z6310,Z2327,Z2327⟩,⟨Z3180,Z7135,Z3180,Z3180⟩⟩,⟨⟨(R u11 Z735 11),Z4633,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1645 96),Z5266,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R Z6604 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3392,Z7499,Z3392,Z3392⟩⟩,⟨⟨Z1005,Z4921,Z1005,Z1005⟩,⟨Z1944,Z5453,Z1944,Z1944⟩,⟨(R Z2756 u50 50),(R Z6811 u68 68),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3615,(R (R Z7705 u37 37) u89 89),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R Z7747 u37 37),(R u65 Z19 65)⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨(R u119 Z2006 119),Z5603,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2892 u118 118),(R Z6847 u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨Z1360,Z5044,Z1360,Z1360⟩,⟨(R u74 Z2182 74),Z6048,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3075,(R (R Z7011 u37 37) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u11 Z574 11),Z4267,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u96 Z1546 96),Z5195,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R Z6372 u37 37),Z2348,Z2348⟩,⟨(R u119 Z3254 119),Z7172,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4739,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1735 u50 50),Z5311,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2508 113),(R Z6680 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R Z7547 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R Z7806 u37 37),(R u65 Z71 65)⟩,⟨(R u85 Z1177 85),Z4967,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2044 48),Z5697,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6888,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u69 69),Z3885,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5070,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),Z6096,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,Z7082,Z3109,Z3109⟩⟩,⟨⟨(R Z643 u9 9),Z4375,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5220,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R Z6430 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,(R Z7434 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z924,Z4782,Z924,Z924⟩,⟨(R u99 Z1796 99),Z5349,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6734 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3503,(R Z7587 u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z4992,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z5746,Z2084,Z2084⟩,⟨Z2995,Z6946,Z2995,Z2995⟩⟩,⟨⟨(R Z405 u68 68),Z4017,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1451 96),Z5104,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R Z6150 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u117 117),Z7104,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z692 u10 10),Z4549,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1627 32),Z5254,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R Z6538 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩,⟨⟨Z970,Z4854,Z970,Z970⟩,⟨Z1856,Z5376,Z1856,Z1856⟩,⟨Z2680,(R Z6793 u68 68),Z2680,Z2680⟩,⟨Z3555,Z7616,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z269,Z3850,Z269,Z269⟩,⟨(R (R Z1280 u9 9) u57 57),Z5014,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2144,(R (R Z5998 u37 37) u68 68),Z2144,Z2144⟩,⟨Z3037,Z6970,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z506 74),Z4131,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1501 85),Z5146,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2332,(R Z6318 u37 37),Z2332,Z2332⟩,⟨Z3191,(R (R Z7147 u37 37) u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u11 Z741 11),Z4659,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1649 96),Z5270,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R (R Z6612 u37 37) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3397,(R (R Z7517 u89 89) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z1019,Z4925,Z1019,Z1019⟩,⟨Z1954,Z5467,Z1954,Z1954⟩,⟨(R u119 Z2822 119),(R Z6816 u68 68),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3619,(R (R Z7710 u37 37) u89 89),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3704,Z7752,Z35⟩,⟨(R u85 Z1122 85),Z4945,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z5653,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨(R u113 Z2930 113),(R (R Z6860 u37 37) u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z315,Z3872,Z315,Z315⟩,⟨(R u11 Z1374 11),Z5058,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u11 Z2199 11),Z6062,(R u11 Z2199 11),(R u11 Z2199 11)⟩,⟨Z3081,Z7016,Z3081,Z3081⟩⟩,⟨⟨Z618,Z4285,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5199,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R Z6384 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7403 u37 37),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4751,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5328,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z6710,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R Z7558 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3764,(R (R Z7811 u37 37) u118 118),Z152⟩,⟨(R u85 Z1186 85),Z4971,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),Z5707,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2982,(R Z6896 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5074,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z6118,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3120,Z7088,Z3120,Z3120⟩⟩,⟨⟨Z648,Z4463,Z648,Z648⟩,⟨(R u32 Z1582 32),Z5235,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R Z6494 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,(R Z7445 u37 37),Z3325,Z3325⟩⟩,⟨⟨(R Z931 u81 81),Z4793,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5355,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2668,(R (R Z6740 u37 37) u68 68),Z2668,Z2668⟩,⟨Z3512,Z7594,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z249,Z3823,Z249,Z249⟩,⟨(R u96 Z1235 96),Z4996,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5841,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2999,Z6952,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z486 74),Z4031,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1458 96),Z5122,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,Z6166,Z2305,Z2305⟩,⟨(R Z3157 u117 117),(R (R Z7120 u37 37) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u74 Z702 74),Z4571,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1632 32),Z5258,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),Z6546,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3373,(R Z7480 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4907,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5390,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2742,(R Z6799 u68 68),Z2742,Z2742⟩,⟨Z3561,(R Z7625 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z289,Z3855,Z289,Z289⟩,⟨Z1312,Z5018,Z1312,Z1312⟩,⟨Z2164,(R (R Z6010 u68 68) u118 118),Z2164,Z2164⟩,⟨(R Z3046 u115 115),(R (R Z6987 u89 89) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z510 74),Z4181,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1515 u89 89),Z5154,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2336,Z6324,Z2336,Z2336⟩,⟨(R Z3208 u118 118),Z7152,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z766,Z4667,Z766,Z766⟩,⟨(R u96 Z1653 96),Z5275,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R Z6624 u37 37),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,Z7525,Z3427,Z3427⟩⟩,⟨⟨(R Z1036 u68 68),Z4929,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z6832 u68 68) u89 89),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3635,(R Z7715 u89 89),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3715,Z7766,(R u1 Z41 1)⟩,⟨(R u85 Z1129 85),Z4949,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u119 Z2019 119),Z5667,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2946,(R (R Z6864 u68 68) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z322 u3 3),Z3877,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u11 Z1379 11),Z5062,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u99 Z2217 99),Z6074,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3092,(R Z7028 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z627,Z4307,Z627,Z627⟩,⟨(R u96 Z1560 96),Z5203,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R Z6405 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7412 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z897,Z4768,Z897,Z897⟩,⟨Z1754,Z5337,Z1754,Z1754⟩,⟨(R Z2574 u118 118),(R Z6721 u68 68),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3489,Z7566,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z156,Z3771,(R Z7818 u118 118),Z156⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4976,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2065 112),Z5714,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2986,Z6933,Z2986,Z2986⟩⟩,⟨⟨Z377,Z3991,Z377,Z377⟩,⟨(R u32 Z1430 32),Z5078,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),Z6130,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3127 u57 57),Z7093,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z660,Z4495,Z660,Z660⟩,⟨(R u96 Z1602 96),Z5242,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z6510 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,Z7451,Z3331,Z3331⟩⟩,⟨⟨Z936,Z4828,Z936,Z936⟩,⟨Z1818,Z5360,Z1818,Z1818⟩,⟨Z2672,(R Z6746 u68 68),Z2672,Z2672⟩,⟨Z3528,(R Z7606 u37 37),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z258,Z3829,Z258,Z258⟩,⟨(R u96 Z1242 96),Z5000,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2130 u97 97),Z5951,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3018,Z6958,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z492 74),Z4039,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1476,Z5133,Z1476,Z1476⟩,⟨(R Z2317 u37 37),Z6298,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3165,(R Z7129 u37 37),Z3165,Z3165⟩⟩,⟨⟨(R u74 Z714 74),Z4587,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1638 32),Z5262,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2457 48),Z6566,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩,⟨⟨Z993,Z4913,Z993,Z993⟩,⟨Z1924,Z5403,Z1924,Z1924⟩,⟨Z2749,(R Z6805 u68 68),Z2749,Z2749⟩,⟨Z3589,(R Z7690 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3859,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1330 u10 10),Z5029,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2169 74),(R Z6022 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3051 u115 115),(R Z6993 u37 37),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u11 Z522 11),Z4211,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1522 32),Z5173,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,Z6342,Z2340,Z2340⟩,⟨(R Z3232 u55 55),Z7157,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z774,Z4711,Z774,Z774⟩,⟨(R u96 Z1657 96),Z5293,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R Z6634 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3436,Z7530,Z3436,Z3436⟩⟩,⟨⟨(R Z1040 u68 68),Z4933,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1973 u118 118),Z5544,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2840,(R (R Z6837 u68 68) u89 89),Z2840,Z2840⟩,⟨Z3656,(R Z7721 u89 89),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R (R Z7743 u37 37) u118 118),(R u1 Z13 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4938,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1998 u35 35) u37 37) u55 55),Z5592,(R (R (R Z1998 u35 35) u37 37) u55 55),(R (R (R Z1998 u35 35) u37 37) u55 55)⟩,⟨(R Z2865 u55 55),(R (R Z6843 u68 68) u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z302,Z3864,Z302,Z302⟩,⟨(R u74 Z1350 74),Z5035,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2177 74),Z6044,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3066,Z7000,Z3066,Z3066⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4247,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1533 32),Z5186,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z6362,Z2345,Z2345⟩,⟨(R u119 Z3248 119),(R Z7165 u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4729,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z5304,Z1723,Z1723⟩,⟨(R u49 Z2500 49),Z6664,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3446,(R Z7544 u37 37),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7802 u37 37),(R u65 Z68 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4958,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2038 48),Z5681,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6882 u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z3882,Z336,Z336⟩,⟨(R Z1408 u89 89),Z5067,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u99 Z2232 99),Z6090,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3105,(R Z7074 u37 37),Z3105,Z3105⟩⟩,⟨⟨Z638,Z4359,Z638,Z638⟩,⟨(R u32 Z1575 32),Z5211,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z6420 u37 37),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,(R Z7418 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z920,Z4776,Z920,Z920⟩,⟨(R Z1761 u97 97),Z5346,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2648,(R Z6728 u68 68),Z2648,Z2648⟩,⟨Z3498,(R (R Z7583 u89 89) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3799,(R Z7847 u118 118),(R Z163 u3 3)⟩,⟨(R u32 Z1215 32),Z4983,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z5743,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R Z6941 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z401 u68 68),Z4005,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u96 Z1445 96),Z5086,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z6140 u37 37),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3144,Z7100,Z3144,Z3144⟩⟩,⟨⟨(R Z670 u69 69),Z4511,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1607 96),Z5251,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R Z6528 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3341,(R Z7465 u37 37),Z3341,Z3341⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4844,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u99 Z1847 99),Z5367,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2677 u115 115),(R (R Z6785 u37 37) u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3540,Z7612,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z265,Z3847,Z265,Z265⟩,⟨(R Z1275 u9 9),Z5007,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2136,(R Z5978 u68 68),Z2136,Z2136⟩,⟨Z3031,(R Z6966 u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z503 74),Z4059,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1489,Z5143,Z1489,Z1489⟩,⟨Z2328,Z6311,Z2328,Z2328⟩,⟨Z3181,Z7136,Z3181,Z3181⟩⟩,⟨⟨(R u11 Z736 11),Z4635,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1646 96),Z5267,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z6606 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,(R Z7512 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z1015,Z4922,Z1015,Z1015⟩,⟨(R Z1946 u37 37),Z5454,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2757 u50 50),(R Z6812 u68 68),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3616,(R (R Z7706 u37 37) u89 89),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,Z7748,(R u65 Z21 65)⟩,⟨(R Z1116 u21 21),Z4942,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5610,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u113 Z2921 113),(R (R Z6856 u37 37) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z309,Z3869,Z309,Z309⟩,⟨(R u11 Z1363 11),Z5046,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨Z2183,Z6050,Z2183,Z2183⟩,⟨Z3077,(R Z7013 u37 37),Z3077,Z3077⟩⟩,⟨⟨(R Z591 u10 10),Z4275,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1547 96),Z5196,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6374,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u119 Z3255 119),Z7398,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4741,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1736 u50 50),Z5317,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6682 u118 118),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3454,Z7551,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7807 u37 37),(R u65 Z126 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4968,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2045 48),Z5704,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2976,(R Z6890 u89 89),Z2976,Z2976⟩⟩,⟨⟨(R Z349 u69 69),Z3886,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1413,Z5071,Z1413,Z1413⟩,⟨(R u48 Z2247 48),Z6098,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3113,(R Z7084 u89 89),Z3113,Z3113⟩⟩,⟨⟨(R Z644 u9 9),Z4415,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5224,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R Z6432 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,(R (R Z7436 u37 37) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z927,Z4787,Z927,Z927⟩,⟨(R u99 Z1798 99),Z5350,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2665,(R Z6735 u68 68),Z2665,Z2665⟩,⟨Z3505,(R Z7589 u37 37),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3814,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z4993,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2105 u9 9),Z5771,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2996,(R Z6948 u89 89),Z2996,Z2996⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4019,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1452 96),Z5105,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R Z6152 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3153 u117 117),Z7105,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z693 u10 10),Z4559,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1628 32),Z5255,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R Z6539 u37 37),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3357,(R Z7469 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z979,Z4859,Z979,Z979⟩,⟨Z1858,Z5379,Z1858,Z1858⟩,⟨(R u49 Z2686 49),(R (R Z6795 u68 68) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3557,Z7617,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z270,Z3852,Z270,Z270⟩,⟨Z1307,Z5015,Z1307,Z1307⟩,⟨Z2157,(R Z6002 u68 68),Z2157,Z2157⟩,⟨Z3038,(R Z6982 u89 89),Z3038,Z3038⟩⟩,⟨⟨(R u74 Z507 74),Z4143,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1506 85),Z5147,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2333,(R Z6319 u37 37),Z2333,Z2333⟩,⟨(R Z3205 u118 118),(R Z7149 u37 37),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u11 Z742 11),Z4661,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1650 96),Z5271,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R Z6618 u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3399,(R Z7520 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1024,Z4926,Z1024,Z1024⟩,⟨Z1955,Z5470,Z1955,Z1955⟩,⟨(R u119 Z2823 119),(R Z6817 u68 68),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3620,(R (R Z7711 u37 37) u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3706,Z7753,(R u1 Z36 1)⟩,⟨(R u85 Z1124 85),Z4946,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u99 Z2016 99),Z5658,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2933 113),(R (R Z6861 u37 37) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z316,Z3873,Z316,Z316⟩,⟨Z1375,Z5059,Z1375,Z1375⟩,⟨(R u11 Z2202 11),Z6064,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3082,(R Z7017 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z621,Z4291,Z621,Z621⟩,⟨(R u96 Z1557 96),Z5200,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6390,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7404,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4757,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,Z5330,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z6717 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z7559 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z153,Z3765,(R Z7815 u37 37),Z153⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4972,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2058 112),Z5710,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2983,Z6898,Z2983,Z2983⟩⟩,⟨⟨Z354,Z3985,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5075,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),Z6120,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z7089,Z3121,Z3121⟩⟩,⟨⟨Z650,Z4471,Z650,Z650⟩,⟨(R u96 Z1599 96),Z5236,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,(R (R Z6502 u37 37) u89 89),Z2401,Z2401⟩,⟨Z3326,Z7446,Z3326,Z3326⟩⟩,⟨⟨(R Z932 u81 81),Z4797,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),Z5356,(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,⟨Z2669,(R Z6741 u68 68),Z2669,Z2669⟩,⟨Z3514,Z7595,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z250,Z3826,Z250,Z250⟩,⟨(R u96 Z1236 96),Z4997,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z5879,Z2110,Z2110⟩,⟨Z3005,(R Z6954 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z488 74),Z4033,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1463,Z5127,Z1463,Z1463⟩,⟨Z2308,Z6294,Z2308,Z2308⟩,⟨Z3158,(R Z7121 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z703 74),Z4575,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1633 32),Z5259,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),(R Z6550 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,(R Z7482 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4909,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5394,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2743,(R (R Z6801 u68 68) u118 118),Z2743,Z2743⟩,⟨Z3563,Z7630,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z292,Z3856,Z292,Z292⟩,⟨Z1314,Z5019,Z1314,Z1314⟩,⟨(R u74 Z2166 74),(R (R Z6012 u68 68) u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3047 u115 115),(R Z6989 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 Z511 74),Z4191,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1519,Z5156,Z1519,Z1519⟩,⟨Z2337,Z6326,Z2337,Z2337⟩,⟨(R Z3210 u118 118),(R Z7153 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z771 u75 75),Z4701,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1654 96),Z5280,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),(R Z6626 u37 37),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3428,(R Z7526 u118 118),Z3428,Z3428⟩⟩,⟨⟨Z1037,Z4930,Z1037,Z1037⟩,⟨Z1968,Z5541,Z1968,Z1968⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z6833 u68 68) u89 89),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3637,(R Z7716 u89 89),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7797 u37 37),(R u1 Z42 1)⟩,⟨Z1138,Z4950,Z1138,Z1138⟩,⟨(R u119 (R u99 Z2020 99) 119),Z5669,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨Z2958,(R Z6866 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R Z323 u3 3),Z3878,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u11 Z1380 11),Z5063,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2218,Z6076,Z2218,Z2218⟩,⟨Z3099,(R Z7030 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z628,Z4323,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5205,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R Z6406 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7413,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z905 u50 50),Z4772,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1755,Z5340,Z1755,Z1755⟩,⟨Z2628,(R (R Z6723 u37 37) u68 68),Z2628,Z2628⟩,⟨Z3491,(R Z7578 u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3773,Z7822,Z158⟩,⟨(R u119 Z1192 119),Z4977,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2067 112),Z5720,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2987,(R Z6935 u89 89),Z2987,Z2987⟩⟩,⟨⟨Z378,Z3995,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5080,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z6132,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3130 u57 57),Z7094,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4499,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1603 96),Z5247,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,Z7452,Z3333,Z3333⟩⟩,⟨⟨(R Z957 u3 3),Z4839,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1834,Z5362,Z1834,Z1834⟩,⟨Z2673,(R Z6747 u68 68),Z2673,Z2673⟩,⟨Z3530,(R (R Z7607 u37 37) u118 118),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z260,Z3830,Z260,Z260⟩,⟨(R u96 Z1244 96),Z5001,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2131 u97 97),(R Z5954 u68 68),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6960 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4041,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1478,Z5137,Z1478,Z1478⟩,⟨Z2318,Z6300,Z2318,Z2318⟩,⟨Z3166,Z7130,Z3166,Z3166⟩⟩,⟨⟨(R u74 Z715 74),Z4589,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1642 32),Z5263,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R Z6601 u37 37),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3384,(R Z7493 u37 37),Z3384,Z3384⟩⟩,⟨⟨Z995,Z4915,Z995,Z995⟩,⟨Z1936,Z5405,Z1936,Z1936⟩,⟨Z2750,(R (R Z6807 u68 68) u89 89),Z2750,Z2750⟩,⟨Z3595,(R Z7691 u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3860,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1333 u10 10),Z5030,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2170,(R Z6026 u68 68),Z2170,Z2170⟩,⟨Z3052,Z6994,Z3052,Z3052⟩⟩,⟨⟨(R u11 Z531 11),Z4215,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1523 32),Z5178,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,Z6344,Z2341,Z2341⟩,⟨(R Z3233 u55 55),(R Z7158 u118 118),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z775 u75 75),Z4713,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1658 96),Z5298,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z6642,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,(R Z7539 u37 37),Z3437,Z3437⟩⟩,⟨⟨(R Z1041 u68 68),Z4934,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1974 u118 118),Z5545,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2852,(R (R Z6838 u68 68) u89 89),Z2852,Z2852⟩,⟨Z3660,(R (R Z7724 u89 89) u118 118),Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36329 ok36329)
