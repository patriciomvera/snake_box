import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s35560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1044938474622943292) (lf 57349)) (node (lf 7181131821) (lf 837755302262030364) (lf 7181131821) (lf 7181131821)) (node (lf 13490512009) (lf 8486313014205142695976) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 891816085010481203) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 918828892453707914) (lf 3342685) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132503030849681) (lf 136355549151352) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839151175) (lf 8486340039101441851438) (lf 5839151175) (lf 5839151175)) (node (lf 2007251) (lf 6493884492663606050824) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426501156891) (lf 102264246198330) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526453) (lf 8412724187497681911832) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 1117015866312949856) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846119099) (lf 8559982881516640485388) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100747921) (lf 109962706640940) (lf 15100747921) (lf 15100747921)) (node (lf 1564735) (lf 8412724189696705167388) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 792710508217499660) (lf 15906709733) (lf 15906709733)) (node (lf 70926620958785) (lf 891797393983979546) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1335443) (lf 3391797) (lf 9445795918614033694780) (lf 1335443)) (node (lf 59927477755949) (lf 109962438246440) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695883) (lf 9150449844055423057960) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167116) (lf 1112519962461585468) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1728659) (lf 3457383) (lf 1728659) (lf 1728659)) (node (lf 483379) (lf 8486204919017992585240) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 8486340042399976734772) (lf 6510272537) (lf 6510272537)) (node (lf 8389566549) (lf 8559982879317617229832) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361549) (lf 139647641542782) (lf 10537361549) (lf 10537361549)) (node (lf 138001528627387) (lf 9297870667660967264284) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862871) (lf 1117024663345496150) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180253) (lf 8191201122429109239820) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15369314467) (lf 954865384912748602) (lf 15369314467) (lf 15369314467)) (node (lf 12819325087) (lf 9372080982320913285148) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 999876091076919308) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686305) (lf 8707908122574102265882) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 22541666164741) (lf 3375425) (lf 9445732873716808532038) (lf 22541666164741)) (node (lf 7449485359) (lf 864790094165835828) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 9372080988917983051816) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 120952453726259) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116560313417880) (lf 3539315) (lf 116560313417880) (lf 116560313417880)) (node (lf 16443220149) (lf 8486258962213521129496) (lf 16443220149) (lf 16443220149)) (node (lf 14967087323) (lf 1080969476167958586) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 8560136001704948105224) (lf 974935) (lf 974935))) (node (node (lf 121508719730829) (lf 864776899690758172) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 900815593455075356) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338129) (lf 1135039062928752742) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513899808129212) (lf 1071933684510752780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766243) (lf 1026937272601968724) (lf 11342766243) (lf 11342766243)) (node (lf 17248559295) (lf 8486340030305348829214) (lf 17248559295) (lf 17248559295)) (node (lf 128108608659657) (lf 1112492472388780058) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 8707755012281399296048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502150) (lf 3342667) (lf 1153049056546455632) (lf 900812294652502150)) (node (lf 130854635823270) (lf 117661167124566) (lf 130854635823270) (lf 130854635823270)) (node (lf 6107619411) (lf 9150539918246993887276) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347177) (lf 130853897093200) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261038683667218440) (lf 3383707) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023615) (lf 8264979098121896673304) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 9298276008120105762874) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315186360) (lf 8191345235418162102280) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671595665) (lf 963857191004717086) (lf 10671595665) (lf 10671595665)) (node (lf 103916399665309) (lf 9150422815860589019164) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789603) (lf 891811141637423112) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 7305703371390492999706) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 97318121824393) (lf 1135032459752079460) (lf 97318121824393) (lf 97318121824393)) (node (lf 15302557896) (lf 6420241649148895789096) (lf 15302557896) (lf 15302557896)) (node (lf 9150634525732254580904) (lf 96765009854512) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260687) (lf 8781650074967428808752) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 8191345264005464424508) (lf 155655)) (node (lf 1342130966160048162) (lf 1026906486611935260) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745551) (lf 9371756729744811786280) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 103366106153020) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 148439304617990) (lf 3318163) (lf 148439304617990) (lf 148439304617990)) (node (lf 132504104607917) (lf 1144050654458658936) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 8486511175887282241582) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 8117197971152999383048) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 13422952515) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 8486529178191163850776) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 138554572865660) (lf 69825498701903) (lf 69825498701903)) (node (lf 70926889558109) (lf 6936768482219049484300) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1008893188419813520) (lf 131952938606636) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8523358271) (lf 9298167905236374257692) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 846753703746043916) (lf 16443613413) (lf 16443613413)) (node (lf 14167680481138641207360) (lf 9445624763136495632410) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 73735) (lf 3359031) (lf 1044943972181082182) (lf 73735)) (node (lf 11879686285) (lf 864785696119324716) (lf 11879686285) (lf 11879686285)) (node (lf 1053962173398220938) (lf 8486511172588747358248) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 9298226494919463764140) (lf 1153057306910392380) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537345171) (lf 3178861) (lf 10537345171) (lf 10537345171)) (node (lf 1532083) (lf 6198817661073102192664) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 8265006135112823734324) (lf 8120868889) (lf 8120868889)) (node (lf 16980582645) (lf 6936768480020026228744) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861595) (lf 837753102903230488) (lf 12684861595) (lf 12684861595)) (node (lf 1126004373065261234) (lf 8264898035527627112476) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699612319) (lf 9150621011627589025888) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719069) (lf 9445579719443640451084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369347241) (lf 131953878130746) (lf 15369347241) (lf 15369347241)) (node (lf 17114325151) (lf 9297915704756752678942) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 1044912087350706188) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956250817) (lf 7305757426680649449520) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1188972293469052934) (lf 3547567) (lf 9445804931310846591046) (lf 1188972293469052934)) (node (lf 385063) (lf 864793392700719162) (lf 385063) (lf 385063)) (node (lf 778319) (lf 900818893063749676) (lf 778319) (lf 778319)) (node (lf 9372026984762366017742) (lf 122052099571763) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563207) (lf 3424633) (lf 2080563207) (lf 2080563207)) (node (lf 516119) (lf 9150359763266782461976) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 8265096210403906191418) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 891787498379329544) (lf 2023639) (lf 2023639))) (node (node (lf 6375596059) (lf 1026906486276390940) (lf 6375596059) (lf 6375596059)) (node (lf 35738221977629) (lf 6862999529118679597084) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 1144052859924365436) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726687) (lf 8707854071681992327180) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515811) (lf 131955757768790) (lf 15503515811) (lf 15503515811)) (node (lf 17248559293) (lf 9150539910550412492830) (lf 17248559293) (lf 17248559293)) (node (lf 136904835915977) (lf 135800021450778) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 999895880608383024) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155085) (lf 3260753) (lf 8560289170271767347292) (lf 1155085)) (node (lf 35737416622121) (lf 138551888052348) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 1080987067414741036) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837160) (lf 1062970470351863900) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253513) (lf 3277185) (lf 1253513) (lf 1253513)) (node (lf 9076653869361316282518) (lf 9297996766251510611992) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 1080987068756918336) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615707) (lf 8707863076682223829000) (lf 8389615707) (lf 8389615707))) (node (node (lf 12953313433) (lf 131951999082526) (lf 12953313433) (lf 12953313433)) (node (lf 139101174472885) (lf 9298023790048298139676) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430972003) (lf 1112510063367127048) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445881518900173848766) (lf 8560081968405024210970) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11879653513) (lf 136355548954691) (lf 11879653513) (lf 11879653513)) (node (lf 12027664488512300269574) (lf 8264916056523206393896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 999897535378866224) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 8781713125362212110384) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3326251) (lf 9445723861019995635772) (lf 548883)) (node (lf 1417261) (lf 1134992877669023772) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 1080966176425066536) (lf 876635) (lf 876635)) (node (lf 1639378441399468076) (lf 1112510066856788028) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316510998665) (lf 3375461) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030800529) (lf 6346382606463792283672) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108007568553951382) (lf 9150620984139798331438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 8781280757807751200776) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 123154966773827) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 9298194924635115274264) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 9150548947436481200212) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727329366109) (lf 8191147079233580695564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1008911880117485712) (lf 1008901983371526190) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 4228243487) (lf 9150611967044938924060) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 891789700019830796) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 1062934181703188506) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 581639) (lf 3506487) (lf 8191345269503022563398) (lf 581639)) (node (lf 130304007577741) (lf 131952939237420) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 1080989266169593896) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324271) (lf 135802974240838) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990681) (lf 3309933) (lf 12147990681) (lf 12147990681)) (node (lf 11363716799950966136882) (lf 8264852997332330070040) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272664) (lf 8486511179185817124916) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980549861) (lf 8191147077034557440008) (lf 16980549861) (lf 16980549861))) (node (node (lf 1548445) (lf 131951597019160) (lf 1548445) (lf 1548445)) (node (lf 1548349) (lf 9297915703657241051164) (lf 1548349) (lf 1548349)) (node (lf 8265145767599913156766) (lf 9298276029010826690656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224522429) (lf 8560181039900245147660) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125355869667490) (lf 1026926277485690944) (lf 125355869667490) (lf 125355869667490)) (node (lf 96718788228421268288241712) (lf 8264952079822667284510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500755045) (lf 1112518859728715788) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 8560136023695180660784) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 110511187370119) (lf 3260743) (lf 1071977664975962192) (lf 110511187370119)) (node (lf 7449600047) (lf 1116994971833925690) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9297996777246626889772) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 127550328799283) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 6862999526919656341528) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 8486511182484352008250) (lf 16846119067) (lf 16846119067)) (node (lf 8658034745) (lf 8781541966586139164680) (lf 8658034745) (lf 8658034745))) (node (node (lf 10671579287) (lf 1116978478823964700) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311901) (lf 8412526031313100505116) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321437) (lf 630578722608611336) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711701987074490430) (lf 8707863078881247084556) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1384489) (lf 131956428505155) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 8486511167091189219358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789388457) (lf 846773490995847216) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195149) (lf 1153018270220681264) (lf 3195149) (lf 3195149)))) (node (node (node (lf 147337511018500) (lf 3178841) (lf 8781713149551467921500) (lf 147337511018500)) (node (lf 1369121227842879528) (lf 131955757809750) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804051) (lf 1135039059036438572) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011597586608) (lf 1112518865231642718) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 17044376608787) (lf 83572548526104) (lf 17044376608787) (lf 17044376608787)) (node (lf 3825639449) (lf 1117002668952191000) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928845) (lf 1117024661869101120) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114833147) (lf 8781713103371979554824) (lf 17114833147) (lf 17114833147))) (node (node (lf 15101075615) (lf 783718703467708456) (lf 15101075615) (lf 15101075615)) (node (lf 139100905971885) (lf 1080980469271134236) (lf 139100905971885) (lf 139100905971885)) (node (lf 1603345245998456930) (lf 1112518859460280328) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 70927023841377) (lf 7305757414586021543962) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 101716705222793) (lf 1144050654123114616) (lf 101716705222793) (lf 101716705222793)) (node (lf 127007083520135) (lf 8264925063722461151272) (lf 127007083520135) (lf 127007083520135)) (node (lf 876643) (lf 1062947930162167856) (lf 876643) (lf 876643)) (node (lf 3195163) (lf 8117459208518689669180) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3260721) (lf 9445732868219250393148) (lf 1204359)) (node (lf 4094009357) (lf 1116979578671136798) (lf 4094009357) (lf 4094009357)) (node (lf 1925325) (lf 900825489865179176) (lf 1925325) (lf 1925325)) (node (lf 139104396091597) (lf 1062952878165819452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 8855234388183685070992) (lf 7084252369413516525592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510272597) (lf 7084387492795500675124) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 7305604282303086018568) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569869) (lf 16107307075) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341787) (lf 6862900449926877265948) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424395685918) (lf 9150593984532266614870) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852565098911132447113276) (lf 9445525676248111906828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1859747) (lf 837768496066019380) (lf 1859747) (lf 1859747)) (node (lf 12953575599) (lf 1117024659453181980) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 990890333708189708) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904001) (lf 8560280126788628873242) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 9445723866517553774662) (lf 13355901063)) (node (lf 130304812884109) (lf 1035923581471342638) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 1117024660258488360) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 1062958375723958342) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 98966516727954) (lf 3309935) (lf 98966516727954) (lf 98966516727954)) (node (lf 12685090997) (lf 9297870665461944008728) (lf 12685090997) (lf 12685090997)) (node (lf 8255152219) (lf 1117024661063794740) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 7305757404690416893960) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832607389) (lf 756690508633669660) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 7084324429206577840156) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 9150621013826612281444) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104127525053) (lf 990868890010124300) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 1135012668542779456) (lf 1368103) (lf 1368103)) (node (lf 11806492703664571351088) (lf 9297969747952281223198) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1621361843598311524) (lf 806241100657721370) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482761497348356702400) (lf 891809488611885104) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110512261243017) (lf 3195211) (lf 1071978764487606352) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 1116998270368809024) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549241934) (lf 131954818514988) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107185) (lf 129749620490291) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 8486313005409049673752) (lf 1466535) (lf 1466535)) (node (lf 68725718605853) (lf 9150611983537613340730) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 1044909887320621064) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14966841503) (lf 810734803673841694) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187765) (lf 7084387479601361141788) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 806241099449761800) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887647) (lf 8781713105571002810380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 89464347826477860678582280) (lf 1144037459983581280) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15369674953) (lf 9150620975343705309214) (lf 15369674953) (lf 15369674953)) (node (lf 132506789159081) (lf 891811144321777712) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326221) (lf 8781641067768174051376) (lf 3326221) (lf 3326221)))) (node (node (node (lf 112711552868493) (lf 3195229) (lf 9445795937305731367006) (lf 112711552868493)) (node (lf 106114751783081) (lf 1135030261064368224) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810645) (lf 8486313017503677579310) (lf 1810645) (lf 1810645)) (node (lf 111830139851395718072385586) (lf 1112519965682810988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 94567664803884) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120705081) (lf 9150539907251877609496) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 1008923977697722454) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816747) (lf 7305604284502109274124) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953297041) (lf 1026913083346157608) (lf 12953297041) (lf 12953297041)) (node (lf 9298023808194401697964) (lf 8486466129995403804700) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676963) (lf 806229005090111500) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 8560136011600552755226) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8560118009301034123400) (lf 131951597060120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035941177416278150) (lf 9297942731852075089960) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16846266603) (lf 1153018270220443696) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 8781541995173441486908) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 1062952873400860732) (lf 155653)) (node (lf 7181033507) (lf 864776900026302492) (lf 7181033507) (lf 7181033507)) (node (lf 128106595147913) (lf 1080962877890134056) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930565189677) (lf 891816092325429308) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5301985311) (lf 3162463) (lf 5301985311) (lf 5301985311)) (node (lf 106114751766697) (lf 138554572406908) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376054855) (lf 9150422825756193669166) (lf 6376054855) (lf 6376054855)) (node (lf 2007219) (lf 6936606350433440595976) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426366930962) (lf 105562781081664) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622837) (lf 8486511163792654336024) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 131956697792612) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 8707556834106585333772) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15101075609) (lf 1008900883859898412) (lf 15101075609) (lf 15101075609)) (node (lf 4362592315) (lf 8486511165991677591580) (lf 4362592315) (lf 4362592315)) (node (lf 16443580645) (lf 1112485874379390988) (lf 16443580645) (lf 16443580645)) (node (lf 14167680482238421467232) (lf 8560181047596826542106) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 89070240874630) (lf 3424565) (lf 9445804925813288452156) (lf 89070240874630)) (node (lf 59926672416781) (lf 131952670801960) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 9298023796645367906344) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167084) (lf 1153024867290284083) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 1080949682676662296) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 1080966177230372916) (lf 8120885273) (lf 8120885273)) (node (lf 8389566517) (lf 8707556831907562078216) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 702645114081869848) (lf 12684861595) (lf 12684861595)) (node (lf 138001394393243) (lf 6641584557038233780252) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 1135039061855010902) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180221) (lf 8560136003903971360780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148121763) (lf 1008908580441292858) (lf 12148121763) (lf 12148121763)) (node (lf 17114325179) (lf 6862945487022662680606) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 1112511163147206668) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686273) (lf 9445777885523826507802) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 8707908146763358076998) (lf 9740061028098481635332)) (node (lf 3288719399) (lf 1008905282241953844) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1080959579623637036) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 120958292295760) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 2007221) (lf 9150341748868272947224) (lf 2007221) (lf 2007221)) (node (lf 14832853203) (lf 1008916280176803898) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 8707709954294892953608) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 864776894858919964) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 8264925057125391384604) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838175) (lf 9298276032309361573990) (lf 8657838175) (lf 8657838175)) (node (lf 9335178535360133824700) (lf 1152998479011381260) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 131955623551060) (lf 11745435815) (lf 11745435815)) (node (lf 12953559225) (lf 9150422816960100646942) (lf 12953559225) (lf 12953559225)) (node (lf 128108608659625) (lf 84667764465690) (lf 128108608659625) (lf 128108608659625)) (node (lf 3547567) (lf 8781541988576371720240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3178833) (lf 1071986461069115472) (lf 900812294652559497)) (node (lf 1450033) (lf 123158725263456) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1080981569856520236) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856689) (lf 135805658841168) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253527) (lf 3408255) (lf 1253527) (lf 1253527)) (node (lf 1368215) (lf 8412553050711841521688) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 1035937878343729216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056315) (lf 8707854069482969071624) (lf 2056315) (lf 2056315))) (node (node (lf 12953313437) (lf 1008893187278503966) (lf 12953313437) (lf 12953313437)) (node (lf 139100906021045) (lf 9297996768450533867548) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 1112497968739041288) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106334) (lf 792718202181648410) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104984289447) (lf 1144039659006836836) (lf 128104984289447) (lf 128104984289447)) (node (lf 15302557900) (lf 6641602578033813061672) (lf 15302557900) (lf 15302557900)) (node (lf 9150666052579047833768) (lf 135801497845808) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293455) (lf 9445732861622180626480) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3195179) (lf 8560280145480326545468) (lf 286727)) (node (lf 1342130966965370924) (lf 1035913685866692636) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876623) (lf 7084387486198430908456) (lf 876623) (lf 876623)) (node (lf 1639370194860933164) (lf 103362079621180) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 148439304618014) (lf 3342687) (lf 148439304618014) (lf 148439304618014)) (node (lf 132503030833297) (lf 1144052853481914492) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 1080987067548958766) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 8190984947447971807240) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 116557897359444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 9150611964845915668504) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 1135043458961997944) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 7305703363693911605260) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1008911880251736216) (lf 1116987274916986924) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 4228341807) (lf 9371954881531346681884) (lf 4228341807) (lf 4228341807)) (node (lf 1941733) (lf 1112492471449255948) (lf 1941733) (lf 1941733)) (node (lf 141304359002361) (lf 990876586591518746) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 1062958370958999622) (lf 4764803079)) (node (lf 15906250925) (lf 109962706681900) (lf 15906250925) (lf 15906250925)) (node (lf 1810637) (lf 1080987067146305576) (lf 1810637) (lf 1810637)) (node (lf 9298240007367613317292) (lf 108857020432435) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295441555) (lf 3195245) (lf 14295441555) (lf 14295441555)) (node (lf 1466531) (lf 6420178589958019465240) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1080969475765305396) (lf 8120967193) (lf 8120967193)) (node (lf 16712114405) (lf 7305703361494888349704) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345243) (lf 963853892469833752) (lf 14832345243) (lf 14832345243)) (node (lf 9224227824150620029082) (lf 8412471988117571960860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579599) (lf 1117024664016584800) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224719037) (lf 891789697402585100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369412777) (lf 1116994971498381370) (lf 15369412777) (lf 15369412777)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1062926485121556492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 846773492338098224) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052932) (lf 3162439) (lf 999920069864292432) (lf 1188972293469052932)) (node (lf 516143) (lf 109963646206010) (lf 516143) (lf 516143)) (node (lf 909391) (lf 7084387488397454164012) (lf 909391) (lf 909391)) (node (lf 9372026984762366017710) (lf 122057803939920) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 3449251) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 9297933715856727310360) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 8486457139288823463994) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 8117459179931387346952) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 1035913685531148316) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311925) (lf 7084360458003596869660) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 98415686901772) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747998) (lf 8781641047976964751372) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15503581351) (lf 1144031962425442390) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 8265105202209998159902) (lf 12953526449) (lf 12953526449)) (node (lf 136904835915945) (lf 990890334647713818) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227913) (lf 1044931877553176624) (lf 3227913) (lf 3227913)))) (node (node (node (lf 24740957888517) (lf 3293521) (lf 8707863122861712195676) (lf 24740957888517)) (node (lf 35737416605737) (lf 139651399680126) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 9150593961442522431532) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 1112518865097424988) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1515673) (lf 3309953) (lf 1515673) (lf 1515673)) (node (lf 1515577) (lf 963880281621315608) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 9150593972437638709312) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 8781650052977196253192) (lf 8389615675) (lf 8389615675))) (node (node (lf 15100797081) (lf 1116979578335592478) (lf 15100797081) (lf 15100797081)) (node (lf 106115557073053) (lf 1035937875927810076) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745951333) (lf 1112511162878771208) (lf 64328745951333) (lf 64328745951333)) (node (lf 9408965512754617893054) (lf 8707655920994969059354) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637815465) (lf 138554572243011) (lf 15637815465) (lf 15637815465)) (node (lf 12027736546106338197510) (lf 6641611585233067819048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742819) (lf 1112511165563125808) (lf 7315742819) (lf 7315742819)) (node (lf 3424537) (lf 9445795912016963928112) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 8560289152679581302844) (lf 548899)) (node (lf 4094042157) (lf 1144000076923781148) (lf 4094042157) (lf 4094042157)) (node (lf 1486246157188972610) (lf 9150422822457658785832) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639781) (lf 999902477677985843) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 6420169582758764707864) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108003719927611542) (lf 9298194936729743179822) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 9445363544462503018504) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 125353990381668) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 1117024659184746520) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 9150593983432754987092) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68726792364093) (lf 8560081960708442816524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 1026916381881040942) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 9298185919634883772444) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 1112497969007476748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969585) (lf 1071941381092147226) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 8560280150977884684358) (lf 10134560903)) (node (lf 12684992653) (lf 1116987275252531244) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 9298185926231953539112) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 990900775847247923) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295474329) (lf 3342701) (lf 14295474329) (lf 14295474329)) (node (lf 1387172460663054386) (lf 8412426949922274918424) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1549304248956256280) (lf 9150593965840568942644) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549845) (lf 8707655911099364409352) (lf 16980549845) (lf 16980549845))) (node (node (lf 1810589) (lf 1116976279800709144) (lf 1810589) (lf 1810589)) (node (lf 35738222026805) (lf 6420241642551826022428) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194654) (lf 9372063005305799114848) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527069) (lf 8707754992490189996044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125356406538402) (lf 131954281373760) (lf 125356406538402) (lf 125356406538402)) (node (lf 11806492703664705601592) (lf 8412526032412612132894) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731273498665) (lf 1071955127001006092) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171569856) (lf 8707709976285125509168) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110512261111943) (lf 3293511) (lf 1153042459476590672) (lf 110512261111943)) (node (lf 131403519221927) (lf 1135009370343440442) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783569094) (lf 900825490133614636) (lf 130856783569094) (lf 130856783569094)) (node (lf 9372022478413690945710) (lf 127555362160720) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 7896017195049270280216) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 1080987068354265146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032761) (lf 9445624753240890982408) (lf 8121032761) (lf 8121032761))) (node (node (lf 12819095707) (lf 1134992877333479452) (lf 12819095707) (lf 12819095707)) (node (lf 33538661785629) (lf 8486313007608072929308) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821471) (lf 1112466082901360648) (lf 17248821471) (lf 17248821471)) (node (lf 115457101795695841518534718) (lf 8781650055176219508748) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786663433) (lf 1117015862219309152) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 9150593953745941037086) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 846775148047990832) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 8191345257408394657840) (lf 3244301) (lf 3244301)))) (node (node (node (lf 147337511141389) (lf 3227993) (lf 9445795936206219739228) (lf 147337511141389)) (node (lf 1369129474381430828) (lf 1144031962760986710) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832804051) (lf 1144046258291195948) (lf 14832804051) (lf 14832804051)) (node (lf 958563) (lf 1062977062656868403) (lf 958563) (lf 958563))) (node (node (lf 32437673631771) (lf 85771571781660) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 1135017067461705752) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 1135039060378615872) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 9445795890026731372552) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537345169) (lf 810740296400142376) (lf 10537345169) (lf 10537345169)) (node (lf 139100905971869) (lf 9150539909450900865052) (lf 139100905971869) (lf 139100905971869)) (node (lf 1603345246266916965) (lf 1071955126732570632) (lf 1603345246266916965) (lf 1603345246266916965)) (node (lf 70927023841345) (lf 846761397710192666) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 128105521225897) (lf 1144052853146370172) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023044231) (lf 8412499016312405999656) (lf 127008023044231) (lf 127008023044231)) (node (lf 1007723) (lf 1112518862144634928) (lf 1007723) (lf 1007723)) (node (lf 3277083) (lf 8191246184813662093372) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 8707908141265799938108) (lf 1335431)) (node (lf 7315365933) (lf 1144001176435408926) (lf 7315365933) (lf 7315365933)) (node (lf 1679499) (lf 7822284270745919422504) (lf 1679499) (lf 1679499)) (node (lf 139104396091565) (lf 1062952874139287612) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10109185075051814371347) (lf 3359079) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8855301943827497287824) (lf 7895909108658213191704) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120885333) (lf 900822192135553076) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 693629114774667272) (lf 8389599349) (lf 8389599349))) (node (node (lf 1279072875734867994) (lf 136349106659448) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8254873627) (lf 8264852999531353325596) (lf 8254873627) (lf 8254873627)) (node (lf 105785658223678075989245982) (lf 9298167937122211463254) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224768237) (lf 7305757406889440149516) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15235080355) (lf 1026919680415924276) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 1135039057962696732) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 1112510063635562508) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751857) (lf 8707854079378573721626) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 8560289158177139441734) (lf 13356032135)) (node (lf 1062952877965025420) (lf 131953073455150) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 1135039058768003112) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 1062958371697426502) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 116558702772370) (lf 3482023) (lf 116558702772370) (lf 116558702772370)) (node (lf 1515701) (lf 6641584554839210524696) (lf 1515701) (lf 1515701)) (node (lf 6241869851) (lf 1135039059573309492) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 846751502105542664) (lf 991351) (lf 991351))) (node (node (lf 12684861581) (lf 783712106397941788) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504365) (lf 9150359765465805717532) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 1117024664285020260) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 999876089399083020) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154452519) (lf 1144019867797536832) (lf 3154452519) (lf 3154452519)) (node (lf 12953575613) (lf 7822257243650597011486) (lf 12953575613) (lf 12953575613)) (node (lf 1621353597059760168) (lf 846761396367941658) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3162371) (lf 8117459201921619902512) (lf 3162371) (lf 3162371)))) (node (node (node (lf 756688309946753158) (lf 3244363) (lf 1153043558988234832) (lf 756688309946753158)) (node (lf 130853696299174) (lf 1135012668878323776) (lf 130853696299174) (lf 130853696299174)) (node (lf 184724396580942) (lf 1117002670294368300) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363561) (lf 129754385449040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 9297969744653746339864) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 9150620990736868098106) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 1062924286098538504) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365592731) (lf 864777999202385950) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 900822190524940316) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181492323) (lf 1112485874110955528) (lf 7181492323) (lf 7181492323)) (node (lf 141304358887615) (lf 9445795892225754628108) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879653543) (lf 1035953267949748324) (lf 11879653543) (lf 11879653543)) (node (lf 15369674957) (lf 9298194927933650157598) (lf 15369674957) (lf 15369674957)) (node (lf 136904835670185) (lf 1112497971423395888) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162383) (lf 9445723854422925869104) (lf 3162383) (lf 3162383)))) (node (node (node (lf 774704907479523466) (lf 3244381) (lf 9445795942803289505896) (lf 774704907479523466)) (node (lf 97318524493969) (lf 1144037460319125600) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443482325) (lf 7822257252446690033710) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 1153051258992459884) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 95667176431662) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825541145) (lf 8265105198911463276568) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 131955758268502) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816731) (lf 693631313797922828) (lf 17114816731) (lf 17114816731))) (node (node (lf 15100780689) (lf 1116985074618228776) (lf 15100780689) (lf 15100780689)) (node (lf 9298023808194401697948) (lf 1080981568782778396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676963) (lf 1112473779751305228) (lf 15906676963) (lf 15906676963)) (node (lf 70926889590881) (lf 8707709964190497603610) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3959808045) (lf 756690508969213980) (lf 3959808045) (lf 3959808045)) (node (lf 1035945575462789254) (lf 6862999535715749363752) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943843) (lf 1153019922709741616) (lf 16040943843) (lf 16040943843)) (node (lf 3440925) (lf 9445624781828193304636) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 1071960072789819452) (lf 286725)) (node (lf 7181131823) (lf 954848892573876252) (lf 7181131823) (lf 7181131823)) (node (lf 15638012041) (lf 9150395800859894513704) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 1112497972228702268) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 148437157003270) (lf 3244383) (lf 148437157003270) (lf 148437157003270)) (node (lf 132503030833321) (lf 139654084034686) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376054807) (lf 131954818531374) (lf 6376054807) (lf 6376054807)) (node (lf 2056439) (lf 7305541231908302716936) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501148690) (lf 105562780491840) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526441) (lf 9150593950447406153752) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 131956832010342) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 8781343810401557757964) (lf 2072701) (lf 2072701))) (node (node (lf 15101075601) (lf 1026915282369413164) (lf 15101075601) (lf 15101075601)) (node (lf 4362592303) (lf 1080987066340999196) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 846753699786547212) (lf 16443580645) (lf 16443580645)) (node (lf 14167680482238421467200) (lf 8707755000186771390490) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 872488965) (lf 3506485) (lf 990900775847329862) (lf 872488965)) (node (lf 59927477723149) (lf 1134999474738790440) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 9371810772940340330536) (lf 1794187) (lf 1794187)) (node (lf 8855504637150434525356) (lf 1153024870713393212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 3178857) (lf 14161207443) (lf 14161207443)) (node (lf 417811) (lf 9150287705672744402968) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 9150422829054728552500) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 8781343808202534502408) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345243) (lf 711652313336627224) (lf 14832345243) (lf 14832345243)) (node (lf 138001528610971) (lf 6862945485923151052828) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862863) (lf 1080989269927690336) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067049149) (lf 8707709956493916209164) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15369347235) (lf 1026922978950807610) (lf 15369347235) (lf 15369347235)) (node (lf 12819226783) (lf 8264898036627138740254) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 1044912086343639052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224555201) (lf 8781713113267584204826) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188963496369373188) (lf 3440961) (lf 8781713137456840015942) (lf 1188963496369373188)) (node (lf 4228259887) (lf 131953476108340) (lf 4228259887) (lf 4228259887)) (node (lf 647239) (lf 6862999537914772619308) (lf 647239) (lf 647239)) (node (lf 140203907735727) (lf 120954265763920) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 3375481) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 7822194189957278826520) (lf 516153) (lf 516153)) (node (lf 16846135515) (lf 131954818629690) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 8781496930589865377800) (lf 2089207) (lf 2089207))) (node (node (lf 2080595991) (lf 963856091493089308) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860061) (lf 1080959578549895196) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 1135043461646352504) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872510601273245884) (lf 8191345237617185357836) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11342766215) (lf 1008923973604081750) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 1008916278297755678) (lf 12953559217) (lf 12953559217)) (node (lf 136905372803303) (lf 98416626106394) (lf 136905372803303) (lf 136905372803303)) (node (lf 3383707) (lf 9445624775231123537968) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 3211601) (lf 1153051255569743952) (lf 1155211)) (node (lf 26941189365801) (lf 16107765904) (lf 26941189365801) (lf 26941189365801)) (node (lf 102157552558725185994768402) (lf 8412724198492798189612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347121) (lf 140749501890640) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893321) (lf 3441023) (lf 10268893321) (lf 10268893321)) (node (lf 2023591) (lf 8486340027006813945880) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 131954818678848) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849851) (lf 8781641045777941495816) (lf 8523849851) (lf 8523849851))) (node (node (lf 15100797085) (lf 1026907585788018718) (lf 15100797085) (lf 15100797085)) (node (lf 139100906021037) (lf 7896071240443822080028) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 98415418146824) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9445881521099734106302) (lf 8117360110635189665818) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104447402121) (lf 131956831510630) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 6862963506918730334248) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 990890336124108848) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326223) (lf 8707908134668730171440) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3260715) (lf 8707854098070271393852) (lf 548871)) (node (lf 1342130966965354530) (lf 131951865495580) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745539) (lf 8264979106917989695528) (lf 745539) (lf 745539)) (node (lf 1639378441399517228) (lf 135802303152188) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1216014783430770694) (lf 3514795) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 106114751733905) (lf 5829873772398985314328) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976533143) (lf 8486529190285791756334) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 8559919828922833928200) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 117657408987222) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 9298185917435860516888) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 8265105231896812109908) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889492541) (lf 792710505600253964) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880251736208) (lf 837765197531136046) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4228341791) (lf 8486529180390187106332) (lf 4228341791) (lf 4228341791)) (node (lf 2007269) (lf 891789696731340812) (lf 2007269) (lf 2007269)) (node (lf 141304359002353) (lf 999883785980477466) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 188423) (lf 3424567) (lf 1071965570347958342) (lf 188423)) (node (lf 103915728511117) (lf 1008900884195442732) (lf 103915728511117) (lf 103915728511117)) (node (lf 1941709) (lf 9150593959243499175976) (lf 1941709) (lf 1941709)) (node (lf 1957999) (lf 108863664291910) (lf 1957999) (lf 1957999))) (node (node (lf 14295474323) (lf 3244397) (lf 14295474323) (lf 14295474323)) (node (lf 1466515) (lf 6641539518842936737816) (lf 1466515) (lf 1466515)) (node (lf 1549304248956272724) (lf 131954818580532) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712114389) (lf 792708306576998408) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186381) (lf 1008889888743620632) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486450842) (lf 1080956280014962716) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579551) (lf 1135039062526099552) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 8117459182130410602508) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369412781) (lf 1135009370007896122) (lf 15369412781) (lf 15369412781)) (node (lf 70922862567473) (lf 8264925058224903012382) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870067985174806694) (lf 1062947927746248716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 8117414165925346115632) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 92918464454791) (lf 3211591) (lf 1044956066809086032) (lf 92918464454791)) (node (lf 909359) (lf 1008908580776837178) (lf 909359) (lf 909359)) (node (lf 14966972615) (lf 900822191598682156) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 122053777408080) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671562903) (lf 3473785) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 6862972505321892069400) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 8265105217603160948794) (lf 14967070875) (lf 14967070875)) (node (lf 8121131113) (lf 8191246156226359771144) (lf 8121131113) (lf 8121131113))) (node (node (lf 6375858207) (lf 131951865454620) (lf 6375858207) (lf 6375858207)) (node (lf 35738221912093) (lf 7896017197248293535772) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838161) (lf 630578718045208584) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634747966) (lf 9445723834631716569100) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503515783) (lf 1026943869671735392) (lf 15503515783) (lf 15503515783)) (node (lf 17248559289) (lf 9150548917749667250206) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803301) (lf 1062947928685772826) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 1062946276331094064) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1206988891270258692) (lf 3342673) (lf 9445732885811436437596) (lf 1206988891270258692)) (node (lf 11215908654132681343016) (lf 131955623592020) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 981902380739747986) (lf 9371954890327439704108) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153054011731837104) (lf 1071977669606621276) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416393353) (lf 85771235647516) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 1008916277895102488) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 9298167925027583557696) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833403) (lf 9445732839631948070920) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953313425) (lf 1134993976845107230) (lf 12953313425) (lf 12953313425)) (node (lf 139101174472877) (lf 131954818383900) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418583777378) (lf 1044933528968298504) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 2105473) (lf 8781442897289941483546) (lf 2105473) (lf 2105473))) (node (node (lf 12416524425) (lf 1135043454868357240) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768159698950) (lf 6862972514117985091624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893035) (lf 1044933531652653104) (lf 893035) (lf 893035)) (node (lf 3490073) (lf 9445804919216218685488) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 8707863105269526151228) (lf 9518817198302440767492)) (node (lf 3288702989) (lf 963857191340261406) (lf 3288702989) (lf 3288702989)) (node (lf 1695949) (lf 9297996775047603634216) (lf 1695949) (lf 1695949)) (node (lf 139104396091621) (lf 999902479355985980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11879456905) (lf 3424613) (lf 11879456905) (lf 11879456905)) (node (lf 7084346957107568115856) (lf 6641530511643681980440) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1108007568553853078) (lf 1117024660661141550) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 6493947543058389352456) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069837) (lf 126453502009446) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228358203) (lf 1135039057694261272) (lf 4228358203) (lf 4228358203)) (node (lf 105784551419033653416149022) (lf 1117024663211278420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 8707655913298387664908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 319523) (lf 131953072824366) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 9150620974244193681436) (lf 8523341855) (lf 8523341855)) (node (lf 108203214755541699262988326) (lf 98415686582284) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969537) (lf 1153006175592775706) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 8707854103567829532742) (lf 11208302727)) (node (lf 15906349229) (lf 1008901983707070510) (lf 15906349229) (lf 15906349229)) (node (lf 15906480269) (lf 1080990365681238056) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 990900777659367494) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14295670937) (lf 3162479) (lf 14295670937) (lf 14295670937)) (node (lf 1387172460931489842) (lf 8486213926217247342616) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1794139) (lf 9298167918430513791028) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 8781442887394336833544) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 711654512359882780) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026797) (lf 6641602571436743295004) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161129118) (lf 9372081019704308629600) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527037) (lf 8781541968785162420236) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125356406571170) (lf 131954280783936) (lf 125356406571170) (lf 125356406571170)) (node (lf 11806492703664705601584) (lf 8486313008707584557086) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 66527500754985) (lf 1112519959240359948) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506746634698944) (lf 8781496952580097933360) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 1044957166320730192) (lf 110511187435657)) (node (lf 131404458762415) (lf 1008911879311720512) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 8265006130714777223212) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107241) (lf 127551335628880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 8264952076524132401176) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 9150593969139103825978) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 990866690986868744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966579355) (lf 1144000076588236828) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810909) (lf 9150395794262824747036) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821469) (lf 806229004821676040) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985967) (lf 9445732841830971326476) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57727649128457) (lf 1135030260728823904) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 9298167906335885885470) (lf 680003) (lf 680003)) (node (lf 136905372803273) (lf 846773494955343920) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260685) (lf 8560280138883256778800) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1206988891270258692) (lf 3277145) (lf 8707908159957497610334) (lf 1206988891270258692)) (node (lf 1369129474381414440) (lf 131956428898400) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1745107) (lf 6862999539014284247086) (lf 1745107) (lf 1745107)) (node (lf 1007715) (lf 1062977067421630568) (lf 1007715) (lf 1007715))) (node (node (lf 50029859676187) (lf 86871083409438) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362543145) (lf 7896161310237346398232) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 1144046259633373248) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 6493947545257412608012) (lf 16980599003) (lf 16980599003))) (node (node (lf 12953297049) (lf 837761894164414504) (lf 12953297049) (lf 12953297049)) (node (lf 139100905906333) (lf 8265105201110486532124) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241507) (lf 1112519958971924488) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808609) (lf 8117414153830718210074) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 128104984289417) (lf 109961364504600) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575865450695) (lf 8486285992607378423848) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040960235) (lf 1071955129416925232) (lf 16040960235) (lf 16040960235)) (node (lf 3293467) (lf 8560181066288524214332) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204363) (lf 3326257) (lf 9445777904215524180028) (lf 1204363)) (node (lf 7315234829) (lf 774711504548495400) (lf 7315234829) (lf 7315234829)) (node (lf 1794255) (lf 8265006128515753967656) (lf 1794255) (lf 1794255)) (node (lf 132507057627309) (lf 1112518862949941308) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237139) (lf 3408231) (lf 1237139) (lf 1237139)) (node (lf 8855301943827363070096) (lf 8264843990133075312664) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5839167513) (lf 7822257255745224917044) (lf 5839167513) (lf 5839167513)) (node (lf 8121131061) (lf 8117261021547782684680) (lf 8121131061) (lf 8121131061))) (node (node (lf 1279072875734867980) (lf 138548129915004) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 94905178124558541550665754) (lf 8412426952121298173980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 1080989269256601686) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768221) (lf 846753701128798220) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11611218083) (lf 131953475477556) (lf 11611218083) (lf 11611218083)) (node (lf 17114341567) (lf 9298275991627431346204) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 999876089398845452) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751841) (lf 8781641055673546145818) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 891803995751907463) (lf 3178813) (lf 8707863110767084290118) (lf 891803995751907463)) (node (lf 1433647) (lf 1116988374764159022) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9298275998224501112872) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 1112518863621029958) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313385106) (lf 3391859) (lf 116560313385106) (lf 116560313385106)) (node (lf 1548469) (lf 6862945483724127797272) (lf 1548469) (lf 1548469)) (node (lf 8255168603) (lf 9298276004821570879540) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 8117414143935113560072) (lf 1040503) (lf 1040503))) (node (node (lf 14832345229) (lf 810733704162213916) (lf 14832345229) (lf 14832345229)) (node (lf 33539064504349) (lf 6641611578635998052380) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338141) (lf 1135039062794535012) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131196) (lf 1044912086343876620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912548903) (lf 125357748478052) (lf 6912548903) (lf 6912548903)) (node (lf 12953575601) (lf 8264979101420431556638) (lf 12953575601) (lf 12953575601)) (node (lf 1621361843598295080) (lf 846775146571595802) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3195139) (lf 8191246178216592326704) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900803498022609030) (lf 3260747) (lf 1062977062656868432) (lf 900803498022609030)) (node (lf 130854635831471) (lf 1144019868133081152) (lf 130854635831471) (lf 130854635831471)) (node (lf 184724396580942) (lf 1135017068803883052) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192074417) (lf 129750358917200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910025) (lf 3539325) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 900822190256504856) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 1117024661466447930) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 1071931485487497224) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581552459926) (lf 109961767116830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472891) (lf 8264979100320919928860) (lf 139101174472891) (lf 139101174472891)) (node (lf 106993846205060452603936802) (lf 846775145363636232) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304358756543) (lf 9445804899425009385484) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11342766217) (lf 131956697292900) (lf 11342766217) (lf 11342766217)) (node (lf 14228750536) (lf 1117024659587399710) (lf 14228750536) (lf 14228750536)) (node (lf 9150666052579048063144) (lf 96762392371248) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211535) (lf 8560289146082511536176) (lf 3211535) (lf 3211535)))) (node (node (node (lf 918820095555379338) (lf 3277149) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 106114751783057) (lf 131956697333860) (lf 106114751783057) (lf 106114751783057)) (node (lf 2007253) (lf 8264979110216524578862) (lf 2007253) (lf 2007253)) (node (lf 2056437) (lf 1153057310131617900) (lf 2056437) (lf 2056437))) (node (node (lf 10404224882845128286226) (lf 95667175841838) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639529) (lf 1080981568514342936) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 1117010368754810966) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816699) (lf 8117261023746805940236) (lf 17114816699) (lf 17114816699))) (node (node (lf 15101075613) (lf 1134999473396146216) (lf 15101075613) (lf 15101075613)) (node (lf 9298023808194401632412) (lf 9150548916650155622428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876195) (lf 792710503654096908) (lf 1876195) (lf 1876195)) (node (lf 70926889590849) (lf 8781496940485470027802) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 7181033517) (lf 783712106733486108) (lf 7181033517) (lf 7181033517)) (node (lf 1035945575865442438) (lf 7084360464600666636328) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846282987) (lf 1153018270221000752) (lf 16846282987) (lf 16846282987)) (node (lf 3490077) (lf 990895278289190972) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3424553) (lf 1153024867290447932) (lf 548869)) (node (lf 1342104577880981538) (lf 1008892088102420508) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127556839325832) (lf 9297969753449839362088) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 103359462211635) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 148439304486918) (lf 3277151) (lf 148439304486918) (lf 148439304486918)) (node (lf 106114751766673) (lf 1135043455203901560) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839052823) (lf 1080981569990737966) (lf 5839052823) (lf 5839052823)) (node (lf 2023651) (lf 630578719991365640) (lf 2023651) (lf 2023651))) (node (node (lf 6862900449933387776138) (lf 13422952587) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 9298167903037351002136) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 136355549610104) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019293) (lf 9445426597056309575692) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 864778000343957648) (lf 131952939196460) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 4362592287) (lf 9150593952646429409308) (lf 4362592287) (lf 4362592287)) (node (lf 1908965) (lf 846775145632071692) (lf 1908965) (lf 1908965)) (node (lf 14167680482238421270592) (lf 8781541976481743814682) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1105927) (lf 3522869) (lf 999907975236288582) (lf 1105927)) (node (lf 12685025453) (lf 783720902826508332) (lf 12685025453) (lf 12685025453)) (node (lf 1925259) (lf 131954818482216) (lf 1925259) (lf 1925259)) (node (lf 9298240007368015970476) (lf 1153024867290767420) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 9297861658262689251352) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 9297996781644673400884) (lf 6510256153) (lf 6510256153)) (node (lf 7852433461) (lf 9445426594857286320136) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537361549) (lf 774702708119928856) (lf 10537361549) (lf 10537361549)) (node (lf 855787295844221082) (lf 7084306414808068325404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612375) (lf 9298185957018279116896) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719085) (lf 8781496932788888633356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12148121769) (lf 131953878720570) (lf 12148121769) (lf 12148121769)) (node (lf 17114325167) (lf 9150341752166807830558) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 1044933529236733964) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250849) (lf 9445795899922336022554) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972292462395396) (lf 3522881) (lf 9445795924111591833670) (lf 1188972292462395396)) (node (lf 7449485359) (lf 1135006071808557108) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 7084360466799689891884) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 135804450734160) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5838675991) (lf 3408249) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 1080958478769815576) (lf 466967) (lf 466967)) (node (lf 14832853147) (lf 1117002671233892410) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 9445579717244617195528) (lf 2023655) (lf 2023655))) (node (node (lf 4228112411) (lf 1008892087766876188) (lf 4228112411) (lf 4228112411)) (node (lf 35738221977645) (lf 9150368772665060474908) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 1144050660901109880) (lf 6510321745) (lf 6510321745)) (node (lf 2089087) (lf 8560280119092047478796) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 1026938372113596502) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 131954818400286) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789404841) (lf 84670381948954) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 990888681219424304) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1269899) (lf 3244369) (lf 1153052355081388112) (lf 1269899)) (node (lf 35737416622125) (lf 136352864796792) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 8486511174787770613804) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 140754065293392) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893321) (lf 3506559) (lf 10268893321) (lf 10268893321)) (node (lf 2023575) (lf 9150422813661565763608) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 1080981571198697536) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615723) (lf 9445723832432693313544) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671562897) (lf 131951999672350) (lf 10671562897) (lf 10671562897)) (node (lf 106115557138605) (lf 9150449837458353291292) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 135798813491208) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 8191147086930162090010) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416589993) (lf 136355549110392) (lf 12416589993) (lf 12416589993)) (node (lf 12027736550504854511682) (lf 7084324435803647606824) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 1112510066051481648) (lf 1925227) (lf 1925227)) (node (lf 3358995) (lf 9445777897618454413360) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 8781641074365243818044) (lf 286739)) (node (lf 1342130966965370914) (lf 1116978479159509020) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876611) (lf 8486340035802906968104) (lf 876611) (lf 876611)) (node (lf 13429788191944845590572) (lf 990895284127760444) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940489) (lf 3195235) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607913) (lf 6198808653873847435288) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568553951430) (lf 1080990366083891246) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 8707493781512778776584) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 123154967126112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 9150620972045170425880) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 1080981572540874836) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889361469) (lf 8117360102938608271372) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1008911880251703440) (lf 864786795295408174) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8523341883) (lf 1080989265364287516) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 891811141905858572) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 1044919782925271066) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 319495) (lf 3473719) (lf 1153030364848586822) (lf 319495)) (node (lf 130304812916909) (lf 1035922481959714860) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679501) (lf 9298167911833444024360) (lf 1679501) (lf 1679501)) (node (lf 61030076833839) (lf 108859637760070) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295670931) (lf 3260781) (lf 14295670931) (lf 14295670931)) (node (lf 1387141674337476658) (lf 6862900447727854010392) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1549304248285167640) (lf 1080981570393391156) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16712114357) (lf 8117360100739585015816) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286285) (lf 1026904287253135384) (lf 1286285) (lf 1286285)) (node (lf 1126004372998078618) (lf 9150341751067296202780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194702) (lf 1144046261780856928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653501) (lf 8191246158425383026700) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 98967590600866) (lf 1008911878976176192) (lf 98967590600866) (lf 98967590600866)) (node (lf 11806208975238779568176) (lf 6862999530218191224862) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908841) (lf 1062926485860220940) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 8191201142220318539824) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 110510650499207) (lf 3227975) (lf 1062970465587003472) (lf 110510650499207)) (node (lf 7449468967) (lf 131953878761530) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1080966176693501996) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 135804584968272) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429659287) (lf 3539321) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 9297942723055982067736) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 8412724206189379584058) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 8707754990291166740488) (lf 8658034793) (lf 8658034793))) (node (node (lf 10551960982613777399830) (lf 131951864864796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311917) (lf 8264952078723155656732) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490653) (lf 806221308240166920) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 8560289126291302236172) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8486285992611741450374) (lf 131956428857440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559281) (lf 8412724190796216795166) (lf 17248559281) (lf 17248559281)) (node (lf 132506789388489) (lf 1112518860668239898) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178765) (lf 1071953475720052784) (lf 3178765) (lf 3178765)))) (node (node (node (lf 147336437276676) (lf 3162451) (lf 8707908158857985982556) (lf 147336437276676)) (node (lf 11215908654132681343016) (lf 1008923973939626070) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 1117024660526923820) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804336) (lf 1062971569863491678) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12416393353) (lf 136348770959427) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 131954818351128) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766869) (lf 9371954901322555981888) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255266875) (lf 8707908112678497615880) (lf 8255266875) (lf 8255266875))) (node (node (lf 15100797073) (lf 1144001176099864606) (lf 15100797073) (lf 15100797073)) (node (lf 103915996946589) (lf 8265096193911231774748) (lf 103915996946589) (lf 103915996946589)) (node (lf 1603340847951945826) (lf 1062947927477813256) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 70927023841401) (lf 9445525683944693301274) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15637749897) (lf 1135043453861691459) (lf 15637749897) (lf 15637749897)) (node (lf 127008023060679) (lf 7084333443002902364200) (lf 127008023060679) (lf 127008023060679)) (node (lf 909419) (lf 1112516663121346608) (lf 909419) (lf 909419)) (node (lf 3162395) (lf 891816085681651772) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 8781650081564498575420) (lf 1138823)) (node (lf 7315267629) (lf 1008893187614048286) (lf 7315267629) (lf 7315267629)) (node (lf 1794253) (lf 9371783751342576058408) (lf 1794253) (lf 1794253)) (node (lf 132507057823917) (lf 1062952873400696883) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96766755176584) (lf 3457381) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855301943827497320616) (lf 6862891440528599253016) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076798001593970114710) (lf 1135039059170656302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 6936669400828223897608) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 16107307147) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124059) (lf 6641539521041959993372) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664121374) (lf 1080987070233313366) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 8781442889593360089100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 1116988374428614702) (lf 1368227) (lf 1368227)) (node (lf 12953575611) (lf 9298194926834138529820) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118569510) (lf 135799081926668) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358904033) (lf 8191345245313766752282) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 8781641079862801956934) (lf 13355786375)) (node (lf 15906218125) (lf 1026916382216585262) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 9150620980841263448104) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 1062958370958917683) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295670941) (lf 3285391) (lf 14295670941) (lf 14295670941)) (node (lf 12685090997) (lf 9150296712871999160344) (lf 12685090997) (lf 12685090997)) (node (lf 6376104027) (lf 9150620987438333214772) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 9445525674049088651272) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 711654507528044572) (lf 14832345229) (lf 14832345229)) (node (lf 35738222026781) (lf 6862963500321660567580) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918370892693662) (lf 1080990369707769956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664395965) (lf 9445624755439914237964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125356406571176) (lf 1116998270033264704) (lf 125356406571176) (lf 125356406571176)) (node (lf 11806492703664705568816) (lf 9150395795362336374814) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500738601) (lf 1153019920293822476) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770504547611443392) (lf 9445579739234849751088) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110512261177481) (lf 3162443) (lf 1062971565098647632) (lf 110512261177481)) (node (lf 104465417232550) (lf 131954281414720) (lf 104465417232550) (lf 104465417232550)) (node (lf 184724396580942) (lf 9150449846254446313516) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 135805256138832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 8412526029114077249560) (lf 1564851) (lf 1564851)) (node (lf 53332555816989) (lf 9298167921729048674362) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185273) (lf 999873890375827464) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579351) (lf 783713201077731358) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899919622172) (lf 9297969746852769595420) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140752589668572) (lf 1112473779482869768) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985951) (lf 8707908114877520871436) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10920940896786848227366) (lf 1135030259721961539) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 811075) (lf 9150611968144450551838) (lf 811075) (lf 811075)) (node (lf 136905372803241) (lf 1112492473865175088) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 8707854091473201627184) (lf 3293453) (lf 3293453)))) (node (node (node (lf 95118293082253) (lf 3178845) (lf 8781713150650979549278) (lf 95118293082253)) (node (lf 97318524526737) (lf 1117015862554853472) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443482325) (lf 8264952088618760306734) (lf 16443482325) (lf 16443482325)) (node (lf 1007667) (lf 1062977063395098728) (lf 1007667) (lf 1007667))) (node (node (lf 50029725442067) (lf 92368641548328) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362543129) (lf 8265096191712208519192) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 9298276011418640646208) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980598971) (lf 6936669403027247153164) (lf 16980598971) (lf 16980598971))) (node (node (lf 15100780697) (lf 864783491928686632) (lf 15100780697) (lf 15100780697)) (node (lf 7084401006900703232156) (lf 8412679153700431380508) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15638241507) (lf 693631311851765772) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808577) (lf 8191201130125690634266) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 128105521160329) (lf 1008889889079164952) (lf 128105521160329) (lf 128105521160329)) (node (lf 963883583378350214) (lf 9150368779262130241576) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906726115) (lf 1112519961656279088) (lf 15906726115) (lf 15906726115)) (node (lf 3326235) (lf 8707755018878469062716) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335435) (lf 3375413) (lf 8781713131959281877052) (lf 1335435)) (node (lf 33538393350157) (lf 783718703803252776) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 1080969474959999016) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 1071960077420576828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269907) (lf 3424615) (lf 1269907) (lf 1269907)) (node (lf 434227) (lf 8412417942723020161048) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 8264979113515059462196) (lf 8120967255) (lf 8120967255)) (node (lf 8389566565) (lf 8191047997842755108872) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286299) (lf 138548129792067) (lf 1286299) (lf 1286299)) (node (lf 105016045559963) (lf 9150296715071022415900) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 1080990368768245846) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768189) (lf 8117414146134136815628) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12148088995) (lf 864793392365174842) (lf 12148088995) (lf 12148088995)) (node (lf 12819325103) (lf 9372062967922403770396) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 999897532962947084) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751809) (lf 9445723842328297963546) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8781650087062056714310) (lf 1122313)) (node (lf 401455) (lf 837768496401563700) (lf 401455) (lf 401455)) (node (lf 663631) (lf 9372062974519473537064) (lf 663631) (lf 663631)) (node (lf 140203907735783) (lf 1112519963132674118) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116560313417874) (lf 3473779) (lf 116560313417874) (lf 116560313417874)) (node (lf 16443220149) (lf 8264898033328603856920) (lf 16443220149) (lf 16443220149)) (node (lf 6376087579) (lf 8265006138411358617658) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8191201120230085984264) (lf 974951) (lf 974951))) (node (node (lf 14832607389) (lf 837755301926486044) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860085) (lf 6862972507520915324956) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 1117024664419237990) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345000124) (lf 1062926485121794060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912598055) (lf 16107765827) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 8412553054010376405022) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789404901) (lf 846761400327438362) (lf 132506789404901) (lf 132506789404901)) (node (lf 3318163) (lf 8560181059691454447664) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294115631238) (lf 3293515) (lf 1071984262045827152) (lf 900812294115631238)) (node (lf 1071961176731410598) (lf 116561655496788) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549364817) (lf 1080980470344876076) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363505) (lf 135805524607056) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410057) (lf 3359103) (lf 3825410057) (lf 3825410057)) (node (lf 1564823) (lf 7896044216647034552344) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 1135039059975962682) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531563521933496) (lf 1152996279988125704) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671595673) (lf 954849991749959710) (lf 10671595673) (lf 10671595673)) (node (lf 103916399665325) (lf 1080966175619760156) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 1112492471180820488) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824415) (lf 6936768489915630878746) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15637749927) (lf 1117018061242564708) (lf 15637749927) (lf 15637749927)) (node (lf 15302492360) (lf 9298275992726942973982) (lf 15302492360) (lf 15302492360)) (node (lf 8855486620552901755048) (lf 98418102501424) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244303) (lf 8707863098672456384560) (lf 3244303) (lf 3244303)))) (node (node (node (lf 918828891648401546) (lf 3293533) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132504104607919) (lf 131956831551590) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 8412553062806469427246) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 5682227753418909384712) (lf 2007267) (lf 2007267))) (node (node (lf 10404368998033204142098) (lf 98965711314996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639513) (lf 9150548914451132366872) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 131956429357152) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846250171) (lf 8191048000041778364428) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953264273) (lf 783720902490964012) (lf 12953264273) (lf 12953264273)) (node (lf 9298023808193998979228) (lf 9371909845535072895004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906709733) (lf 806241099718197260) (lf 15906709733) (lf 15906709733)) (node (lf 70926889394241) (lf 9445579727140221845530) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 7181017123) (lf 810733704497758236) (lf 7181017123) (lf 7181017123)) (node (lf 15638012103) (lf 8264952085320225423400) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1153057306105086000) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 999902477678149692) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p35560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19478c801d022204547ed816b0ea311e405d474ba15222a20a3c0671ede05247f18145028e37f40328f191bf21d2c2a88fdb022a23cc0bb817d11e2240c17b83b7108a210446588e1105a237c16581b9049223ec12d82570c5a0e9c3a889208e97019c7b781491fc6050c21284210e9614d44138901062e04c47db490780da258c4838065012e37fc02a8fd1124a151c25584a1094e3f6c4b5896112be1ab436e84730db20b4c201849292bb019404b490d8a8e3f42483c95d00db01b43a5815f120d242e84887ce920f01b46ff890f11e212ac25084a71236243448580d508ce1ab424986d907fe241a4c1c5db21a9251625588f0924f03543f7474b8e9623ca3f7c46709251d2e0338f6f00ca3c64212841b022a1d2a036c0671ede019478c8dff003a01b43f78111022604547db8fdb0e721cdc0b380b91fd60dc415c821d0dba260c4c584ab124d1fbe0a18dfd1bf205b40b081671246250417b87ef11a61f748aa8087011600bc01690f091db109420d8c6c8fdf019c7b780651e32109420d87d10fe201bc00180ff09761d2e6368fda8a13213c46187de80db05848a787ef1bfa25544a986e5128a0354284850300da112c3a588df11c221040b681671282248c1c482f7076d01b68a787ef12aa251406a85090a06019c7b7841b084a13f47ed84bb00ca3c644a986e511da050c6fe8dfb00da104c2f7874b11be23844209151127e04041d087f3064e22dc198816d0fc225040458385076945468a788ed00ca3c6420d842509fa3f6c0338f6f097601b42098313040a454c84b808a8a13019c7b7841b084a13f47ed84bb00ca3c648a7894711da050c7f1815d0a120e841d2806d127e45441028412928b251c4aa8425084214bc4a285051fc5453e0338f6f00ca3c64212841b0222453a3f7c7ef22ab10fc7e847ef8286019478c87ef11a21f3c8aa800700dd1fbe0338f6f084a106c3ed87ef010e002407f80fd09760c5c7ed8fb7027213f28aac0651e32019c7b7814300da209c0b0915280db215c42c885d11a2234c45b87cf0fba1fcc04580870002002403681fb01f9454e0338f6f00ca3c64212841b09fa3f6c08a84bb00e624fc1008412a2a3019c7b780651e32109420d893b229f13f408a8fdaa29b220c4688862a29708748a4c445006201cc84b8086908f211c42488dca28f019402b8096a28b232c411514391c220d28a0c3a504ad0d8e033836321f544fe481891b0eee248289ec1c70b51445688a82b0a2770e6489d510d8d860c34886513b838609e412b50db85420e3407986bb05fe031486d5139874e19324e7c9cf13ce1e044d946158d62185289bc305073a0a3c1e850a383ae0b2c8518804a1b7053c16590db0ffd44be4a3877b12a5209e1d1912e8f871f0c41342b1853e0ac289ac6c50de21d8a899c8e1118944c648e877d120544be03382a90dfa0cba896c065051208ec00f911ea25742941585129908a232646588c8a24f007c00b863f0c8a073a892c01d0de21cfc35986b50179448e2e78670a243191412d511980ce0aa488c511f8c2e06ca30ac6150e79275641088c6935f447c4ea877d135d447e3bd8781137144261d49108a23b1ad439f511b8f86211a88cc397064d442603380d52211228645d88a0a22f1b0c35783030db5445641087e8a227157c2d451119086208646c8820a21f1bf43b34829a14a0aca3e2c7c510520b2a403c8451196201a44dc8e11135443635486daa2171bc434b47ed90820eba3e0c7c10fd94426296815ca20f0aa436286fd0d2d4416032801f036606c41b8823a93e30af40d949ed93da27c43b989b6a2071dfc4f64ac9843a09762f6860c84b7096c16e825c958b2b242528ac4a203065c0e750ff898e04223a2c15302a2043415483290d0a0ba23a0c7450cfa1d0287ecb2717fa0cf460550fb85521bdc19650f98d92033c2338490a1ef1b0c3558af8a1eb0aa419350ed8d8643b2879c6b30e8543c61c283b70596428c4204afb8d862bea877c6c70392158c2d350ed861a1ab436f50eb99e235143b98d4698db04cc23c84f898ab31543bb8c6c86170c2c0fc50e9825e01f2453c0b300fb019403e47bf8f7e229a873c065046e10d403f50e5860a07e4871c2dd07a1438621990df827a01f286ec3090dc1436e465882ca1b31b0c86a50d780ca10bc03f50d5861a1b82869c22900fd2bfe0e385aa95f30c3436f4af795ee2be457f84991609434618786e095f70c3c36f4af795ea2bec24d8af695eb127c2528af4a19f072c2af85a6a19b1aac36c50cb80e2432613890c78fa2234c40a50c591a22022861c1d504e143063ea887d916e21f285fc4690d2d203e3df880ea17b03a405c50bb89921a5a405c8d3101542e601890b7848e022285ac089211b423440550b3899a10a2858c02b008d42be2f78241041142b635486dca157236445e50a991a2212a853c5ed0c154296165881f2147238441450a183d2017a84fc01b213b166c1fc509b8062022284cc40b0411425e3e7909591a21f6a849c0e705d1424646887eea11f1fc4846c8d30fb90b2645888890fad0b1e16382c9076502a60548022a117114432850898d8e071c174432b87461bf419550878342008a842c42f07bd34fe69f85b31871420e0e385a683e7033c24841e383e6078c174508185da0ccc1d8507f8ab2164a83ec19d0045) (ReplayFast.packedGroup 6 0xdc20083f8a2b3095c329514f83960962892c9b900e1443e1138294a2131c4c112811921971834164c2c900e541b6458887e93e70f041e682e893db106c4ddc2ad0556008a4dcc2c90c1926be2a38f44935b00940ea90ca933f166c1ff83f8932f222440d496d90da220422b840909c525ae4b5896d0a82151c836496d92d6414c29e905a92d7150c2a685492095259e0fb80ed00c1256e215847907b925660de907e916322244584947885e020229bc537083a14ca486c6430c7a10a2411c0d309211d9e36283a3221d0c9e362876685830d9437b873c82e3027c011416985520c9a0b3c01d022205c40b382b901d602e20b3c1670582208c4a3896b02d21e9c4b3416982d2059c08880651219251e1608167128e04440b48065132e24360c5818d01d2025a411c2c102ce251c0b486cb12b2208c4ad80f3132e24344cf49598582059c4a3816912da03cc4cb89ad121b209c3d9482385821db40b8833105f20ee442288cb10461b2c0b3894702d21a6c158890d104e1ecc4cb82bd12b1265e2a98555132e04540a48fd2932f01944c8c1491e2124360b8811102d224fa160c167128e05a403682c1229e03cc36e8827133e26b43be89aa8dbb27b448689b90ede26ea160c1710222007436186dd05821ab405f490d8eee1df44f9416782e205a40888167057a019c00e837b01720e84071815c82cf05c4088816900ce05640b386830cfa0b04197837a82cf251c892815702b205a44d7816702de456426d806d0f721ecc89091090eb201944868997022a3c3478b8547049a26424cbcfd9049a265c2558990a2b3007408880b9054e1b0c17486dd0d8605a436f8065012e007c00b81e500c217542e487b5039e1d6412d49af80ca44940a1811102d226bc36186dd0aa6064406d80e9123a243c26e8f0f1d5e3f1c0148025087e455e0439155808a440e3ed88d10f8d26be892814302d226bc881806d22a3454426d510380ca05a42a987b90f6644843ac91031e2d26be4a38169022a26bc03685530f721ecc89087591fb2440e12688fa935f05a48aa84db89b626bc88189d2a2ab05a48a851258222109420d84fd0aa2106c212811109fe11ec27e814302d2019c2aa816f00da45540ae82e1075244928aac06d02d20b9c36e9150a2a70b4c167815ca2a3453c0b79131a262246a8a7c95b12da1df44b550d58aa213f24a3c11102e205a44a390d506fe019c00e80b901d23a5401480db042201948978ef4a26700a4897c0710fa2234c3e48044a24b1b7489f50d5857a05c2856c43f12bf01c44aac7d9107e21b422c486190c2104a4a3c06500ce3bd400e80251d2a0af485e493f857a0dea0b8c111084a106c0b8893f08f213fa4a2c071120f115c47ac7d9107e21b20b8c41b084a0444032894509fe13f40b4801d0aa215540368171120e375c7d7814908f644c447a891b02d61b7418180b8920f05a40338065022635fc78883170292241c1a8896d064e26b2483c06712b6267c193c3a1064d05c603289450836044421284fd0aa205a40b7817102263c440a4895b06a225b20b8c41b084a13f40c0816f0aaa01b42a884ff02d200746eb8faf029202e423d895b12da1df44b583030db905a6212841b00ca05a40c2817909fa05c4483893f128b251408b81151e11251678781131f5924fe03380651289241e0b8911902d205b40bf8179030a251c491893f120e01b44aa8795095625424aac935128e109403384210a6a25542858faf062e3d9a483c9530eda26dc483830911ef0e741e848358d861b720b8c16902f205fc47b4169923a05a40be818311ee05c23fcc83511c21fe408d48f7803a0af405c4169923a23dc03684250836019c00e890f1bf21dc41848921122e209c1ce912112020f4447d90ad09fa23cc26e8f6503f6257c47c816906ce02e2856c36b03f623e24c1c6c3130537f646187ca9bf3246c3bd890e936f44bc4a846e18d860c242ea86e093431b0c37049459ebe3bd408c8f6491ef0f2488c84270836019448e890102e226840b188f5136e0cfc1a188ff11f208ec0d686210f52246c4a288f6936f23d41e48171084a019c2108f5f128a052448d8faf0f2a14d24d0c90f123a109420d84fd11e613741a28fac928b0f240b8890f2232240407988f302ea251247bc91d084e106c03380651ebe0cfc1a188ff11f208ec0d381ad11ee188448986610b6e3da20b8d1191202019c0be817111e623d41a280f31ebd266612b81cb0c91257e47a88fb120203cc0fd88f306d623e246fd13311bd25063ee893391a622aa496c6c3215924ae88882b0921b24b4486892a924b0c3c856490d893e24ca483c9470ee22552186c5d706190c7615080f3063923c6150831c91db21043f5c8e111bd136e4d789b6861b1b0c18686da828f12fc0a480fe80db1fac47687eb00ce3dbc0328f191fb60454036890d128d01b67ed87eb00da108421280671ede23c40a48fe30a6a209c0a3817302f204c47db9125062e26b44d1899f09b60d2c4d080b7133123c63f58907028d1fae0a3801d0fd63f6c478811103021d42478c0671ede1fac7ed88f1028e05bc0bd893491e305242a88fe28fd7051c0338f6f00ca3c6408a816f030206140bd8923128224d406282f7070e0edc42288cb012e1fac01f80e0828f051c47a806d11e2059447948f1828e23d403680671ede)) (q (ReplayFast.packedGroup 6 0x3dcc8018ebb004a0f2c088922b00521f3c3e888d111a61f6c25880870aa2483291bc6cf150148d60a180870a661f721e5c13324620f2a919c1f103c2054c0a882e8a4630254917c037245b03a48bec1e900b50f2e1e58f7300ce3aec014802500de1f3c46887db010e050c8be43cb9d7600a4012806f0f9e23443ed8087028605247ff84c10aa21134298848d1d7600a4012806f0f9e23443ed80870286022411e87d111a61f247068e090962011402380db03a2062c1de83cb05260ba45b6803b07de4402147cfab140a0a3c78e52298906104c1f4885911a6213290dc415083a13e245cc889117148662ba85830d2d485621591d5880e0f7a8c8c42b07ca475491348a58e9218e2147c28f1f5622942aa83cf012a31b609980e9032114ce4698532914b10ac2aa922909063ffc2608c6c90e303a490a484b879647c2299c7d1245512c63e487dd008a021c257c0db02860622147d0030a663eac5028f1d243648a44ad8095140a3c7490d842b0222401c01883d3080a0fa4800884d10961b3c46988d10fa221c445284af0a760a3c035922c895f044425884ad01b611bc1f18567017616f400c9190851f401c80086cf012a383470484af01b606441de83cb21ba47c402d8283051e31ba8f8c033243112be25884af0a8611bc8f88ffea45b400c915c21d00e148a601883d307ca381c7058ebb004a0fa4425884f11a2230c3e387df22c601140438089037603741c887d90b5e489e203895aa43710ac241921b1ffd48961de82550535487e04a921ea447023c8705219806a0ba290ad215017545d62f48638a147281478e47d9a2c6011417d90a28a671f647d58fb7085600c41e9845910c623443ed884b010e0fa40a1847f24323c2403281370a9a120c7d784c10aa214cc8ba8b84a43b1c1486fc5670c212dbe2c885b88fb3281490e87d91e39281621580650126437a3ecc03107a6281404a8ebb004a01bc3ec87d1107e234c42a87c907d2011424184a1093a04cc23c8fff0aa22dba502ca051d76487e09980e908f202ec0f49214940b00c41e9802500de1f643e8883f11a621543e483e9008a1274099847914094876215803107a6116443188d110960fa490c921f01264872910c45109821544298521fa1c210ac90ec4831e42486e260855118d9486622c886511a61f4490bc21d00e5485600c805aa4271274022520f804a483a3e6c83f0f9948463678d00a41f2554037520d82923ffa905c1f500c5482637986b18d621cf2903c71309c948160159162a1570b2c33c90ab10552036204880ca407130c34b5201801e040a8dbd1b70882110c82c41f783ee0ba28ffc80f0fe920ce1658849106546b63da91ad0f6d1fc646987f0a3fb478402351fb804202f28fcc1d5009147de3e491f591a61f428f9ce0f1c220ba2858c025216145e6033917886570aa419551f1898213e28f7c4a709cd3e5e7cb8f45022e3bfa7cbc11302323e5a8f6c6fb064d47ae389860ca18f00940ea8071218e09d28f4c23b18e1479e2b381b2a317102c20487132315479634585fd0b52194a8f1ca5d14aa1dd452c4c4f862e313a8f0c005041120262228808a3bf03a40c45185a30e461244fc8cb113d207641f881c860f06340c4830707a147762338696a317462c30650b183aa42c245ec8bd0cf147468e88102a3b7049c04f80bea3b30c5c74d51d7803606c2400c88d1001475623c91d38b0e0f8a5b2c4a316c94746007820ca39f001410651cd880a256a404c809087e3fba8e5c45f2393138c8e0c87910c922ae45588d310c9467e3da919f0c9d1f2e21591c08097230c3e580498096000402451c781b6063a8e2c47907c547068e084f6a38711dc23891b8a38311dc23891bc924f1b24493432985520ca286ac4c121a946f68dc84288fdf1b243f751b98bfa17ec34b4809901246e421f91bca37f1c3c81a51bda0561c4c81251b9901210ac8de91bf237120368c48317101a1fcc08051bf8e0a10ec81e870d2082155409984790a0146f638284c10aa204cc27e51bb887e46e622490269037222440d91a4a36f46d48168447204d46d621e843b207d202621f88091fdd466e11f8084a197085c3064809887e466c8658809236710bc87450e180ca4382404c40b087e40ac30688a911a220243ed90cb011e3b240148449204e0194205823f2312082c0428f810626050c09084cd0215457e2a9915ea19710fc86551b18ec214d28d7c7590c9d46b63548742a197102c8158f2b219644240898449204a3e0481384c7235715448d4c42b18d9469e37b8328a34b08fc13951a3982a0ccc6035189881646228d0c0e900b9467e11e83ab04e5467611d8a30a197102c81590cb1e55466e110902aa333088410f8f32a32f20fc3ec5195822601ca43cc8d310f1464e08b854709c946460e8805a89271b24249518f862e294a8c6c8ab11a645b28c5c8af10fa13928c4c3170415461e26087590a9e14d28c2c551086604dc260853509f213f43af91838d661cf28c0c42f22ff161c1ef517d813e43fa8bdc54d08bd45e604f84cd021145de3ec883f10da117a8bac90d0cd945ce0128070a2e3117c13a916f932e21aa8b6c86508bd45ae2059124a2d31b243628538a2cf1b24362852ea2cb0b6434985a6a2c7009402347f3916e1fca8b0c65f0c9d457e3ac8534a2bb1c7c3958696a2b7) (q (ReplayFast.packedGroup 6 0x49d407f4937a00640142f4923f1ffa381c70589371f56088c123894300e201cc0008007022202248bc87dd1ffe12dc4184943848e088c2f487d70f9e457c458899711724254306827104e607c431b808901161c2c38381bd070e0bd43a7802d0fce239249bd003200a48fc7fe8e091c1a477c91c8937043a45cc75d809501d207a40c383bd24a124de13185e91c0e382c3eb87cf1162203c10e860b0c1a1a7c3858707200e0f3c2a98fff096e20b400983d707aa19e488d8937022a3dcc04f9271020d24de49b8943029a0ed293bd0910976040c93ac011105948e680190050bd248fc7fe811102ee05ec91c926d043a01d40008007023e07a47b9805b00c612ec01b840510623fbc800884d24e716441f5526787d618dc925c8b910a548e60889003200a17a491f8ffd0fae1f3c45890912472183438590070aa63ffc25b882d0022051c93351dfa47e3ff4801924b23be40142f487d70fa622c46fe821d0c1a1c2c80383cf031a062c04a80db1d760094934c0290089492e80292691fde0444925923124d9492e80290030bd248fc7fe87d70f9e22c491c860d0e16401c1e7924b012a03a40c7527186260832925d095249549a6801923f1ffa49a493891dea2f304548bc8f72a4e349a41e985e90f9e20b425a84bb1ee649be04f8108a4d33824706811124d249b404a80e903d2063c02d884b877a212a936cebb24d70094037526987a617a43e7882d0976499e08f8f72a4cb11fc29b526381d2016a8e2c42b238948fe91f844923ca3ffa930c4832101497e2f6882ca4bb0ffc4ad525ba3623eaa92cc44f0b36193292bc0130411495675d92538052021a928c095030e212c02d524f844645ca8efc21d22e6477c75d40eb81c603ac174524d889e0fda2bbc5770b3215928efc09523bd492e75d924980520934044524780520222922c10b1ee5490645c899704e609c431c838905ea1dcc37283b3108e1c5a91fd23902663824706923f248245cc75d80e908f210ac90680c101760f8c00c81ab0afa016c3e8816f2351490691f8143051e1f3c84a91b0a47f0a3c1319239026648fc2aa900724821f748fa91731d7603a423c842b12b6483420280c107c61b648008671035a1b3c6375241a3ca3ffc91c8133248245cc0388ebb0002021c0a49244a48347947ff828f0266400c8af9005047e4902922c0e908f23dcc921c09f017549067ff8e0d0112426c045802700523fbc0a48ebb089e3dcc867882308020fda91fce091c1a48d623c842b2352483e90683e3098613142be8696a3cb15448dbc4c1235146d60388001011146c611f808aa34f17b48c3c23f041545960f78060a2bf1f3c84a87d7117217a412381f10112022c287800d1059451e37e83a3065144f6123909aa26f05240a38009010d444e01080b8a1a703ec41641f18bd2091c31c41e183c207c4174508180620fa283fc0290f9e42540444af58112002c104499f88560f7a4acd09511d708fc84d48e98052238611f80888fb300943ec474580ce1d1246cc68523c9235e21c920e91a710e422c48d188a2457a465c4512361230e35f89589183019486948bf89562bd245ec6bf20fd165635f85948b2f1afc2cb45938d7e164a36ac6bb0da91d3e35e874e8ea71af43a9474d8d7a1d321f6c3d307d90f9e1e983e687d70f4c1f548bb8b62341a15ac29f05690abe14f82ae85670a7c15943e987a60fa245bc383210122d615491a6912f46dc44ac43923692236227899e909311448c3483b909220ea401c84910051f9e46587e6907f232c44a4811907e20423fbc83f0fed1f9641f87e48abb234c2ae483191a620c200ac8d300291ff644687fc912722ec44b488f91b222f2444c8d911ad220e46c88928137238404d4875911223aa439c8b711d121be45b887490bf230c439484f9186213a232c8d108c920b6468882c8f7723443dd485d91a222d242dc8d1110519e6460867890b322fc33c455d911e1572232c86f08c9104e42e841290af216c209483190b2104a417c85f082520b642b8412859720c4165482b905e0b2a3f3c82d05951ef641582ca81371f9c04d40158f7a00523ddc7bb0029426e222909a924b1b0c492494780ca251a370c7a90dc143fe1489146a1ef1b1c89e482388d6208a86ec6c7222543463cc9136a19f019c87f50cd8d864342851c6c32199427e36190dc95f31b0c57c50838d8e433a57fc6c715fd042e033810a820f019c083410d80ce0432087c067021d1d8e3628762865f0aa4197432d85520cb23b5c6c50ed51d9636287648213019c084408180ca020203dc06500f51b7e36186de8db71b0c36d46d98d861b623b4c6c50ed116a636385a88b5b1b1c2d645a58d8e1692443c6c72105169e36385a68b571b1c2d54689889e427a03fc06500fd07ce36481f2891f1b2424744978d92125a248c6c90921125636484948ba71a248b244b18ba643da147cfab051e428a1e5c8b7110d0a3e1478fef1f5648c47d5828f1fde0f2c08890031d7600a401284b100ce027c91a90fea47b0ba4075923b857602e291cc21d2005483621584770fb716341f144b19f560a3c7f783cb022212c44ad83ff200210ac23c83e31c1a38242be858d0fa213e427f85550aa2060480390cd0e7a02ec36787db0bfa0074901c44f08511f6e7ff9007200a19a489a87491a8d1f4626292028963) (ReplayFast.packedGroup 6 0x120c7ff815522f14b662c591c4816304bc05852d78942138a96ac1ed00b54af60f0805a81634af414780b125a23fba969c4310e5a188257ac7d70f9e203c84a8af4a5a310b420092cf8b160f7a952c0e9255102c678e92a502224b340588faaa59b23ac3ee91f500e502c614792bd012a08ac2c580b0a57b04bc95e52cb812608c486b52c78f9e01d295ed2c7257a3aec78e8025254a044414780750fa637f40148f1d085a08ac7d5858b07be0ffc8b181d520014b1e9638feea593162c1f152c7851e4af475d8f1d004a4a9408880750f9e4254475822b1f551bf63dc87b70de21daa1d1c3a30dfa1daa962c55f0b4d49262259248a587105420f8624a583228441552bd9e3a0a3c21692a50b164af41f152bf88ce124295ecebb004a044401480750fa637f48b181d1016e06da95dc6590c494a0e2259282a54b04bc95252b98bea1954312515fa2be21da95bc4bb0205424e0779092a56b123406c529d896e4a72958d19700dd4a9678e828f256217d421682110b16189432c92a4a5633c7480292b10222112c10a824d1f56025493652b3889610b42c583df0802093493652b1a00a3c749528f1d08960a3c1088111049a162c93680b183d206c40db801b0162016a936cebb20fe49b2957c51507962142956c42d0b1218a435983e2a54b08547d5528f909a47d403748e79002239c3a751fd8d661cfa801c42d126f198c2bf8624851f24dc78e828f254a024c0478ebb251e11147f78fab0816400c2178029047e47f41ef85670b0e182c80088b303aa207413851fd87fe40040ea8271102a205c4058dfd23f94aae0f7805aa553100401b805ca503196c468875925014a9e3ac852ea50b425404350c38fe61f84043428f851e430c9539003126e3c7421792a5012605840478fab1d764a140149296a54f12ec25b8f7302aa3ffa952c93723663c72861d0c31ff94a8e09b84330101430e49b8f1d24463aec014813708660a3c0a18a05010e4a143f189971f5608fc8e2858721854a863858610a517023c945529f81264a2a922c59b07e9490604790e8851f24dc78e842f051e400c92092870102024c04782111f563aec0149244a53b14f427150b388a242ca922d297216a12d425d831324894a6e23783e2a533108c46852958e161832948d0f907ed0a3e14789371e3a400c7fe9223086604dc75d91851ffe00a494a80931f564a149489297847e495c3ee8088a187430c8005257901617b411f925710614a5649b90e11e394a462199285005212d425f8f7302160c4c85ac23f216a469a8c2c45123094a3641688a8907f4a24104428fa00a0a3c49b8f1d251a3eac947883f252204449435293a3e2016a41fc247200617a449b8f1d011e3aec94187dd0fc624cc4cb88b90c1a182c13982710c6e18e438587110ab20e2417a83b303aa211441f8570a5234904802928d1f56091c12d89fca51f4a347d5821720054a3649b8f1d01264904945c22900f54a264088860a50f10bc03e5241926e04bc78e428f926e3c748018ffd244610cc09b8ebb051e091c94187dd0fc624cc94285e90c1a182c34f9240a50b08440405283805242da940c4230c9149fe08a80728aef06642bb527d812a0f3c0c3527b8032006c8f882bb036648fe1ec80bca4730f3c04a818ea33f0ffc1f0511b823e49ba1f6c6530a6e163c23f83ec928720ec4784937a47e3ff480189370812102c2258445089240147f78fff043a446c7d58943028605547b9811500e61f3c84a909101fe00248cd494388923ffc10e894300e604448bc49438816112c80284451fde11247ff911b1f56087421b80690fae1f4c45889971bfa183430587050e16159c803855311a21d6420b8423233e196c80083df08023aec04b80250052250a88dc21d22361834459919722e648c475d511b8e16446c2a99006926f48fc7fe90031c12383410e8937247245cc75d8073022204547b9806702a6054404f923d006a496e0cb8022a473050c91f90030f9e425491c925aa4ab12ec080525188ea1a5a91cc143212a49547fe9251022a3dcc2f69238a4a3050c84a92550bda4942921c3cf0cbe0a6a49bd003043a48fc7fe8e091c1a24dc8b98ebb01d201cc08881151ee6019c04f926f020e02ec05c84170e02133c23e82bb0d2e06642be802307be47c40278397030d25a608f9242926f25a47d5900304461f5c458825d200617b449b52758afa163434b51c7899a23424a1d0c703aa0eac8e38042926f48fc7fe893720061c2c803894312d23eac3e79095232e218400688e092d324dc91f8ffd200608742f68968a2371c143859007079e197c705c7590f69381e07381e092d3098c3eb88b1232e381c705860b0c1a1a7c3858707200e0f3c32f894310c20f5c1ea8969136a19e41c3911b0769250e25a84b711a23ffa49bd23f1ffa400c80285e9126e050c4a192751f56088c123807100e6022c00387dd24f324cc41884d90c1949d64a18e091c1a49d408881151ee6054c0a8809f043a45cc75d809501d2078402d8035247949d64a185e924da025410e8075000203a40f48063080210147f790010b220fac429824d117218da928c14322be48e47b94943828617a47038e0b0f9e250c84a8fab24aa48e47b9811522bd48e604a8e091c1a05540a981511ffe078425b882d07a63fbc8efc0370802017a8afd0910976)))) (q (q (ReplayFast.packedGroup 6 0x45425d84e29c07202c8fa85ed043a20c4039807101f2473a6ddc53b0a8e150475e91b71d7d121e0588407087e121c78d8e051c063ea40128dbb08ae21948fa8071042208747fb857f0cc6400c31581eb036e0f8c37985f7058649426ddc53b0a8e15047f891b71fe5121e01580b1087e101c2438dbb1c1e115a9cfc413235721f42704e0f87a6218c85483e909063c84707882d235617b42378f250afe0f8a707c4b51c1e3bdc9ccc11f02aa49ba8d5c86510f2218c1e9882d26aa179c2f68f271e4a19542bf8621238a1c142708f1e9c1f12d425d91ab1e3d36ee29d85470a823c7c8db8f20890f02c421f8407004a00ac1e985af273201bc0388111042208747078547022a115c432886310ce42a46fe83e907d6481402286c1090e12042c781d1037a036c17d81d7100a36ec04f80bb1ffe02e41ec8475054e4e949d386631ba24e7a9d3cf1d0bbb1b0c2ee53a58056218c85483e90d82385c9cf4dbb9ef636ec2bf81b10136064c00a4e0fa74a15fc8e283e31f5a3844707847d08ea198c78ec62b0c4a1bcc78e53a5a62640329d1c57f25714e86396855509fa108c310539f8056218c4339095215237f4923808707d2092412580cb0fb14e668fa939910ca115a9cec5f90bee11dc9cdc4710d2d4e6601587cf0fa642a46fe804509420fa29cbc3cf05394e4e21f939308ad21b63f2886ca72b20b443150e9812643a29c9c863212a494a9c8d2730bd2215a9c7c86308a94e363e6886ca7171cb427b530d8b164c329c4c58b24294e1e4278866a70b23d403753838bda4e0630588ab11a54dfe2f689330c154df6012937b91a623d40385379897620c29bbc27101164dd684a88128ac315842af802307f60fe42268822a6e7153c27e5371847e425486290b726df002c99f536d8b3e0ba29b5c44d07f14da684a934ca6cf00640305365835a030285ac217088a42d29b1c5f50c9d4d863f28860a6bf00fc9a8c95b26a247129aec1ed03ba41f404e82e8a6b70ffc8c0535986521bfc21453578e0a18a299cc5ed10c21fdc4089338a6ab110c97b5353803202f299cd33901fd4d462c38406a69f132c264932a919f20cc467534d806211140434857909e215a9a5d1db035a251a9a4c5ed10614bbe20292eea68f1d64324520980ca256c23c91c5098204f427c84ff0c2610a42a79208a68b049c94f5343889e46f29a0c24701154cfe2f6821704114cf611f933b8bda082297ec10d25fa042299cc00f041142de22590b6a66f0bcc36a5335849a426a999c14301fd4cc627e84f90d661bcc34b532f87420432048c8890e2901fe048823100fd4cb626884cf265715e42c48696893312641f453298b0e06ca67dc48319f54c9e200895aa64b050c93741f783ca07da91dc0ed24754c8e25f9321888e20b298fc46b092504ae095931d813e043298dc429021a1bfc19453198f9247d49355317814212242365315843a182a989c58723890a3e216828ea623105c26884cf261f49d41f15273888649ca986c22b036d4c2e7d58428a613006c0d941d98f8a20140ec530780760ba284bc087212e01ba982c5e90c154c0e218873308f613fa980c5f52167019c85952ff89fe043497ec3a1116942769748696851f162c95d420f889e4272058c28f01624bb4107407d811e01f218dc319063642aa976c435046e0202975c5f52405083e10792eca4171abc9754453812a482a107c20f080a114a1f3c48307cd45e6224814901154006033809f0172067c0114fff81721ae405d4453851e114c9674ffd89064a7443d83e69fdf155427e43e7888616441f34fab8bf23c762fb86969c1b0fac11e858f0c99114e1078f1d08023fbc22990011f563ff40188445016208fc84d87dd0fbe47d442783e909063ffc10a8e0d00e54006107828f1ee702542c5822b03d206c400d926290f7213c43d4e0d822a45e40aa8f729c13120c1f44453841e100414780b11c12383422991c501d211e4309801d0175114e1078fef0062111420e90012356114a800c41d1fde0a3c21690010162382470684511ffe120c1f4885110de4bfc97e846f07c613fc07485790b121c8405d80a10d2d4bfe7f78fff09060a3c2169001016213f427c87330e5a11c436c9007091e1b3c2a18d18a5fb14ec2aa84ad0d9e401a97dc57f23894be62168428a5ef17bc41852f58d9e1e0a979c449248d4bc60e88046841f083c97652ef885a15fc1ef52ed851e4b3e21692cea5bf112496f52eb860620d2974c0a108d94b9e01081b0a5cb08fc972909aa16342c44ac87c6a4db0fac284909a841f49b41ff820ea3ef45cc8fb9162a5cb00943ee92b3a3ea401610a80708c2710b42bc858907b21f4427f86130851083e9369001041e3c7275dc4cf0d2d083e75d8029051e10b4012858b041e401495d8fab03aa011c3e491f525c5083e147842d0b160f8c01480b11c123834225824d248e1f743ef880b1bfa458c0e881d51f5608ac23c847508fa06dc0d88ffd015e064c0cc8697256617bc2fc8115041e18a47b983130dea0432970d2e121614b8e10a9172a57717d411592baa4db49b478e52e1a3ee45ca96fc149010d4b763e792dba12a4922936c28f085a3fbc75d858b24da40142fa84070caa1894108822b22e63eac4ac87cea4db0a3c7f784451d7600ac05892d91ffa0934923926d0fbe04544278f7307d2) (ReplayFast.packedGroup 6 0xa48cd4043808609a40424081846602021abc3ad06ad4f662f793d88c7318e404454af90c6425499a54ad806249caa55c3170bde49daa54c70f2762529e8e084e4a94b0254074805b004e0224043823d0286212c14a81870422044403954a381d2018aa50c14301b6062aa4fc12f253d527642a87e5266918e63f188b90c71526e00d90ef07f1526642a87e50111525e01b83f88b4b157c2d2549581b60122a49c14301b6061aa48c43f005211649c68046a91f11649c69162a91b234c9c69204a917091ca44d0c900e50d5e3878356a90f0f24207c131032110362068011081e521418b87f5101e083203dc135045a01eaa42c317022e040a0a8c0a302a20422a41c13500f5520615e81aea8ff04c41e4837ea8fb045407f50c1a18201caa0dc53f283551ee1e483c50cdd4eb620b93aca8f30bcc15954778e2617a44dc547585420e344195473837a1652a38c2bd03660084155946f832e48f22cac5590b2951b61b68740a8d710f422d5081888a4202472c8e50e9d51a62c08435046e4ae2706c031212a42a47068088a8cf06c40db8199057e1a5a417c5ed04360c5c209882f0fe6203c081800f27bd51960158483255e0fa2a31c40507bd4206854909500624204043847f27f951860ca88bc87d700ac1f5545f8e0a1822a2ec22300e1516e2bc85890fa213da8b5c22322d54ac62c08622910313949588880a8b3029c236517f87fe45fa9c5c4c10a9e4e2a9fad3f500e5515e1ff92cea8ab0094368530780724c1aa29c42f07b9514647a88d288bb153422e544f88a216b2a26c113226d512e8fd81b4920f241c0375245889e4912368c029087e1b44022512f80520094897544987d64e1c22c5447817a511601081b2a6a74d4c02d544388560f8aa20c445210150fe21f8456a87b131c88d5079a0ca41e47d3843f287705249295439827e0302a1bc4f30d661cea0a0c433028202029b5c49326d612429e1c6bb05fe03143f340ab8156008a64cc0590bb2101a59cc49115ed2cde5228a570666293a1a9c34d06a60d0464c4b35966e311c59a83331671311e59b8337067a311a6aec22b2785312e0148d5d008d311610e821920352cde59b8c450692312aa15c2a9054e50aaa03d4071e1550d609c837c9f0705247c15433826611e405f5431887e02228aac02922aa0222a17c2a7055a02faa16c1390e6213eaa15c13907921cc41bd542990c6116289bd091212a112489b54278cae4f0aa12c0312789508e069802299fb16643264cf98b420ff2578c423083a1b1c36286528e531ca435b84fa95db00a404248e39112238a575caeb19f22bb424f8af099f3128c2508d0095d733e457584ab19f943c613481bb21e1508621f808aa83f00c4222808ca83b1504a0dc43b08b9506621f8458a82f108c20b86570c414cde34e9336a82b1f0c46e541388461074a08c6c70d8a1922a07c029008d346601c83f89a2700a49e245c98b921b7a58ccb21162e0cfc58c4cc5998a2db40798bc69a23423c0a34af795ee22fc686cd0d094212746894d0d9a22129c68c48bf895222fc2518d0ca81b47c4030540b83de025aa04cc271a0616dc683540789063c42a02c5e9087a20b2a01c5e9221150063ac9160a72b4e5422d53ff844618329fec1430a614fee3e7922aa7f3045425d80fea7ef023c02e53f5a182138a9f9c86508b14fc621d93ed27df21949f553ed896e10ec418450180620faa27dc4fb082e14029f5c54708ad4f868fa909527c201ba9f4c7490a2d26e64dc8074a19f049486753e7804a00a4923808722c601141c880c504ca06ec3ec53e581da0ae615c80b8a57b025495e53e38fae1f8c03893e18002021a9efc5ed0419201e01583e88c57470422d407f886a01fa2edc5db15f1188e31184190c551d36266810a876f201c1db46f38de61bd4214439387261d329eec5b111794f6e00d81b4a7b3090410553d7880600dc10753d5885610a29e9c433026e13e29e8c4b121da0f829e7c7b70f6a1aa457c46a18dda23c226fc6a109be1c5a9e6c6e50e994f2e1c483b2a79318fc3b453c7870e0eca8a6c43b08aa453428953c5887e11644368088a78717d431353c18de20c9a9dfc149097e4d8404353bd8982114421453bb887a11629c8c3d32721422e3ac908aa7734ed493953b78f7e214a9dad38711a54ece1d4876aa763152c22a53af905a22a43064195832a06fc104532fa65e49ba9d6c4230c494eae09284c709f14ea621184f8a74b153c6af52a782221392942c86d08ad49c62fc85f71b7711f492842318cc608c42bf8dbaa413133475cc12724dd38162c381eb07c608a40db80b7010125b68cb896c8da34e3422b4487890e1b448748ea89b7702041f184f50c551b4624380b1087e101c36890e91f511b46058802b07a616bc8748dd11ba6375c6ea8dbb08ae218c43390952152217c044808707d20fac124824b049a050c06584830b1e3ed47d7845124124a047d68fb71c0a037c36884b308de474a702c2cb10562004450814f0b2612ec2f8882c9b7714ec2a385411f5a46dc7d74d5f88a24a9a6aed2850f8d121e058843f080e121c7418eb91d520f4c6dd8d5d1abe115c4328e051d2e047c04f8e0f1d86473e2bf866307c611f423a822b1e39383e40591f50bda08744188071096a0014938810c9c0b21e47018ec30afe47141f18ebd08de)) (q (ReplayFast.packedGroup 6 0x263e058806500ce3ca47bf8985887e25e608a8965a4d647d49f7495d885a4b224a4c40107b924be0979007253e3edc49692ed204124b611f843f08b24f14432800b1227202c99f48e3a03253e446dc449010d209e11f909911c11c5e01893908d5f119c2474651896e4c82325c56723891906328841f0c95175ea8789d5266d137e04f8106876300ec92d436f888238221b2c7690ece0e741be43618dd61c5a1a7c6a505610bf617e86d485930e3c4c74287884e10844cc825a84cf0b2430741679226099c0b3828712f109f615e81b482cf059c00f81d1036109ee88a80e084cf059c320891282cf09ec13e834f13620d844ef82f906ca27843be836f04ce26941c18167108a0eca0b3c27b069e26c41b089df06ca27843be816706de1a6c17c88c90daa27742d7867086df059c13d836113be0d3c4d8836513c21df4036869b04fa244c213841b0bfe18841d8899304d20dba1d8c25b224218b44f183890dca4f34471871486cb0d9430d89dc86cb27740b3827b06ca244c032940b0ce10d964ee861b22090d860b3827b2416244c032801f0366502ca7a434f84f6059c213841b00ca007c1a7836113be24b4184909f106a1ab41b2823b0c42175c0d94365803a0dac05f43638ef6137438b950311b50d86a8c8912869f059c489920b2a32277a13ec16712260cc413e89b102f244640c2817f129226944e6892f067a266c905951684fb09ec0b3834f1336482c0d389df04fa25e21a7c3332a1909f603283310476277430d89e106721df44d2806d29b609a44c9427b84fa244a0b3c9130eda1abc13d89a502ce099c13ec28b13b9099e41389e306ca2784032823b06620d6c1af89b113360e2417686a32221059e13d89a50d5e019c032898502ce446487d94db136227844c9834f04ce09f4140cf09043a3eca13ec01f12ba06c20b3c27b134a244c0b3828104fa09ec4d2836112920cc43b6882713c60d8c4f086e51226059c13183c713620e244ae897905ea0ec4421888909be270435c88410fd653fc9e68993052e18cc33389db29ca1ecc4de816f012a2594203851107de271a4aec287122509f613d89a51226059c1e3833104fa0a1e14889dc84fb098c4d8882713c60e243b6899b05da0ec4422914500ce25e4a8882b113be1a8c4f086f70f360cbc1cf829682cf261400f81b506c6537c1b089b11292059c135826712f2264c0e1839f04ad09ee48986af04f626c4a8f8287130a257413e950892bb244c357827b1362547c1438641803e06c4320895c850f019414394eaaa3f09ec4d886af12260194a8e8287079208eaa8ec01f03690dbe1b789788bb71ab42ed551b908a451415755178956277a140c28113b90dbe87f89bc84f70dbc00f81b10c822614489895d04f654260fd89928c83244c02b89bc86df0e0c357876d122601944ee828b04760cc41b7884507660bb417a950886df01943578913051608ec198876d228a2324a8b89df05f2543c4cd8371034e27844bc836f0d3609a436a89930b6a096c32089daaa2f01943578913051608ec198879b13c2546c4bc81a72a2d546e03286af12260a2c11d801f03a20dbc0d98269057e264ca72865b04b5545e4cd82ed2a171a8c15846af8d5e2772a84c979034e266a357c76d1226199432b825b13261abc4ef95092a2e2694a8589b12a3306140bf89cd095624baa85c38b0bfe211c4f0861b2a15211e17c869b06721bac1d988470e29545e4ef891300ce209c88c90f5065a43ec3d982df0d1a06042a9892f0922128c4e355098cca195c12d89930cc217fc3b683310e5e51ec4f089b10d360be41c283b31086222438a86eb0dca269441389e28d5f19944898065012e19843d3801f0d5e539457c81b28d5f273400f86af2a1206caa8ac06721ea0cb4167867d0dbd544e2eb90d8aa230bf44cd950f8d3a0ac2496c79f061224b2a86c34b134a0d944f0550b83f62612a84c9bd00b224bc25584a713be43b44e05507827253baa82c6a90db1540e8a282b0a9b7019ca6d55018dd623c2a7fc77329fb1b943a754fb873e0cba888c2b122220ecaa7cc149203153de1cf864e86df019411d801f036644141b78167129153d600f920b21b206ca4c8c06700ca264477a52bd82ae056495e436580ce0d9487d5201a18a4244105820708224802a79c7171112231a31cc44b0c7153c64369178a8fb15440c5490b897651f44858072a9df1cc427e4751803a1d42a76c6ed0e9d4c6601280292632011a6aec6591ab953ae1b3823a931f1bb4285874e9277263c0bc893aa9d31abca7254e7805a00bc3f343b785ea0edc0eb54e586061b7aa71c4451c1953861b884fea9bf0d6488c54dd884e106c332872f0c4d536e1cf90f4a9b3058446854d78a76116a966c00d0111258610a92cc91ef141428589608f2b0c243ca88f6a9ab1b3c53b54d38d5a2bea3aec75d02b214d2a68c50924e5533e86690d900c5222e3f2888aa3ff12ec18b948523fe4f620a0c23302814dd6045937504e55146a288072a99b023ca4154cb84e20bd413954c9843e531e08c8072a98b425443188d2a987218c84a88e8a98310fc01481d5291d52fe0ef859f220152f68fa886527751cde39b8696a92b525405c54b1a506091ca5854bb91c252e684a9428a8771124a1d54b7887e2382a5ac23f29672384a58d37504e1466e11f8270810b) (q (ReplayFast.packedGroup 6 0x139296ac867283903be07792d4aacb22ac308556387320f42ab0d41d1ea1557e38985ed0c1d07ce23381f3017155762f484431061556e1108713220155661ce8768aaaf12dc9a4555584365382aa9c6ff0659068e0d18022aaa3168c1fe554f8286145aaa6c3710181552e0cc8564aa9317b48655547842642baaa2c46f288d4dce2609372aa87088438995418bd21832a9fc75f0e0554f6219813d09fd54ee01080beaa7302fc01081b4a63b049c98e48cd91422332a9bc7430f6154d625f882eaa671d1c329553189765012a97c863283954b64548005218a4cfaa95c2a7055606caa41c233290554a615682a70179549e072809d017554962c894ecaa4707b40ee82e8aa4350f477a551f82520432a8dc0e5013a0362a8cc86b117253b2a8bc93323b5544625d8117105d543e90088a8a6db100c4b3936d07f153b62f794ecaa1b00840d7550994e2015457e5439857a50e2a81c22123d55386386860ca75f208c01151db842e429a880c5e9275d21668ed81270866131c95194e110b116762ce9100a9ff24cc40a54f9813e04a405c54f5898e042aa76c2410c6d53ae09384dea9cb2174409412b898e04aaa6fc2a7055606d2a6ec1e7057606da978c02725e2475aa6dc4bb022a1392a68c2bd02620f141bf4627882e108c3134f9da9a2044c08c8f9ca9a33df408a900ea95712ec25b8e9ea94b10f421c8ed09ddb14fc2a58eeca90b1b1c1fe54798862188421184f6a8ef0864760547384323af2a32c43b097e20b2990c4b70bde4c82958c663256150b625d84b71f19502e15682a90219034606880cd01714f3604f8129057a02fa75dc4d11d754efe20b84230c514e86432941a89671b3c2595399832e06c29c8c2b7036d4dbe20a841f0c51035636480d505d1177636385dca69704c407581868f771eec3e352ff88621ce409c90d4914b111c45252c98aae06320f0c09503c11c5e2218716a56b045ca55529f8676546a878c22528ed1a1e17a90f08ac31a1c2b0528188924efa92bc21724ad0d9689a8364a36b10fc8da51ff842647fa485c1151215211e3be8846988f1104a32435386a6311a93cc431274149869a59020a16b00c485a525b887a4ec2909c4512501471e17985d6a37b12eca42475d8aa61d72206c0130819465622292609c0b08948ca48bf81b622fa118c435046124de2178e04807300e495a42a5845624da04dc2a5013515761eb855c88cb0f5423251a7842e469a89cc38929fd01ee049807a8a0311142805115871e53b2882c22f29b942e62d99472a1331a74a3c4cf9889e33e22e4c6ad0b91423e2aa942c8d430e3c350502382aa471a461c5b3118524963ce8924a04310bc1f1501d819e1fba2bbc5fb0aed208e3648822a0330af40db42bf8d2e0afc0da4a8ba11e041252eca8914ba1df45455011812a0f1414e50078a8a116a800c4c7024a13f27fdc0e9023e40040304fb781d225a27bfd1390c913ca68f8805c8b87157c2e18886857303ac15c4ec7898238a62a884f89c4f0af41d88e2581d602e2711c58707c1382620083de9c0f10e41f549e382460c7c0a9810683c3078402e8e0700bd078601a80332126078403149e182aa1334091810893331364416492f80621114a6890b8838f071c803430f861e20d22ddc8650c01071e4e0892f1e5226647db82150b7640444978f2923ea071c7638073022203a44ad84790176027c7bf89e123ca53e24ccc1c71d8e03a42dd9011038e3b1c0f481c71d8e02549548ffb0062018c202901d2832218c854899924e6408a2ddc5bb0c0310fc9f545bba3ea218c84a89e31f6e16ec300902294ff164453f4601887a24bc79481c71d8e42e41238ffb236a4b4411190208b7747d44978f29038e3b1c074886313c63edc84a886b0f7e13547048ffb006e4f5c227840125a24074338806107f240843a089bf03a2163c1118d09087e16ec039860124f138264758fb693c742540e38ec7125e3ca47148e25087e07a4a5249e1887e071c763845910c64254043803108023fea4efc44d08512736431909510ca202c11f936f11c1238e90983e89127115c9a4886490b310cc09e809f098e4bfc75c46e9846e18a20e3c1c7016227344719021012624b47db469f8c96182a0e3c9cd038e421434f858711c6071c3388a648d3f2734230c42f1181071e4e6842f1182238c23083ff203a273486b803f1f6e19c40ea8a230352260c53e8a810b6229fc1f781c714e20c2c25189f888c3273486b88e3016200fc7fd802b0872234c4328863126642a41f583e9016240847fd843907a608447118e270bda20b4305860d0dd2118434f855910b2224c2b885af080d27764fb84a314dd276e35686d893ab11c427591bc8a6714cc43249cd9e5202c401288e32042271e10e90ac93832194a0c49bd843a4df24d8c3d3096e110441648e381624b6480888e31ff610e4015854708ae219443191f521520dbc80c892f1e5249ac08a8f7f134b13349cc499b885a0f8a4ccd0a913320dbc80c4999898215442289080931f00ac1b748e3a5b24044058898f086e113480c853f08ae263c014844d083a10dc431909511c6021c7bf81432235264e271843b0c55263e4c78f29025e263c9768f28931f4b6480880b1131e151c2168e291c4a00944ae847508fa3eac214917700e249ac10881151efe134439f932b0c51) (ReplayFast.packedGroup 6 0xb6c1568319004600f4b118227253d593e15482ad2c9d4a7e48a929f293e36b294fd62304220ebe48a82a7055a50cc07495290172047c73484b308de373425d854727e90c6648a82630552019c4808dcd062e0c6470c83c512060bb41d79653253e23e2b29c915055224040338dcd2c530c5c1138e18922b2454b145651825e251ab14d6512c520b6416b825705b658ec9679625012e59546bf5651aca6595ab12c2d9059a5894b28822b03f1594eb299659804a42b2b2bc2d905ae0b3416d963b259e5894b28822b03f2356412b80972cab0ffc11f803d2ca9245648a92ef05b20b5cb1392cf2ca2095c6f6805700a608fcb2ac8fb13752456977869305b2162c4ae92cf2ca24b4402b80530bb616a44dd891b122a16c40b3565384225892b28c2ab054e162c0d9410f82aa043ab27c123020d5936432886323ea42548da564b842a36b2b24c43f139a116ab23c23f147559162d48652a2df45bc22f5643885a15fc3105641846a5892b1fd4b911d558f61a48bfa94932904524833f14b5328e1a58339194558ee11b9624ac7308fca1256378822139ab1ac0652c3558ce03289baac630874b17c02512bd4f8643293e110c558b61149622ac5711e4a94562984565892b13c22b2c45589615582a70b1606d2ab8d0952ae14ca615582a72651588e0f495d6ac434d24426561f88de2572b0ed09510c650faa17c13d285d586e01b89ba916f0ccc49588b696d32da419f8b58a6d34da443143618d460d82b0cc6a31255585e4998ac8a817131ca05561585520a9cb0a961719ae0ccc65a561785520a9c19c834b193d585615482a7195232fc19f8cecac2710c478e87330c452ce606094e91671526ea4d93aeac230034a0253038ace11bc1f052b5a122086c98192b4aa3f027c191951eac1f1c14892560d8b0e267ab01c867022237f4b0151cf885a473aa5ed4bd00e5040657f85a50201582e2f49380ac13162c8ea56078bba3eaab02c41d09fd580e01282bd0056481402281d101b656aa434c1eb0b0e567a3c4c78910e621a2ae1c407259d517e2b3945ea4b7496c45595c2a5ab4b544c744f78fa210ac2a784f70f6a11c43ab8696a4e7027ca8f485787a612dc42b898e8e9749cc3a5860aac03001499d51e7a3ce4ceaaefcfab2bbd57fe04f8e0eabfb049c943451988861d242a184830a3157ee95a8862abf3153469455f787ce4b5642792d4abeb1a3439e40cf819e1252ae7c8ab260935ee10d95ce9af335ec6bc82e8abe70f3c2aa8190a3cf064c8f347378e4a1cda62acc5518d557c609882bd06ed43be23980a10175309e6838d050b6a309a080d0ef036103f607e8101001e104410644b38966044c08c8f9a89673dec08a900c83b7076c97341e78a9a12ca0edc1e703b60ba2af7c153063e53d2af6c23d03a20a62af5c115226d4c0e18b840885330a5c0c282989dcf027c08f810c9dc33bb477085451dcd47ee01091fb02e602fa84ec431260613fc390909c8813102420591d09c5313040998e28abd304c41e28190a2fb03a48be55a9812a56a23a2c74524dd579e04f95e5823e02e2af1d3ad25fa188aaf0c40307ed577e39c84310c514fa608a8f90941b122c29841ff82622832078c86308b9011e01480470f9a312c07880f503fe21823ddc44b097e05249f440f18052312c02380f10f7557761ce864eabb742341054e0d888a114470655d9825249ba2f1c6c70d86178a1e3c4b524dd0a761e3829cabaf0a9c15581aeabab050c9a655d38f9a49a218ac3150f79574608995cf862e4f7c00780fcab9b0f1c14b55cb8e8e478c3bb877914ed54de33d86850d8a54da3b5c11902263e2a37ec6fd279e2be433e876aab5b047cad655c990d64eea887c3c5221d571e2cd92451a3219247bf84910d1a0c9aae2c4491059570e3859540ab8300dc1fd50a1812a4282adfc68d0e7556f653c817d14b548b604a922ca2fb212c8be55bb8bd218228abc02922ad56e63628640ab6f12dc27055b5857a56aaad9c5672b3d56c621f941910da022aad7c41109c156b604f923cab57444ca4055a9826621c2ad3c9a51f15114e0748452ab4b10e422a55a388161832ad0c6c30d8a1edaacfc22720311f6622580290f9e1f4c84a8dfd010e02243ec8044819b03340c8559dab3a13ea066c0cd03195676a6987b8a9a3089ca68558d806e4682333c7470f69083e333844f0b36083c68c958d03c5566e1268af595ea01c2107c667041d55f603887d70f9e203c84a957cab33105429855978fbe56564279194aafb55f404455938286507a878c11921e156469d9818aab1f520409882bd2225083e227859b041e178c68c803b0dae0ba4ac6c2550eb61902963c143047a2bb23ecc0c50722093c3ec5201862e044c90092c6ab171af435f8634a9f30af4a7c48e38056238aaa2c5672a8951c60989470ab130c5c90055878e8e1ecaa7ac12529e922d61e4812303150d760c6839706ba22d2ac2c13309f5560e0cc8022971f16dc5c75581839616aa864d0c928b955d621e9574aaff0ce4139557d80164ceaabdc23b18b1232e2a884c1119555e618b93d8aaef0c4c382837a907f003c41f55758bd218daab9c863283555c62a3938eaadf10f49c752f7a5ee2192ab6c8ab08a9557e110955eaad707dc8498062a1971c1486552a78e264a9aab4c131057a0302ab3c713022e))))) (q (q (q (ReplayFast.packedGroup 6 0x21948fa807308f22574a4d5291a64e23028dac8c1236a3ebc058843d08b2218c8549291202652b49188ff2a5234a444e68f21118208749779014a937087480a529181622734790843d08b20934b2651b5816210f44e68f21118246d41e9929129364bbc20290152c1a402422c886523ea24ccaae807309b24ffaa4dc9cd042a3c82948d1b5016210f480985912a32234a8dac8c11fe64b444e68f21202a088c05892910ace4c1445488b3212a465c12391b4a52323047f9928b080200dc3168e09082a106ca4d83f6a517100401b81ef0b0e018470483e1082a4a424e6c8c1011e435c05888c1087e488c80493eb016210fc9458faf046e273480a5697880a4602945c8c1025e4a2ab49c8eb1f5d3afe21a858b28d2475270ac2372545384e0cc85a12c292306b4980b11e423afc01288c1202a00a421f8e131c2a5a5c432886310ce47d484a8dfd248e021c8b18045072206ec06282fb0fce1ffc0a791d125b24022b4ac6652d295a5ea0c80b0ad2b1cb43138feead27230480a968d825e4bb2460c0b12d1a3c8446080931f5e290475f5691848e4f12b47c24d27894e3622c938d24d15a3610e968c841f0ffc107568dad1e3afa460cebf118210bc7908025085a4054058968d2159230675f80b11182405cb44d3bb25b74b6c43148c191825a241478faead1f5964058568d8422435cb45c21d1e41230680a80b12d123ebc75f88c11e42271e01289c6ad133afc52080b0ad0f08dc3125685928244f2b41cf7f04ad4ffe2f493fe883f107c3105681a146276c1f1534188964d02899c025043a44cab3fc21d2b355276a4e94acacf70fd468ccd19257d200e43190a9212a219443c8fb708de027c07480b9087e26947098e1500ce151cb3e967b07a6426c9a68501288208f40a183910b1e032c240911b029e107421184b51006138441886e70c5e156c33c90170e221c2432690150cae071ab3ec0370802008c0cf8060acf726947f956798dee0cbab3bc0e90262061ab3ac6cf1a0d14262849440ace747d4a2e524ba95a492c2c885e9088618dab38c4bb0a7a59be0a48b58874f19141d387649f073e0c81d566da1d659b46a4c7771a9159b63b78cf29a931df46a4566b8ede1dd4676566985b61a54248427984f20c14ab1485988f221628d8c7dd2361547e268951ea13b1f4484e56679c062192b32c54108ae4e1c8ca4fef8e5a3fba4c9c53f096e264a03ec12100f9598e2b390208c3f40844a3861f09fd598622886530c9a1d64338557d844608fcabe49df899a019c4ef5285a50a2382b2fc211128d5976226965b806e0fe42e1805eacaf265c13947d98f9e425494187d88fef1fdc430565582aa433a705c5531c1557964e68458a387470caf254278e5e509ab29c11524d558a621e93eaab532cc403b8a24a717009403a412d825a02022b1c431271507260e485630b5149ee23c95a883c30784074922d03d249ea957c12f16692d662248483255e510259ac08f250d1716158811b0ffa20921a9c7a90b9a1b6a1a3c5c50db2268433f82d10b4d0cee2e690a2866b2cd41a9833b16920cd45a5433b868e0cec5ac4a5b8ede296ab0ed5cb14f558562fb8564924f13046af89271091579621593bcaa53587485b4525a612018228ec5250a3a10a29dac58b0361474608a806e91b700a446d48118d5a20d23fbc7f7102247421bcd3b51c0d0c6602385ff0d1e1a0c15482a7078a0c6411381390e760de2a5dcac9137222a400290c527bd434e2f68005000e434c9ef5289887e380c3ee85ed043a48ac03980050002001c04380f301ea4a249ef4e0f83d64ca24ccd41910ca218c47f893323ea011c15694bb1332372e8fa843f043a48ac03980070222383a4ccc43f008e372c10e85ed245601cc3068007133152ee21f80471c0747d491580071c054e3e3f880fea53f0a9c71c96249b9b0a9c15680e92bc936b616c82cd1b5a37342c081f8a35f04d497650afa77621944af880b1cf700148574e6f843242b2087c4cd05520ab40874e6988a246ba71cc22b03d616040db4dcd85560a9c11b81b49b5b0aac1538237035d35bea5793ba949b4eec436928294870b6416b8256948310fc01494ba92db0494a0549158bea10c49de43af811e439a18cc2a9054e0f141138376808f0a9c156843f122a011c6f8823f286639a418c8d6f005255c40444319922a011c6f882a7055a03a405c812f026236b470c821f075d011e15382ad286624547348319054e0ab42a38047250e02e46d680db01d251546b74047922a39a42a38319008e1a3c3418111025e04c46d68e190e8629040bb92a92a5235bc237896d24d5290615482a7149a290c19f8a7886332454347868311fe39a418c817902f604c470c87430a8e585247fc2a7055a50ca18cc915012636b404a8d6f0632373415382ad022a12ec93587d510fa02fc237854709c50c6608f891500ce0aac1568023004e10fc15481072816050c0aa8e69010e39bc84a853f271d011e48a82d905560b6c15382ad008e0c6447f8023007a38e46e690bd054e0aa451f868f0d06048c0928e191cd21d0c52383390e1e29041e78e7a9c73245402382a705520c6451f82d905b60aac15688ff004600f4b149622808f245471c83d3087e0b6416d8095012635bc01e8dad004a4df44dd821100ce3734aeb81d1008e4c6218cc2d90556) (ReplayFast.packedGroup 6 0xf8423783b927e93f9e4e58fdb1fce3c62894c025251e14027f3cfd11fce10b47f5806d1fc626947b7843f1fdb599ca0c4fe79fce3f440368fe3134a3dbc89486711fda261475b4feda03e0f8c2b383dd22523fac0368fe3134a3dbc25d84011f8a506438b88631fda1144a71806d1fc626947b785e7043a472e30588b3232e4a22894c95d203f01b47f189a51ede12ec08a8dff88de37ee2a391ca939701b48f28fe2911f04444a3406da2523f6c7e8843b00da3dbc4e5888f1d6d272e95789ca80db272c09791291fb63f4429f843b096e01b40e38f2508de4fac432887909c21c4c9768fea80db027c80f8fc51bf601b46ff920893973c640368dfb22523f6c4e581151ede027c6ff901f1f8a046490481c69397407c7e289cb10ca47d4039926b1d6e4b441dc49cba252272c7ed5261813e48264f18e16a2cb00dc2019164a2533f4480f8fc522524c9c75b5129a25246d62a09392a253050c0a49128a2ef5014ab75129a87a3dba875c6132389407e80a8fd0a0370e6c1e8500dab9e51aa4ecd0810846538a4e5d41b1fa12716015803f07a60f949f5886510c647d484a90a91c0e263c7f189a51ede12ecb2988311e3250c43178fed1d7e4d247f543b9843a3faa1dac3b9058a0ed2495c2ed12564f2a4b7d129266d258e1c2838317d923de47b89d9138a14444b148f791ee272c283896e9f67140c4b54d499f6643ac6a48cf4a01300dc20092a900be43e42e195c09fef11bc2704fef880200dc0304f2184323c827d9c7472cd93dee3bb966a9a1b10c47f74361867e0d822cec1df0b39211e1c18846917f22fc6864f25824e4982761c3d326a907c622581f09c2715448da457b8af6384a1a9c30906a5396e04795fc9c4f027c9974e1d89924c5a465c1591195386e019951a9c3308ac95840d381a64c7a4eac0471cb50fb622883ec89e313c44ea4e178262389a664c06726350c6e150831a967354aca33470988464cc2373c217252d120637c84288357204c138407d8162120480686e704ca10ec03e8ec303563c9459c8f7b02424a1c0498708967301f476186e704ca10ec240900d111f55c4a1d41ab80fa3b0c240900d0dce099421d81ab12f23dea0d5c07d1d860094240900d0dce099421d8e1d1c3206ac9f5886510ce47d46fe80710422236c0a1911b099e1344447927525e1223e240900d0dce099429f809f023e01f4761945501b63ffc70c81ab11b6050c88d84cf1c3a134434b80672b0506ae373826508761204ab8900c80fb120480686e704ca14fc0d5807d111e3c9203ec401006e0994217807d166a023c9fb8f7b02be05dc0a48a16911f06ac01b84010902403437382650a7e117c7fd88631ef612cc89b46e7890240340d5844d0dce3b0c01b840107f210fc2a392af134a03a47928f7b0966018425d888f100645dc8e8488f8b8623041f046e78dce3c9421f842f0902403487487099f662ce49f546e7890240348048faf24d5120624091e504c91206a97909509023c940d586e71f6648c4761943b25223dea373c1ab24ba406ca6093271d85120621d9223140a3b0c7d980290a824a120d5cff703563c942178481201a216423c8f7b1c5209942e7c149097e15045ac44819fee06ac79284390a8e115c4319095006259940438265028648247fb84390a8e115c43190a928821204280858f00624254a1881bf047a5994132808710ca21e40d58f25085e01941e98e1b1c2e3dec25d88310bce156c317901f08a2538c329832b0eb214740e385cf09c6138408880f30dce1c2459a8cc31992223c20383d9113a16bc45e8cce8b9f10bc23783dd07c6173c920840683574ce47fb843907a606ac806854708ae21949b691f50fe23dec100c06f00e612ec00188310402040a0d5d3391fee06ac46b8ec2835704cc99c89c123ea01cc8e280e908f203040d5927b1e414ce67fb843927a612cc21584791c524ce29e9cff726db10e44d29339acca0992948c4c708f250f48d4816b12d149b601491c9849a50c28dac4c127a542ce018875908a2405e3278649047a163c9364b3980522ce280ac43f2cc93dde11f84490292495c99c87dd001a02326e0c03726d9315e22894009007200c4d285030106315c6de8f5f1b823dec7bb811101d202540f0917d202705640c35009934a12ca7bbc21d1eed3fce0398fafa3ea16ea1dec4752371020e1328c571f5e08740418f2103d20844b118e1d012a078412a83bd05293ebe08a8f7780e647d443286010161020e08a8025000600140418ec29e43087410a8fb281070874039890b0fae1f3c40790d301064cea62bc28f18ae17d40128ea9085a4b444ae90b301623ea42378f5f0a8e10e408a84bb0c56138a62bcc570161209e0008005104d315e000854708be2ce643189cda12a52da460c45b08de4722401c43f047e0854b2693ea84cb02c446091b5202e09948048803202a151ca1f8863212a4b4414796931fe5200e0588265201210fc4e68f211182116443291f5167201cc088811510063dda59cc9cd2d1509964608265239a404a132c8c10b5e099429d8479235204cc07484c32a4e2ce2132c479085623041f185672936044405892911fe650fc43190a9288211fc84a909b10d61efc2d780e9018253a457b8555038e1b3c2de81d110e249ec0c28faf04ca09a40d68c56a93702c44e68f21287e)) (q (ReplayFast.packedGroup 6 0x4c7e0238d649ac3197432a865b214e3584939c2d905b658cc9ad803ca40310ecaf24d6193aa025c6b08ddf1b2a39946b2802522e61f5c3e788b1132e4254abe840b22d6112494a870d1c96390c058823f04e62bb41d581430aa204e40c64d619ac236dc6bf8d4f005252dc84a886322f535866b091efacb235626b0d20123de3584489c031122548064468027122710fc11f88e12afa1f740028912a3df10fc012957ca14f07bc9944a47948e0ccc52950098a9a01b27dac3ff248a10642fe83dd07be119c90c4fb1872203143e24f6f8b123dba7d6ccd501e62f4a7d4ca7714f21dbc53d4f99899a49ca7afc39d064d3d1e37d90ba9e333c643858f149e471eb43384f09887e4e3275ec42700453aa621280229baf106c21284fe9bab1f649154dd183ba4e6250cca0f14a203cc50c431d871a0c7269fca1114261dbc5074b9f8ef61dc45cf4d0380fa084c78a48df91be4452376c6ed1a0534ee20a960494e7066434b4a1b9d3a3a240898ebc942b020c08c81171de914461a289788a0f105420b85348a0b14442838a1b0a0a2852285cf9704c9141e283850b14e530c61cc8256974308649004b8b8eea2e82537cb8717121dbc5c54a178076113caa849f7913e164a4bcc77b038d24e67808f23022e3d1a45dc11302323e62401c41507f1144653d8a6f0a22285a376c8bb1a091ac64a885b71271189e6188d3f1a750e4e1cb832885030fbc24941c1838a0702093c6ed0fd609041c94083824e46cc05886b104ca0a047d692911ebe020c8da8ea88503020c7548f09016200943588265087614f422b886523ea47447af806f0222218c84a89450422135409380290da2021c06d81430312061c88d85570f5a1e9431382808d6302c421f80831d5226947af91e51f5a049c8d989791e11020e05886b1010647947d6408381064abc78486b11ba2506443190a910ca21e4093854701d226944fb8f5f09760454271849d080251047d4408390064abc78486b11ba2506443291f50a0615442a98fad134a3d7c8e88083080a19ba6e8c6b11006049ca0c8dd110c6154c85480e92342018c4fa80372a263ea453384a3288137460938a630a8e3eb48f286b0914f11e42b14803824e299405888031f621ac409388a70aa6071c3678a81128703a4a7490d913b64d4a453c6b110063ec4093941914ea218c2a390a91f5a13042008fa9295a42042288fb49007101409381ef29451c1e469938728811ac60588265202a3ea420081272b1919e6b2e90088c3f191412c4487885e229a093c1270c3e3eb4243886510c647d484a90a9016210fc0478f090cf23ea41e9909b202a140413289a51ebe12ec8e8882d100618bc7da4679824e121c43291f5011e3c2435880730cf211bc99c46b1824e187c7d6808f1e1203a408881151ebe019c04f967d017119e630f8fad090e2194093808f1e1202c42a3843f10f24f842718143096a12ec88d8f5e890f02c430f86011f59049e0938096877b12ec8f794da8407152438594da824f121c84280b104063ea4093858b00f9049e1e990850ace187c7d683bd1f6a4eecb058863042254c44a381271ebd0ef621c861f1f5a4fac8429453085e01946eb8dd30cf2099422883bd085213242659274877b1adc6eb8dd3077919e621c886507a6187caab8fac8ad3573c9dd42038162187c7d68487210a159ca29846f0406099429f84b72836219443c893309c604444a392cf0422429c03e4203889a02c421f8ea90052187c7d68487210a159ca2986b708de10bc0328dd71ba6151c9f5886510c659444d2847510f224cc405909504223d7c7b79431010e12ec03e84e301e6182c10193de890f02c47548029085e019430f8fad1bae37546e98dd10a8e10fca1f886510c6594443c8933101642541089431010e0e4424383ff1f6208dc03e824d0bda3ed4305860d0ace15a42b5870707c634dc2378475268612d441884e300260f54106867901e6250a243c42f090d1a7e26292748c3f4c7c78480b10c3e099421d8137128e084434f823700f91a7e22c85ed10ca24cc34f461f8aa24c7c784813d08f2486c260843300ca04f48e284790c3e13e4a9e854f0de61ac28dac14923694c7e058895b2662100498f8fa8a6732574790533180d2025a997c21d12894c7e8f2901504c94c6e84a882d010e12d49fe531780624ee2985c445288242cc23f88858846357a28cc5192b2a221280bc031088a405a958c6d921461aa4310529780264cfa947c09f1b954a169a18668838307040115209867a0d3a80fc4830a8612b27f5c00527bd3f9e31584e89fc74da422c48c788324ea2048c69d266e024446348a7914e514a7edc24d249534de23e902099db32d41998cec986b17b442bc44110ad0a6e9e7829a986334dc61885b1186934de2db85b51a6d22de17c869d116d0fce411802307e6035c24a4fa3838e0c5c7d14fd1896e112401486e69f8b1c4cad44f6fa69e4c2a036c06d1fa1056e2668eb9263a056c09693589d6f11d44e5c47d1e3901b64e5806d046e594403649cb80da59444e58fdb087e3fac036821108b221944998233038e1c4c12e49c58e0a5592040c13b01010ee60ab81592a4501b60368fc51e32272c7ed8fe71fa20ee475b8405203e388a1dcc445138901b67f389cb1fb63c647e8806d1fc6151c4d28f6f09760454a2b83ff0b0e) (q (ReplayFast.packedGroup 6 0x22a484a82331afe09bc08a8db91b9a593c4d28d590286236c6f4426f85520a9c5978b23164a22dc59342598262020a093c48701f2377c02385ff0cd616bc4a0868f0d060cc4093836104b237943a18713059109666ef80470bfe04dc11d40f99282121c2e980470bfe19ac07c826f04b10b265f98c070592308a1b0c2a9054e2f945f18333067e2f9c60382c884df0cc408880470bfe1a3c341826f058a36cc09b87431cda3f14aeb42c5847e5222137c2d905ae10f412094b304be009c4b889ba84b3096409882411c3d096608882d905ae096470f825f17c2522c50f80771b0d09663b682d905ae0f2412c82a9054e2fbc5f0896317d60bb41ba83b32c322fe207cc5af008e049c2f680f8824f0aa41538c1921fa1ea41648127067e0d14591412785520a9c5fd8355164903e62d7876d05520a9c07c812718162fec59287990f521e8c3d68c171826305460686e50d3a4cdc26e94f2824f03e42d780470eda121c3d0883b04de0d8409382c5071e175c6108799187d09be3b687050f461e343cd860d12ee309461088a90d424cdca3288de824f03e424387a1107616bc3b68361238e1db42438c2112f6210461e83c90f3223543758e1f187e1fac09388f129fa09bc991881286c31db43d487930f4e309460e83610ca2235241dc5af0eda20dc41d88c911ba4cdc1b0884198421e8c42043618eda1ea43d38c07183a151c1b048418eda30845978c3d0f5a0d8426e8c2c8f430a9c5fe83c9108103e624382a9054e0eac07c8bfb0f420dec420ce1f05b20b5c153824104b22faa3d0c3830eda1e843c6879b17fe302460282f907662104328c7eb0a82445207cc3ab0b5e011c3b682ed0ca20e0c1d988451082210c8a288c922861fac444933701f21c143c6879b0c1a25ec61f88a90d42519488a40f9808e1db424382d905ae0b3416d82a9054e0dec70f843d12de47cc1b0940b12fa2cc46de80f9220125bea85897d166230f488087a709ae30ba328c3ab0b5e121c16c82d7059a0b6c15482a7164a194460a837b12e6387c8f9843d12dd25ce15485af0ca23054176876d0aaa30344b98793182e150489c88ed279525ce154876d238e304a4b7c2a912ea137426c93948ca30bb43b6878d0f3625ba2e9c9410eda121c15482a71cc2174c4ea866b0bd216bc5d483ab12fe2fd460c80b128560dec721878d0f361834454897305da19444b7cc17182625bc9e5465185da0e0c1d98845108223243f5933712f630fc328911492e70aa4153897317f63014604865105f24f2c476911498330aa41538c19066e58f260cc2a9054e2c8c1998b2497eb1a3c341813101622fcc099874292ff2ea41d584871cc20aa4153870512fe02c41bd81110276522c6ca4ba9890e174c335894117522fd42ea87a918312fd62d780b10eda0a9c1e48bfd238e30825d4c94117ea2ea4603c7a90f36308a5d4c9410ba6121c3358bf5066216bc347868305520a9c16490fd184630843d08743183a13d42528c1a85931db415482a70f321e8c3d68c41182a301c61e8c2f067a4cdc59888c502c61fac1648ba897eb2fd43d487ad05520a9c6b08bfb17fe30141a28b23095605d455d4d61867e0d546068c13164a05d42558abc97eb0aa41538bfd067e302a2e9c4871cc2250433085d31ca52fce15482a7234625fe15482a706720d2c5fd45d3890e19842e9868305b20b5c166824104b22f845fa861717e616c436f8bf69283121c16c82d7059a19b42ff80471cc2377c732825904822f8411a83d11ac202c2243c97f090e250432c8dac928325044ea4d61875a2fba4a0c97f128208a6230822919ef0a44aeb4941890e358416c82cd03f233dc6f68d6d1ca600a421f952b0ace476c4a088e099ef25fc2438d61139a46ca4f6c68f0d060aa494390e1026a04846f287431ba636e4389918e939b0b3416c81f9139a377c21f84592a5621942b3937e939b0b3416c81f905560a9ca9581af0ace01dcb19802713da35948ed89cd115127b60ea89ed2a2e1f224f6c2a7055a5252243c97f011e435c4f681a9090e435c4f681a92c660a9c1ec805126a527b6b19908500a654aa243c48700c525fe67b91ef047e27b44bf8e2d0062111447594b30fba447c8fa880b13aa5804a2e497f99ee36dc8f789ed05b20b5c131825712fd27b611f8047087e17b4abe8005000208244c6d08d286125fe01b823f0552586c4f6806712fe26346e28317016208d44ea938d0ace38228f7cd95125a011a6dbccf71b6e36545208d4e9b6f33dc6b08db7008e4c7c9b48e529b6f358467b82cd05b2098c0fc936d271933de67b8db71bbe472e8f78d7e9b6f33dc99f89d50cbe36dc4ea89991cca35942f6802522e64d548924cf7a67e2754869865f19ee27546dbcd95087e36da67bcd61059a1a0c32f86db133233dc72950d39bbe35fc21f91cb1bb2234c9bd886510c6202c84a934d1b9a434c6dc51cb806e1004b0d89ed07be019c2b38db90bda472a9c6d1db115222cc84a90c5232e209ca2e5387847e476ca7f8270a6db159ca955369847e26b29acc43b12bd4d563eb870d116202c430582270ace537a99fc5ff0cb24ce60238ddea23f0aac15381d1223e06ba998c1f92a5533de73289d50d1e1a0c15482a72c46089c144873d01621c343678cbd19c20ccc67b4db78bda36dc2a6845510ca0c6449994e11b0d) (ReplayFast.packedGroup 6 0x17e32e81f5012a489402f49418bd210fc10e824d15ea0014000898d267523fe1119305115222cc84a9197216e0004a2e4403806e100c03048e5a73a4b4a46fd4c526992326375831c916f0524a1d84bf151522b6688943a9077070c41d81f8857f49d415f4889a71e1f7243dc0a1027e0af423980be908b0754a584841931e21ec94e483b859e097a1fcc03b0b460fe23f4d1ab115d1eb62a389448f471d8412a86528f4317b410d91ea8f2742548e4474b8bd21d2a278c47709e11e362c58eb712b91b96432886323ea202c84a882700e11a8610a8e7b20091a56216899b1c3a3dba0edc42d12ba162c23e847504fa3eac0cc86290e461a5a051c0a303b51a0e18486da8ca30e748f6430f8d5a0c3a0e0c1c100c114be265852e8ba70dcc88e42c785ee1fa4163448785ee209441087c1058f210c16380e081af035ca11445388ce4daa213c21327b10c6e97684330b1625749ce84f50dd10796237966280bf017c01a80332ad5017e02e805f03ca424a156c3cf1c15099e2f4844b10c108a60d5831b015308a44cc82290152390cb13962303d254ac4ea8211044e159c05885ed02321c4c13340a980960aac15382ad12b611e4b1580bf00aa014448b80a887af05e4679431b835623fc114929f133227546b28e43004a48ac01289d5054e0ab43e987d51bfa21f4a07926903a2036caeb80b9044e044408f80b11b8a1c4c1de4319804a59fa16bcec310990aa62418d20845308a4a4f8d948453527c1148d8f2462353c15382ad05522194a1f854705ad0aa615382ad05520b5ea198d988553151c16682d705b60b6418c8d79097600a421f8d4b008e012c34182a9054e4e4c0a1814508ae218c84a8089084e1b7c9a4824913d20f5c1ea89a9133a1a74179831a884f0b3416b82db05b20c646bc82291b1e0ffc02582a914ca33fc0bd8cc4863300a421f896d021e36646cf831910f2109c0a18087212a55ca213c96d1b32043c6cf84b70a7e011c15482ad2c9e041c9538d868633043c6cf896d2742366212cc40508a508a61f2804b0d260b6416b82cd05560b6c15482ad1c1e16a4a4f8da7045226ec75e842100ce27944d38d790b220c5c6d98d870c9a089c11e96231a26353a114ce0f293e369c023869307ca0b642d4843900961a0c166869505b600f4b1181e9042254ac2b384930dbe17b43058c27116201441ec886b29ae2bda0d5c259035635640148d7f045237b415582a72652161c0e881b5042247da12cc2291bda06ac93942298356377c02385ff05b20b342d781f92bae084411489cd13d908a66ef85af059a0b640d581f92bae08448e541ab835608a48ad804b084e26ec18c856704b254aa18ccdd90ba60aac1538319090e08440d745d39bbe17b402344879bbe4e040234427a14e37b411481ab00960b6416b842713ca095c2434319a14e37b411481ab00960b6416b82ab055a095c18c89bb1d7a2794243c64d0ba50c660258259809a014c53242298d260b6411490a70b5108a66ef80472c6a35fc10e90d283571a4c16c842104b2586c0d5944f045109666ac8ddf06323764227802904b10c666ac8ddf00560c6496a8de88633377c228825984b24f12114c4210096586c52181ab08a2096464785d3214e37b20d5c4212c3637644dd802707a6377c0238de90bda234c94088651b724fb44b68de4809708a424386511be20c646f6804b0422087410d8d7f010606ac2e895d68ca308a43288487890e1a84025821105560a9c37285d103691b9602582112bad1a86114804b04220b6416681f92bad121e18c804b0422575c0f78487042e39d2243c3190bfe011c729431980960c6410a8487045219462ff9338890f0c64114804b090e08746f84487863201a402582232c950c662d7831913aa08a4025821105b20b3410b821b1afe020caeb94cd03f10c662ff8047009608a46ef8d95042646bc05842858126435a114c04b04220aac153822903d606ba114c28513aa121c350865f0632012c11486510436361a350c66913aa0f3c0258211055208a4328821b2be2361a328c21d0095121e4ea804b045208746ca428580960844b11929e8417011c7164127824e5502025c487050a012c105962d1b29082e14284870ca2012c12685ef2c4e07a4b1189d52a56089c2b380b10c1622a486282090416001418b90f11b8a25b472145d7a0fe45ca243c04b0ca20a142eb8d951aca0094350848705b20b5c130824d19ee289a350c44b045627542f4959a850b1944023804b050a159c2b44285aa560a14a6f4651890e39842eb89991b65175ea4f804a8ba737d42c88dd884b308fc1268df4835708cca6f40f9848e112ca59404b8096377c2438e6101f20744123844b296609c40008029006220546b28e2d23ea58d40388d94809703e40e88487008e17fc336866b0ba217640f780470bfe0a9c15681ab2302537c11d85ed026202e412c80db0e0a183402588ac876700a4a5941ab9ae6356412383b3035515c61ba8190871310f42f4958b212a091c0f890b7011609cca6586e50712584428794e711c90ece9b88046871f15641b0c89d110615c207cc0f9090e4ca488f866a859322a484a928284df0a9c15690bc84b30aa415383c906f5049e45895c881f3121c15482a712821db407c8df51bbe011c093808328560f246f2825906f60ddc382879b2a82)))) (q (q (ReplayFast.packedGroup 6 0x2e545ec8d4309ba200435180f30b89206640c8829068a0cfc5a94829838e01f4385877b1eea2f440798b8290332e5c5ed8c9315162c42400c33d067e2e5a159cc29180230dc559897884eb0a4c1ce879906ce43440bc912d02fe05b48a383a70eca1e1419383d105d606143ca82750566185c30a9123198e326c2888ae1152e16164398ae88a2312ac66142cb97862ef42558aae856718b415982cb175e2f0c5df88c3113a208484c42cb837a1afc31682cb19b232945738c8311860a7c062851085970b2c64f84ab15a10b2e0de86bf0c5a0a7c16580c50956333c63e88c30a230e4496042cb837a1afc3168ae3159a230c1c8890d1146149c41980cb15bd0ace55e8c0d0956304a13ac293073a1e641b390d102f244b40bf816d228e0e9c3b287850c5a0c9c3a6850307a20bac0c287950e8e0eac28882750b0a186c30b890d0a4e06f4159838d05421afc40c89d3018a0b2c400814f01e62ddc2508b808b0b0eac14987470f320e741b3879521a205e40c2817f07a20bac1d38765064e140c896816d228e1d34316851104ea1e14025823b230a19c4a368577121a06f41c682a10d7e140c36285271e8e0acc34c85851032274c062882893a72c3454f8b01161621ce3bd8355038d206656b838d05421afc06282cb1002053c0798b4d09422d3a159c1bd0d7e230c4519475018a032c1598ad28f0b01e430e823a8567230c44e88210d4a0aca13ac38d05421afc10888190f0a09d45978bf7158606fc06290a5241109d62d88275151e12ac5944275867a03cc0e380831ef209d432a8815132e01f4058893310d6117c22c877b2b4520665918abb180a2c245f5478584222acc0e3808304ea206455f8873165e30b43c280f309ba274a55fc97916522afc5f88b09837e436a559c33d067e2cc430a8b2a92f308440e380830ef609d440a89330c2201f430d8617186514462888ba7174a12ac5544511961214444bc8bd317ae2c7c30b8615067a2f7c26e8ab32a1525e634e897916362f3c19e86170c2a071c03e8bd505621c2c559c8250ffa0474034823a92f32acc58e861516422c644bc4ab3867a071c3bd84ab1566185455c4511976e2ec45d98b170c2a14445dc4b09918622744108b09155a2edc2558bb096131a94158833d16362c7c2558a8c95831d9431f83270e9a140c1d38a7915822f6455a84ab17a12b065848c29186e12ac5604b0995b22c3c69c8b09191a2a2c5c64b0f871a0a845d48c91172a2c3c0dd833d01e648240628dbf21492ea65d48b0315420cf40e3854d01612ea65d484ab17052ea686d81bb0956322256ccc79196e2d4c56c8a8b8376436a53ccae519b612ac668436786020d9c1e849d38d460d542e249cd8c92072c32749c5885a162c312471b8bda1f5c3e7880f252e20b217ac1c9004507661c281bb05ea0762339c5f50caa19222b9c6610e361882104c223047e55f42f680050002082484688e08adf15bc3398572931712fc7bb485f8a9655b49504733a9e2506a035c06b1d351ca62f691248db31cbc15e823528fd1a7e11a95de8abf471443d927489db131437984fe83cf0af4a9d897480d7079c0358e9d02323a5c6ab8d5503b708d40ed41e780d63a74276854703cd13b60358e9d02323a5c15e811109da0f24751821d0e0a13741bd831308be21948fa880b1fd601c2276cea31d4e152c38581e79d464634564406b82224c4c42f8e9509da3a8c8e291e50ace3a7c21d855f1d4e401c432893300d61844382870d29a23a5a035cea3022201ac11281e71d2d157e8e2842b08f2355c6aa855509f2130c34f44ed90be3a546ab8d55086213b47538555079e3434b4a866524f21ca4396841d0846130426287d10abe567453c864d04ee0642276c47910be3a542a684311aae35547148e9f283a21ac43a84ed1bae34ec875895a89db3a84367876d08621c1439987830db21d2475286590bea341c69589e7080e13b4901485f9aae355496c8ea30446471423c842b23ca48342b3857d1d3e1f44a0e89c509fd13ae6958d2d0efa33a20f3ce9b1d46079c74a822312be10ec8b5842b139a3a7a0f3cea11d360f145458477131612d426084c509de13ac74f843b0a825074431886710b6217c0f38ea713a6567457d865f0f664ecc1d1818d051650d24e9c18b0286454c28b86df2b0d079e2a0843b08de1db436781e713b633ac06d8d310ee6553c0c5498b9d362a2c23b847108563a846ab8d55164e3a9c4ed854d0d9e262c74f85511a5634044e986692686101a593c55529dd262e7508e9b1d465074433885f08de355c6aa876d0d9e407c4ed8e99044e08744c5928518dd2a2e751842b151613e427f85510e0a3a7ca0e8af7ac2e2192545c42b1aae35549074a798aaa1ed4ace959094ab062c8a986de86431a5c190837a948729e453b877d14a91586215894908e211dc70480370802107421284c507ea586c2b08696944f18fc3d94a1fa146276ca2149ed88561014a3183dd0aea160c23887d10e6e13f24f4d0950bd220b400690b693cb1b3c80f49cd8e0a43521fac6c90d8e0fd24d4d32b0c41267638293fe931b5284043497f9a6634d43be8cee92fb1684aa5497b8fa211c48dc93d492ef0c0418281b292eb08d413e49738de6460a4b8c2dd059e07e241cc38d11e2053c400883892df0cbc1bd496d8982541a4b1c4cd0211) (ReplayFast.packedGroup 6 0x2a341c581bf05620bcc1778aa5061a2a3a158c6bf0562207c44d87c50b2e030c06583e5092e2a6a15ac5af05e20ac440f889b09560ad40df81cb117a2c7c1a98b1c856b2d1c2ea8b40812318fc3cc85ff0c2e187432a890d0d0624f44a9894b12a226dc0b385b101210a7e149816d0502190c31e86450c7e0614362804b0ebe14c414f84670d2e0ad430b861d2c2a007c486407980ca01e448642b58aee598214fc293073a1e641b3804106d605fc060428185261e64020866d0cde08e4977809683731a94351869d17260d4c5ce411d803a02e208dc293073a1e641b3804106620dac1b680c902da06140bf811b153a2c6c5c48b4f05662d0c178838d018a0a8408e881f1042072c5c1863f068e2e1c35d82490f79046e02083c3030a05b406482a105260e743cc817f06da0dac1ad833106ce1b1402580c102362ac45d88bd505660bc408e86eb175a207c410838b228623c44088fad09462f2c0dc80c305d22f140608467092600ec13a82812226073a0dcc6bb0f7a2f140dd82751749046e149839d0f3205fc1b3804106d60304237818501920db4198838d01e606e45838cb513ae031414f87fb0ffe20dc08d814f063a112425b86ef273d0a7e17891450562482434e8d27067634c20dcc0c901e60a4c1ce879902fe0d9c02081850662232441b914503722b5435182b48373451406486eb071a0a4c1ce879906ce010419883c3030a0a8406288390a063d7c9e495590cfa191408e8cb118ee06fc9e1883519650476178950a819305b4020836d06b60cc4149839d0f320d9c064811d037232945e18ce1053e0bc4062950b103e20943e080e1007e0acc64181cb19b618fc3368239012d0ace149912083971afc15941b9823a0a4c1ce879900820d6c1b381850372072c34c867d0d5a1aac1d387650c5a0d541758c9f094e3272175c18500820d6c19882eb06c6137440f889b117a06fc63e84a718f5137617882b086c71e642d7909e85d70bc414f86bf18fe0ac40df82ea86ab1ab45de84a71775072e3cc8309106906e61848799073a20d433e86ad0eca18fc66884a719950476020835b02fe032457386e115b90326149839d0f3205fc020836d06d60d6c198836701920e9c3b2862d0c7e06140e58ad1152e2ba45668ae515c20bcc3bd81bf15ba09d455e811d0b6a06e20e5c33105fe072c13a851083971aec0e58bfb175e2d246538c751942327c062869b03760e442da811d0ef619dc165c8cf0da9072e34e829f0d760ac440f81cb181e2e8c5f682b3837e3ec20e5c69d0562207c14f86bb03962f0464081bb1f61072e34e82b1103e0a7c35d86cb059606f47d884ab18f906e633a9337119a164a064c04106b60a4c1ce879906ce032417982ff15a103260c280c8823b12ac08e8ae4819301041ad836b06da06e4149839d0f320d9c06481cb198609d62ec82350ce1072e19882750dc612ac5688ae90d3a0d8a0dcc9a3095624a2064c6f90df61a2c35d804106da0d6c1988293073a1e641b380c90566334464f8bbd15c2171414f869d0372072c1588c7d05d73ec440f42b38df21bec34584ab15ca2ba42e2877b039601b411f8acc81931b8c365804106da0dac1ad833105260e743cc83670596032408e827589562a5a08ec4ab157a2b4457485b50d3a1dec26e94f30da9032637c86fb0d7601041b6835b06620a4c1ce879906ce327c6068ae119ae0a7c0de950b0946207c6668fb118fa1914aac866d0a561874214404185260e743cc836704220eac1e8879521a205e40c2817f02da0b44175914704ea1b8c37888010d7e032402082cb023a327c5ae8c0d15c2335c14f81bd06aa542c041881f1f6202c48b78272823b1afc08e8b4916c62a5c592829f0d3a1dec0de85b50daa23147d8861f167d0476255858515a1010635f8ca515ce304c66a8bc316c2338414f81bd018a1a8c26e83552a16020c40f88250f863ec43e087fd11ba09cc070811d0e32205402096728193200413a86f90df60a4c1ce879906ce43440bc912d02fe05b48a383d105d606143ca80c905661e14aac42b38df61bc437185030ebe1afc085866d0cde17fc30b861d0b5e13f41598b2f163e2e445aa8aa5037a15643528873113215b2159c81905662f4c7d68b05018a20e240cc345067a32f2159c1c7016222742a580f317ae2edc5ef86a52412505438c40c990020a4c1ce879921a20d9c89683d105a209d437d86f90de21b8c0bc817f02da061440c95590566140c8a3810b09fa10a4295825f105220cc46181c701060324558877b1571032605880f310723df444e80c92a51230e1a2833d15b522760e380b10a963dd2419ca9b093e2a72414c829095620ca439c0c528e920ce2518b74905320a486d84ab09462f2a414c1bd037e12ac5f848198df21bec3c2480185260e743cc90d106ce44b413a86fb0df220043c2c6430f0a10a2400c293073a1e641b3879521a205e40c2817f02da0f44896914705a209d434586fb0df2171453c86f12ab2140c12f8829100220640e395f9016120a65da8ad91801206640081c710322c0c3bd8b10903312ac5e88c2919122a2c5c145c58c7e4f242d6844d08520ace30e866c84eb0a4c1ce879906ce43440bc817f02da451c1e882eb030a1e541d58327074e1d94281874d0c7e1e1413a8a791582159c30b861521aa0acc40c8d29196e)) (q (ReplayFast.packedGroup 6 0x1f2e27887ca91e3316c02b8a3291bb14a419348d5a7762194350d1f510161a82141c24d0bde0a0a467c1c90ca520a611f8828919b24cca81413d92b604f420348c9887e1f0a461c4bf2cdd228eacb88ea90530c5c25f814922f21f743f8880b1052041241cc5ed08720f4c22b886510c6202c9a493ed212a42a410684b9269a51040658838913b151cb244899a776002e43288631016425485b800b2a8d22164758873a12a218c30045b58cb616d2436d13710c520de2fa8836907f1c3c2a594a7287d20de32b85b4906b47fc25d840d107d20ce1098317047e23ac3ee87f1101646f4414c00f040d207e86192548cc311bc4c941e583ca18422e0c701065913e625b853f09c909de206951084631984969413d8cba43848e292a312b6170413b95b9027908b636395b8827b19741168231086604f487091c512b611e413b85830aea170432084f90fa213fc378878f0e7913e627c88c7243633f43e84819a6fa235c21c8459043201f41089602902322142da4801898611c4a2c47fd89824e922acd2a308f204f49b291c486c315641b094608ff7202c84a88268ff3151ca94467388a219ca3f6c119240d1f66389860d231655b21c3c029087e218c43390951bfa0224043940f070e49a23e2c19903691f0e22c88650f7b24cc3d044df823e137a3cfc1490892045484b47998bee4be23c2c06709a24d0a35bc6b723b91d962f684450b0e08cc8e280831fa60c5c300811724ee218a399d1c109c11c66812853d204d1c563b98777150d120626f911b09a20e4a19ec33f067a2842193d1ed09020c9a384c43928911be653e85b715011bbe1e984b724511ba651387b88dc3319c63285b317d10e261e487b8824f049c4358863132e22e41c446d588724204a1446bfa95e180235dc4b70a7a4e7a146c057051a07e2355c4bb0dcd1a9611f87328ae716042b946a3862e42d20b9c17300c11a7618b8f628d330864041468d9f963ee42c88fce8cef0bd432446758d861b143d8464585a60b8c0fc4597822e165a2c2c26f0b0915ce2fc85728c7b084cabc461f82722c9a156c65f0559185e2a7896c863758ec18d45d9886a1ba22eac42d2745173601d94be85ff1aa417f43f9889e0fe22e2c0250fb116d622290b28b3b113cae34597a18a4ad22c2c09522f915b610e95d08a57106438443978a9e249a1acc6c32a6d0c061cb830106b20f42293c5d513b5046e08d87ec8a2317b49469548870f0bec1c344f58732577224bd64d08bd119e08a896088870b4487143a7888a082207ec31701f90e36012915487171b1c17082e50d8a45621c3c1bb1f6220140eb40e1885a3dba062c0c501c10db601b95e086d72da4199834b16c50d8e34095f486b71544636435582aa1d321a9c2bd046a04c4ad54347a27a21b49dd431d89762202186c9cd21ba192217fc79f0d050bce0e3821f00d90bbe6378c730eea31a2175c2dd0b523dfa165c2dd0eb6169a0e6c037039a16a215ac449096e1b9a159c98f2ba6215207cc22301f2091c00090c885630ffc922429f926621e42a5870b052756bc94a42838886499a140c6f10d521e2c39e427b89ea47f213ac233128d08e637b8742839f2b1425384ab18c1072e10e91e1245506e620284010b51046e06283870f890326182828307a102464aa807280f31fe4a804041808208cc149839d0f3205fc0b680790ca2149c37d87650c7e012c362804107860e9c1b5818506ce025c05c91f11c36008417481cf04ea07dc04840c3805210fca5a4091a13e2baa03cc2b305261e6402080790122025a03cc23900f219b2048c293073a1e641b3804106d605fc048947b0ce2187408e890c81230104048811b052603240b6818502fe0e743cc836706620db41e180c307860e743cc92ef0d8a012c8f8866d0c864f5c2bb81b90b3a0ba20dcc1b90d1a1d7c2478e1a83731b141938a0d0d2d030e2d7803f0d8a1a0434c867d064e1d94281862d0c7e190c9eb85310926030c0dc81cb04f612ac556828115b509ee65e8281176d072e02595130baa50320dcc1b905e209ea0dcc29f05620e2c0dc81bf05e60bbc15a80f30396053c33a89f70ffd0ad655b951315510ac65558281159d0a7e5888ab505031bac0e5c0f3107106e61c582a10d7e06fc895409182360a4c1ce879906ce0104198836b06da03240b68185054205fc1d582810c7e191431e864300f2024434086990cfa0c9c29881b90396248c5538a93154224341c586bf037e025c30e96610b5e0a7c9eb8aa509260bcc3bd80c30595072e34c82f1056218f4322863f054259842ff861d121a254c49d893512961bac0e588d50e32152438a42b185e2191431f862d0b5e0a7c2558b95168e2c7c35f81bf10e6228c25388bd16e61adc5c8429f8d5a17342ea83e0837318f4322863f0c5a2c5c54a8b3d127a2d4c0df890d0d7e1874b3085af037221cc25588a316aa22f42e68b5083730bfc17d8b552a262c8a048c293073a1e641b3804106620dac1b680c902da0a04322863f0c5a046c0c2817f053e3d7c37180910ce216bc0dc8b17152a2cf45a982b105fe0bec5aa830d16450ac635f81bf10e6228c45e8b5109560d4c5aa41b98f320a4c338863f02fe01041b581b9154212ac5ca85d516d506e6020836b06da06e43cc82930ce23d7c34686450c5a05b4064817f066216bc15082b51526) (q (ReplayFast.packedGroup 6 0x360c7878e810a8e18040f7840528c60f8480a886b10c6105420c8f1110ea425485494e32136140432d823d0b1e01b478c85e1061e11b2384c92d0e0f17dc0ad8707110a3a049778f148e0f3a249778f488bef056c559803102b617e41f285f70bfe24b478988d311be1c1ca1287090a8e21ac0a1847f280e08f42c7887515421d1c3ac806d1e324bd245ec15b117917de0ad8047110a360c78a8601202a162c4ae88631e224254854909b269a5104280823d028611fc2c78aa10bee1d7c6dd4ab98a7e56da55bd43b1e892aceb1c8f0e92cf04c406045f99ade17e44b3919102b640547a98db506b5259e4b3815b1ade3d6421c83d31e96151c22b886510c64254559934c956b12ecab34ab3828617b49a49379096a2abe88d8f048bf3056c6b785f895572694788432382460c8c085496782b617fc0238d6f1b6a2abc2c089671e962aac11586632c262ac6238895c92cf35bc0ad8aaf12ce08ac71c8e190cc61ad42c08db50bfe011c216895d08ea3c724b3cd6f02b610e4ab88966955f2aac1f28aada59e3dcc2034aab82b617e6b1c8f16854b198c15285dd24e1135e2fc84d68bef17dcaa54aa98bda1822369c6d30d9a42aa4c1cc99130627764ee8a7692ab050c4aa4aa78a9a5352552ca1f246d2a8622885390846194a4ecc65f0aa62762284c8490ffa050c23f850926992a7e10880729073001441c435b812a0d6a54ec3cd0dbd2a6e9e79396952f16242bc909c952b0464048488991124d32549c7212735276622889d8951f155c53a4a8da7ca47c21adc1330b0a0d6a2f1c479211d017e32e8263045207d42f1805e917b405474544938ffa212409990ef02ae124a2f5c593117a17ac3054a738e2658dc884485fa53239a2236d0a90a02163ca20847f08a2101497794e30ca61d1c3af878314e6128c840846d286e2bca072c031212a42a404480e526990a7e2a5845b10ca217c981829e88db10141f092190ba24d9c2364a73882e132490c946293470844a6349598446024240dc8eb10361f8a4a5c4b70a7e529ca0d49358e5e19ba436c86d28350dce2fa893708a218a421483730e6a132453981b48b9f40547b3415b8b9e252c114815b140a438480a8deb1269252e8f2815a8b9f056c21c85cf287a050c7f145cf8b9e00fc8c8815a926b15640c092348b9f24b449a815b24463a8c8f285cf1dd124d670a815a924f0f94286c42f124d09d632b806c82b7527c097827512b2252c217803102b6019421c83d3128e0844b1c81ab1fae379c46988df278a3f6c2f687070e12219411e8fd91062163c499850d0c163f4c2b39661126e24d24acc27502b610bc8748fd5129624b4837494b87ca10bc0ad8927a55e582213ad2af04e91d96217806507c624a423785fb09c612d4214436192963daa13ad49f02b60f94097842f23aa251c2b382112706056cb46827500624ee421c96391fd2116421c83d310ca218c84a90a92136140411e858f202a3f7c4d2966113463daa13ad2af293e5a340ad84392c7e04bc21c83d307ca3f9421791d5128e09d42b3821101061c4c2f695110c1e3da445489a513623f720add49f06c251a4493876506c204bc13a807d02b6180480a886312b23f7a0adc587085e0f8c2378577008e01942818451126e056c25d81171bf5249eb468926951740547e949278eca10bc02383611fae39ac032896d126e228c835459988a224dc493873f0b324d1a3fcc417082a1d840ac85388ecb527c3b2415182a256b23b2c3610ff224b40978a8b128e10e41e98601202a21944319349212a1d9425a934d264a3d9a545c601025e251c108886510c624cc84a90a9269a14040a1858f242601b412ec70b04b9293625d8a4c94f311bc7924a4d8e26464a513c7132b5e540a3fcc42f06c2019449681ab1bce40543fc8fd292db161c2bb8928926f11444b647f98b0e0f8c2bb84511a6e11d449491b909af132c2144361926e135c1b09241086a41c4a4f88851fd10d8626b893706c25a3477844d7a93e1fe4097808f144e096c99a824d0fba42544fe8ec310c6135cad247f9926e0d843fc4a27926e289c9208435068e3f5a513c93706c25a3477147f9ad1a3b8c3fc8eb2926f527c1b08d6f126e10e41e9892d1d6a490420b808f01d204bca4192ab0106006401a951124761d147b643619ade46cc0498a2706c224de4968fd886c3289c8d980930b5e10e41e98361126e4054a888fe1134a3db21b0c36111a5289eb4691b30126289c52686bf1fad289e7f4888520e11fe601887f8941b3ad44428ee493ef197c84549d3846a40624dbc5f50caa38324d1c5e726f104b6096808286c321942f6893323b6552410b871110c642a4432880b06c2381a4bcc41d0846451c329496d899617f4214415b885e01944948e7102b6373a49bc42f126e0204041496791d63c5a09dc13b04e92556a1e8f0492a7256c97d840692a3497c43b494b813e258c7ef493d84ae1902106c2a1041924ee228941322cd24d62fd8929a04234dc92845f38be620c2493c4510de61144a088923a17610a2472c23f2c991eb61ec88e4853b089c14e428380620a0a3d4c21900e516b611395cc87db10e43d643218d8e1b0c2f040e5828608f41f640ab880a07bc030858707c202cc4b380ab08fa11d407280b5032e06640db85ad0476177c2f0866d0d861ea43cd832105d1) (ReplayFast.packedGroup 6 0xf4c15e94f9018211e41f644bd844a3fca1f6c93315924d2470184d91ec90d1e05580cb043a5142190c2bd026202e2151c0cb122602aa094c54710720fb2081c42301c902ae08180ab03d2487c04a80e9245a018c013840527720a8c08186bf20dd02ae05591cd0546040c1a393171fc902ae15181030c5a011c065815b07ca04a420281ef0b0e0c84a3183e10836105c05591d72612084415e82bb016a02dca068e27096652f2094c2a3019604a425e906f022a04647d0825300f912f609481110546040c316866b019610e41f28591277200044af8211020229fc682805700aa56d479041298546040c0658439025207ec7f242a39ee64b6408180cb25de12f41a39317054512f64ae847d08ea11bc21692ef0b16040c02380cb087204a40fd8fd51bde3eac2a385f30b71117608c808285473f5408a811905450d1e1a3810286c3025488741fb842a42ba094c0cb27724eec00093848207032c0948f730206487c08881e9012a03a4438806307b2567c0fd410382523dcc0f48361020649ec8384103808e04a47b98361019639e404a922d03c2212c80a86010a8e41dc43289a502b247d443c87f11f4a59dc039806f0976536c03e80030686040a1b0c12903d249ec1b0413f844e04fa1b0c04702523dcc065843906c21b2436386c51cd640543008e7110c64f8484a8143213608f4550436183d2025491681e1109609542ae8294854308647f94129808e12f409496391fd104a602384bd019604a4b1c82a11fae47347f290151fbe142450f867100da1b3c2a685511a550a8608a82a083f701f42598119134a40548354129808e12f4065845d02523f5c8e68fe5202a07ec7ef8509143e19c40368f210d9e04e45cc4129819604a479081fba8a2032a094c0cb08724054300886510c64f848fa87f1212a050c039806f213607ec00192b71ed604a41b044e9aa3e36ec9e644bda5b212f44ae846f085a162c06586732c723f640418df70c02151c08c886523ea21e423a847d00e613a47d5821126ad19ceb1c8df703b512f696c84bd085a032cb1c80830ce604640898f65202a4c047e94673897a58e404180cb08720be22fcd01520d112f62c584bc8bef04643d445f38e0a3f9a106c20d258516e6314855d8422024225ec13112ea0af407491128937155c4b58982892703a4249445d92c2032a1f5c11912c10be610c8090854304641508f6a85473da4150c08304a703a4a7c420d926a4dba102c5b90aba1b4a09fd481027e0af4a9d41fd917254920eccab5010506fe151820c81f71af4360914c81e312f42f940cb8196076401f91908197234c10281d9005600fc0fe85f901e20f940ad843907a6219443190952152426c9a694410a0208f40a1847f0b1e094c2288aa10ebe1d842f69349263614ec06589a51dfa0cbc07d80f5037e101c32e85f716bd06fe525817b16b5032e43185f908a20f4c0ec802b087207f4854944108fe17b498d853b0a02163c84a909b047a4d340a18aa10e8e03c44ec80cb072206fc435887510ca24cc102862d02b64de40a787ff113e0a84385878327ba1822150c9a51e0d094e7a285ed26924de425a911b1dfd081696a81d983fa03c413182290bf2056c21c81d9202a081404a81e90062094c1508451098215448b3835a85433d542f6845d10ca4f14499823d221e55541324253812a14242aa865f2486368c912825321264a4caf99239024a454a102c15b03b24054745855102b617e40ec90151d16114426086d483b340540fe80f102b610e40188205012a07a417c81d91e9a17b422e8865278a24cc11e910f2aaa3c7a0ecc43902b603c42fc81fd0062081404a81e9202a0be41f585ff04c618042a3886b10c621d484a90a921364d34a208501047a050c065847f0d82163c8878aa10e821d1c8a3849b0e16289452987830f0e0a8436781d8893707f421c87c3038d0fae7a293c50f8608f4887826485f303c42fc84390cbe490c11e909b0fbe425442788632882115c23f853b1022056c3008f44840b40540fe85f901e2056c21c83d31aa2353474488bd0bda11442a3860110ca21ac431883126f221d484a90a913b212d473f909b269a510474981550492092c23f80cb0e1614e40a787470ffe1e0c3c382f90fcd07f61f281fd26be056c2fc80f103fa0a3c7478095239a3d5c80a8f510aa214247ad8a1f154d07f62fc80f107ca056c21c83d307d600fc24d8f49202a18047a8886510c6114484a90a9134a426c9a694410a023c0c11e814308fe163c9bc8aa10bce07f410287610ebe538c197865d080e31341458a4a8bef293c0bd8cd2893703c414785f887d703c413182290bf2056c1478db11d1e3d2480a86011ea2218c84a90a921364d34a208501047a050c23f858f15421d840f040f182b658e41f585f908724054788845109821544284908101e201b2236d20d2886552c9cd43eb82b617dc236867307d624b478743eba02a17fc0ad85f90872151c300886510d6218c43c8875212a42a484d934d07d6201c11e81430b1e11fc4968f1124262a844d2806d1e321d1c77a87830976126c270467388da17e42fb857702b610e402387071b363c3c7a4895d11d61f7c42783eb232a36ec2c78f450ebe19ca383c5f902b6180480a8863212a23ac78a89b71e2117863af901688db17dc2c385f902b61c1c2ff87090356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ac3bb8ce891d7045c78348df965a2e3c5cc40d581aa4c1c92648d7847e234e0148449281e440c0444829842620a245ec7350c51227e3808328913701b43678fd48d7f1afca0d4885a28e53dc194487182b21d8429b486d8efe0ce40e3483d8ede3e8a41cc121128d066e22785a10aca066c0944275885a09d431042b982620ae21f5c70f07d520de3e98dfd281d20ce32b8556903714b41fe48198976045ca544811822e44da403cecd20463b4a402c1490a7e4e4a3ffd2ef1f7d199e1d586668ff33cf43678f428fcf0c5c4d347a98012425a3c3c45f0f0708544724709a83a4102372c2150dc91c1e08a886c8dab045c43646c18e0a0ab21abc31706ad0efe12a875b077e0a6a35fc86510f22ae21abc213022e0d5cac4883c8d7b18843828ab88ab71abc24784c309fd0dbe11e95930a6d051e08b814683cf47943394193846a4e4203fc28f032651a470a807e8327156c4d2801506de156c6ca8d9707ca4b6403f8581032608d42fb827d02621af40718021032e079c91e87ef0ff1064e00a836f1df64b640c98f0d106602c234cc1171df5156e1b780151e7600541b788a31e19075e01881d686df156c96c836e8ce703a409990ef08f247142478a968bab11bc7db8f628ab7156c03f83e52711156e97d86550bea590c38285d5042200542ad8ead004a00ac0c980710f9e1f4c3ea90a91bfa21f44c780451f9226947b183bd822a0ef22fcc0d70929156e2ad819307ca254a2adc01525ca359c6b2855a84eb09d41f145f7846a0c84010827c8be726947b1419380fe00540c994691e71064e00a81931f8d0dbe977807e84eb1bcc6dd4135826a02c203fc01500fe0dbc1478fc683af565c96f407f87ca570c03f836f051e10b400a8fcb03ae3d8c08a84bb2ce23f2441b806d0a92378c114895d03b611bc058821927e9075e222801526023f2425b8483232a14f4428885516b221bc1e587e502863edc289909b223611bc3a3823d083a12b49b186cf04e901fe1f295c3085a17d400a85f303ae196403f8f3d1df659c479d8451106e405c7a192b10a921b3c04a8a77123614722f9c42d002a4c040eb807f1b2e3cec29e84b716b2050c04a80e9023e16140c341d7885a49040eb45938292207a04dc42d0bea4ab431286290cae026a1f5c54929b50dbe49383eb04c6075c0c9c0151c8e390c2168031088a23844b087df109e0dbc82593011f16044c0c943eb84c60fac2c9892703ad164e00a8e531cae156e4b0811903250fae1f2850d04c600540eb83eb259e0f94203826303ae25742c5842d002a590411a942713b608540ed89d31cce1b3c47843eb87d602c2231c5bb23fa257221cc6f10f1e1cfa1bcc06702e1075e00a8f0d03ae00546ca8d9700621114470881b0fbe213c8ca8f3b106e3d0c1d6819283af36546cb82130327076c0584129ad06193207bd14104ae14dc16f87ee8197019c9968428818f06cc0e4862681571acc04dc6f30e7d00560658129137a005406588190251005605583e50b16570c2d79639019604a4012802b08720f4ca4688d708b20de44af81d110ca218c43381bd042206c48548dfd0326201c022801505f6031c23181d7100a226c04d80f7105a3b0c2ad85928b7717d411a89c4825302ac1f29351025115766dd92e882530f4c21c80cb015604a42ae886523ea17ca2aec5bb01564eec2fb4129819617e44e08129133202ac21c83d307ca4cd43ef884f0ab917e62fc85bb015617da2fcc0cb02522664055843907a60f94432886321521576280858f0bf2157477145f9a59e162c4ae842d0456101c23a847d03d6198c9d345f78c023b922f9c21d251201cc08895ff00d516ee46985bb019602ac21c83d310ca218c84a934d028647d410e9289269201cc25a811124de01aa2ddc129051e032c4cc80ab087235c42dd8ee30be6115c29d92348be704a414780ab0b763b8c0188863212a42a49a69441028611fca1e8ea325be488477445bb82520a3c05580cb08720f4c2dd855d840215740338ea2825317dc094415b92823ad2094c8d3025202ac4319095266a2832094c8d3025202ac065815b07ca219443191f5212a426c9a681430be6485c94782a28be717cc2bb823f1ab608a427485f88be708f411f82290be617e69448e948253234c0ad80ab0196219443191f5212a42a484d934d0a0208f40a1858f0bf204a4151911b12f2137a2fcc863212a02ac33986990b0e17e435ec23525711a6633980ab07ca47542c585f88ce702ac21685f991d63aca2f9d5d92a3e4f3420b846915e217ca2fbc0ab23210d1e03383468be749d48ea45cfa41a098c114858b27122ac411581eb0cc6581c801455da3ea35c41008ea3068e17dc03e4347813e098c1148227057a13a4ac1857d27b508063f891f5022a0802151c06b022a286a144c11500d504a603982150d3102ae1518259054607a405580cb068e1574144927b0252046445d89a50bf104a606585ff188a402c08a812885130d1c08882a303d2234c43190a911be14040a1858f012a03a4916887100c6061c93e83d913b6475c14486268abb0d1c08882a303d2089c284c0e92b6901e61a2807886c307a41b0413f88f204fa1f6c211044a56d404142a3868e0a8c06583ed01060464089850923ca4a442e745099eca269454543ed8156032c469886508720d1c08880e90546) (ReplayFast.packedGroup 6 0x8443b984db0d8a1d9c321863f121a0c9caa586fb08d20ea434b818b0d72044419c40b9a88a02e230ec58b0bea10b431446198bea06d489d88ce8b7316e404182151e3516e610982191e1515ee618864085e73cdc1798529a05e40e479b90410a52071a2a2c0392b8514a608c843b0121147e328890c8a0b025c5324039a8ae00e2269ca1710460ec21fec8cb25fe10c46ae83d106010c460bc818509f90c164e189e7095224c2180c91525fe1544465890f21ea2404481891d10da195c70542b789ea22ea01cd2d925a200e2155c44f006e26dc1fc909300c103b60f682b7078603b20b4cd2b060234b2076c0ed062100e601c82350af617d4155828f0b1610b4312862900961cd439183fd060a12242648a17240607e40b443fd8bea08d431487230e6a1894025857b05aa1a5c26483fc860b25e434b4193860a064a21cd11721b206da1cdcdf912390aae216828f055600e411a85f50b1618a4391839b07fb17d4901801f12e90aae01c82350af617d403392eb12f2133c26882ab1d764cac45e42ab846a0aac16682d903f252021cdc4d308d225721ccd1e32b9658743c08a8886d714fc7aa4345a9d21ec219fca81150a1dbc5414039ad1a00e219ecc5318920ccc626433592261edcb34875b21250c2e19a80b08073162c01c43018ede34ba161ca5715021ddc542428795062a043be8a56832f29441a28a86821304240858301288906263d28cc119560cfc67940d587f203520b4c01f0361058622f80b0823b2a645b28b668077451ca7b90f4807300e401d80b512b900ee08e86570072445c147844f0076186c30c911d0de21bcc00f81b102d24b4487288f9227e05820b4c619089e195c88e86f321fe4b3a01dc039050e00ea0b2ca5d0e2a296c52c403ba5a20a3c08e865700720aec0cb816300760c2a0b1c1892036064201dc2bb0586012c2bd85f5134a058c00c8017007602ec0fc91d712f218749758937217d058e32b804b0af6113c2fa89b702d2113c4db804b030e059418081630d2d0c2e419811c84f727ec5048a01141e284450985b71079070e04f874482d305a40ac815702c60ba434b8489142d065e96888ea82cb113c24484c907fa18fc29c4039a5a200e20b0c06d0426071a0afca6f173e2e2c5ce40d1887e16e201cc11d0cae0a3c068803912e2057c0ba944713b60a3c01c89710366007c08e81b70c3a4bac068815f02ea511c23485f50cae05f42bd8979012e0b7c0258161099636ea0afc28f007225c408e86570bea25e406881b3036e187430d811f003e4bac2e0809702ca2574059818f0752276c185403981a2047c2fa828f12f2047432b844f21ea057c01c90e511d6065c0c78165036a007c04d41658cae012c30d8164832f02cc4ae41658af617d44ae8dbb0aae058e265953e8073057c06885f5051e25e408e8657009615ec0db81b30c3a008400f819725d603aca238469012e00e40be83d105a60c241b58161892225ac4ee4039831e276c18882e90072155a0afc0d1023e43d408e8657051e05840b2816302be070c322815d2a26195c227833d27b606d4a25801f07320c2c30c86f304f50e66227863f10350cf632b85f50c3a186c18584390a52071c26d9202861710e44cc41c382be058c0b28161023e43d432b844f036e06cca23861d0c36007c9758439038e23744ed895281a317d41478979023a195c025857b089e03440e182df12e206dc0d980970c3a186c010801f2a7602e4975846929a60c2c2e0839b073a060c1cc86530a0a14dc1f7833d14d2299c3b78a6a867b071c423833c8a0b12444b585050a16281a1cdc18d0aae0dae49b8dba8617269424092c8838703442fa828f12f2047432b804b0af6113c49c8935036a06cc30d90e5012e0c1c0c3830b0b46070c4ae8dbb0aae194c37d953e81a3047432b828f01a225c41d483a1073605640db81b3012e186c010953b087202e4058816b29a61512068c0d10bea0a3c4bc811d0cae012c4bf90f5137a06d40d9861d0c364394a89804b01a225fc0a186570bfe0dac04b815d22a24bac294851f12a526f6010946e92ff019c04f83b12b591dce4bf8f7b1a621dcc67549b78d9252124ccc953038d0ce619c827492f3113c1c54953ab96297249cc32921ea19f404f891a874b2b1c63784a318c50476968811c86730ce46768cd686730ce41a5833f197d0ce664f8339195109d605882650876264c0488f1e823b047413a8287816e257213ac28f050e17d42278971074a50442bd81b3003e09d2143c28f074a0a1a37cc6f914450e9616c83a49177273412b864e8a8b09940e385452c391e966518cbb0666337a21cca49148e0ce41a58a3e874b0b3499842a7927222ec7bc81152015047696882a70bea113c1d2811d05760b0c14780970bea10b44ae8621016a06240c387a50872254a153c11d054e0a3c14346998d3202c2143c44f0bea50442bd842d12ba09d431084750ed60a1c327433d93fe0cf4500411d851e4b44b12811c86d7071c423836a92a7558c32743a587520e9432749358042065c712411d889e17d4a08857b085a257470482750c4211d400f811d0ed606cc4e6830a924f211c0e348eb851e025a423c84711d63d32423c11902263e7a3b5c6b322150dae1b58b5516962d5c4238b488d331dac34c8f3892373aec08449138eb2154c3db48f19a5e)) (q (ReplayFast.packedGroup 6 0x11d46dd838311221dac37187eb0ea62482028c0410caa2574a3492ef051e025c03f8039085a15dc2ff820b00a215cc06381df00a636ea063c07f007201044ae8655085a01442b985770b0217fc10585dd1b7501460288040814b07bc849940c813705ec0bb806280b310fc048405385c2095c11640518caa155c4b58a74809f061c492818c80834b3c2fa80510cae162c4ae846f0bfe01fc01c820b00821cb44e280530f220a3c38282b7084211442a28059009e034202cc5f500a617fc03f803904160104028828f0f22195c15b85450842271489d822d07820e6a027c2ff018e1be4057804f0345014e2ff807f0072082c02080510cae1cbc2c580590a8a026c2fa80c9051e1cb44ae92cf138a015c02980a50aa606740d3846f0b72245c0b890fb166e063c13a40a5ab421edc3ad89170735026e02c85ff00fe00e4105804100a21c9c57c405b869232b202cc0590bea014432b858b01920a3c2ff807f0072082c020872f0e5a1c142a2805b01362574967846f01a2189c37c80c70392013c1bc80af016e43ec0d188df031e269c19b89b28137014432b891300b3162c2ff807f0072082c02080510f16195c147872729d21b7c0d982d1059e072449e405180a20164873817925d901662c580d9238a17d41478451085a0e2c2c580510bfe01fc01c820b0082029430d815f2b86374402c809a81b3162c8e2807f00720a3c967858b12ba01442ff820b0082029430d95c31ba2155c4b586af01b247f42dc868b0dea28b42d4805702f205b408480f681b3186c967858b03260da40db828d1305029614784630b761a2c37884430b5215ea04dc61b04f2434446c911d0c31016639a872306d20eec3e280a480a317fc03f8039041601042c5805108a20164032843521ce4bb411b891509ae4aec2e981b7259e026c02b80ee80b30144216930112ba4b3c4ed828f0b1617fc03f80390416010402c93890e72245427990fb0b72036430d815f00ae23e206cc9cf1f121f9c0e340598bea0a3c028842d08a20e2c03f803912ba4b3c4ed858b0bfe082c02081610c36057c2a2805700b2026c0b180d911f1016696785ff00fe00e410580410b160144147842d08a2058430d815f0a8a016402b85f507160ee40c341638136007c89f81b50ebe174a04dc42d08a20dcc04d4161851e17d4231868b0de20bac45d415f88a217d40db81b10d6a0e2c00f819909ae248a077c2d505ca07e2028c03900a203bc87392cf00ae3afa077c5ff00fe00e4105804100a244342c585f5051e257496780ef27121c8439c84ef09e6015c2dc816107321b14236863f0c8e273c9ea40efa59e25742ff807f0072082c0208051221a03bc10882350c3647f437895c30a52015c16140ef80a200e42fa89c5259e2574ae180570d5e126a06cc06d042a3cda028c58b0072471428685ff00fe00e4105804101b2186c9da801f0b1606dc88b805101de026c2dc82f30c86155c4b58c5481ef1b847c18baa81df162c4e940d980a2162c2ff807f0072082c02085f50b76271410880c902c225744ed86b3238a1cfc2ab896b0de223c2068d03320521afc81d40c9886a5a1a02dc5f52586189497391d70836374417a812880a3162c2ff807f0072082c02085f50cb208ac95d829725864b9c8eb841b04aa4f0433b4041807217d40af845101a2010432b875909ea0c340b288ba808303441d5815f08a200e403f85f50a8a10b49808d5d0b1617643108629042208d422180d9259e2574020805103a207b406490d107fa0b7c23487ef10e214ec0be8d3f067245c434c40518bea00e40af80d10a8a10b46ae858b0c4218a411a8443259e2574020805b00a21d841e88367261203ba02dc017225a02d402d40518bea00e40af80d10a8a10b46ae858b0c4218a411a8443259e2574020807f0bb2114406c9301122a10a423485c108ba01440be827b054e063c367819680a3110c22880f70ca6072417a81b312ee014405b8162808311440b681850082013c07b85350a6e194c21280d305e9063e78d8f71022a3fc20b2c6590456188a06cc4430d061e54184867f2ac65912068c15f08a200e42fa80d10cae1d6418689cd0c92505c31085a908361e62068c3270cb217d42c5854502be114406892cf00ae0164216838b21b217d431482352602176401c807f06020ee4234818f02ca44c428e40a5814a1a5a068c58b0bea10b4967895d13b61514193865902be11441c5807f0072176415d8017003e06cc05a805b01b2154486a84db022240bc0688f3681b317d43148235260201fc01c85d908d21b743b080d888d340bc79b892701a1036600b801d0dba136c893852102de05ec06c923c857710b44ae893708ba11a4027805126120aec05b901323e111a6ac18dba88bb02bca2240a583da0774a9183b923e2424c24580a501b10e6e0f691f126b9057e0af8657064f17d42c5842d0c41057e96c815e82c340bc79b806d047e5934384415f8a8a0ebc30e82350b160a3c01c807f0bea057c216895d259e1884293855712d60bcc1cd8fa90a3e290a0afc07f00720a3c30e82350422162c2a285f5085a257496786210d5e013c02b80550a4e155c4b582f3064e05e40b6804102be0ce40b080b9090202bc7cb88f7034505860588f1b11ca058219ccf0b08ba3eea193c07f00720a3c30e823505e611bc2c585f50c42) (q (ReplayFast.packedGroup 6 0x1240e283ff0b0e0f841a6925d01863a1c7a08f39088e17a425b809712324d8494141c5814a01240e283031e560f4c220898f109a4d44aab8f388607161c8e28049014a071492787d510fa1f3c84887d7101e088c181902f1c5a38c48128719096e1fb40588131057a0f241bd88970aee13a47c0811529b655dc204437b8faa21f43f680b10bda0af47188e2d0fae203c8cb82230e3621841208013205a4f7c2bb831309d20dec7c0870529b50c0e854898f009107162c38e871d9207148e28ed4838b088c6b28d67096e14f418187cf10ee01cc3f6811501623a6c15e8067013e13a4a7c89e30332560c07581c503650c0e2f689b0814b5a5c05240d1806a00cc4f940a581d210142c383e128c6105c20d81ef0bca54ac2ee960d0a4a4d9c0688303014a0c8405b8e270d322db21e8c037080a12c42e5880328c50f1e2e180e91fdd0d068dd82088613155468b40c388920822024c04901863f7c6f5822900da0d0418482f51fbe3f4c2a3813b04ca1ef48b643099bd608a403683091d623c441ccc0250a6618021a0cfdf255e3c4400a8fbd06824c9c7e94341802a3ef4200843f0c02151c53289bf10ca33fc100934902f605bc1e38f6686130bd47e940c387a20124184834120ea3ba40ea83990276099410980c287fb25ec1f7d1b912f90f469578399809224b47a883838f0650621bcd0871fdd0dce21f8208864f22540fd903e861301241938fdf061200547de83ff085e0f7c2b383dd069a3f849dd85e910ca24cc097965f0c150c26193804906e6025c00a83091f790dce00a928b1f790cfe0748402864f0c9c024801506820cfa193c049064e0d04217801522fe40f21a6c3ff0b36113c68c82b0864f0124193834d002a0da481e434d869a0c9c1b4c3ff0a090d9e13894e52ae90d360248327002a3cbc8188ecd1f5e493a193c049064e0054945903c864f4a2c1938048869300547de4341925a012219fd25d20790c9e00a843f04123cba184c3ff14c90b5611185e9048e112c47f80f9216e07c489e9341299618dc0de90b9005a0e54960427b84b6322a024c049262609ea164d25d26a109ee0248fc920b6415c825827b255e3b5c09d826505aa4164164954285ab415c825842f22fe409c1e9858704ca393c7258577088a24a42fe8755202e42d4a88841d06260b52146cab50932139a13dc27b051a416213dd0571f923cec024827b1c9e392c2cd844f06110c3645887a086133ed41ff83f902510bfe398920d08560f2430f908f0aaa131426187d10f7249d40cc94e921da06ca024c04905fe416a180c09723390bfe7278e4b05e90bde4078997044617b415d823f2afe461a17ac55524690a062158e4f1c96245c10483a7086e409c2b087cb12910126140804885871f749a0428185860a0482b8fc920960994a018f3b085e550c45482eb0dea1bdc2cb82d5a63a3e32140d05702760a02161d04b20ae0a3409d82651f921c4c316824104b6325a133c7e504cd0a3682b82819e763f24225820880930a3482c8fc920ae415482d82d520ae0994110904b00923cec3d088a91166431440e82c31dae07548cd4049a0ae0994110870502320bd476b924f03aa009497089ad0fae1f4c3ea89b9204e08f44588dfd10fa179c227864d0c9e557c53982810f1e159c23783e107de22fc02442f58232088488480730bce1f5c3e787d5116221f4aaf8a730ace11bc1f083e308021054a71902685e71bcc175c74321e61f6a172c2210f4222cc40e91a485ab1c147e4813b1e760aee11185ed2a9208fca969124851b41647e4905720aa0a34132822120961c4c63882bb0a760b543d088a9115e431443e82c3156a3b5c7c681d5024230ec94381a70302579a16ad05704ca1c4c79d8119173605ec54142bb9f92415c82a826504421c4c6388e4b20b60aec3d088a9218a0b0c76b81d5187606a44b886451a7a408484285db0f7235141e685b121123502161ce5b1f1a0c5c8d342bb9f92415c13282210e2647a2146d0571f92415409d8f3b04460a3409d8f3b074e409c151c401006e493414bc823051f03a4190428da6d23b5a13dc3a7204d09e6216945b28f109d630983d91bad095e6a48185067d064e3b68d2f2ab244d40c984ea81fb086407e4235a85a12fc7c5420b934235220fcc0151d55077e3b68a8e83b7112c0a487bb111602320e5d43b11161eea0e4c8f103921e043bc8d46839323c467a877519e107061a683411981042e091810a836b17148b940239d52008c88c87028363227c87a80670851064e3b48763059e19f436d40c793b6257204ec415083d01fe04e832080a304c42844041804a4d6201cc0390bfe01fc10580410aee19542fa895d051e590c35980531526010432a85f52c86257414780c7007217fc03f820b0aee014422882b708ea064a01dd5530075067603482a2832f428c21c41938d8a1daa0b8d64103b5017e202805e82cb1b2435b40c585ee03120b1c23f0451058635384dc82bf19d427b4109842e4e1a07bc0412cc103be10b898a81b317b40e540d1806a0702064c3d90cf1031e02085770caa17fc03f8039041617d4147895d2c861acc06384710e421a5c029c2e500a5031e02085f50caa590c4ae86b328d24bbc147809700fe00e42dd842d0aee16042d785ff041618b4028850308a24c042cc941121f6059c48189010ade) (ReplayFast.packedGroup 6 0x506c4328863212a299467f89bf030205bc9f88fef15de2f1c9e8814d029603c42f888e11a0e002401784a90da6128c23242ed88761504372845a814b0da401582c7060a275402482ed00fa025c184843b08b6219443191f5212a53247478f571b620754a1d8a23014a3c0a176c30500560b1c0248097061210ec22d886310b60bb2184cf491dc6530483742ed86120f2452b843b096e0cc415e8a4505da0abc4108843278e4f2c28b4309a0f63d6ca608ef2860b00ac2a080488603001c9f842ff91824082178d021243a13ea171c44f11090b4e79b85551e590b1e0249201005509b65138ab508de25a477c4207953a1eba0a8cfb50b39051e7138150813708ec63440338e0a199a015c09b255e0124019809b028e40ac0158eda828f59441088135209e3b6c217917f20ba075429e823f0052112425b813b0162234c044800500061f743f188790fe2202c4cb814704da3e44792820708de0cdc27141f38aaa04e41e481a1211e534c0c840c3882a252204dc03320ca275472f809b05ea413a04dc0331e7e0124061858703e61014945823903de0f8481586af090614f468b809b16f507ce0618f3f1db600940f9902b131e4acc42641f39e7e3b6c012858713aa397c1ff917f07c2105420b80290f3e3e44b3d911b023e3b9c2cf83a102a1030e79f80c303e640ac15bc9610473046408a807d04a63e420f9c0c31e7e00dc20080e91fde07447fd8f91022a44dc40981cd842a466a061d05d1e7e3b6c06190b12055030e82e8edb03aa3cfc01289d51cbe025c014879f14463e44052c9710c8a25fa019c033018602940dcd351026b04dc4a390e1238a11e42ac942f035a02fc0c092350032486c4db40a5818604ec0198049014a3b5409a8161915212dc2f682b5001a571209ac0b10f423b52052c0c3014a012409a81cd03aa05820dbc30d10fd069e1ac81b9034e06dc60f8b2d066e0d446088239187506e617581b8839b3f4482641b9a35a1ee48a394e90bb6300c6088333183d069e22791b90eaa1bcc15b87b4834b50ac1e485552b420bfa061c049014a00cc06181a5034d06de4b886fc834b06dc0d28edf1ace359417f41b79b2a3d0c6cb82fe834b088c04b81a51462075451181a92389030e02480a50066030c0d3c0b104420c02061c217034a030c0ea8331012e28c451181a70352291453e856b036e00a420f41b7a18e26b41768385222106be41181f3017d030e0618e86834b030c79e4161847e11241d940ef82320582019c0a5009202bc01940d7811e100a057c401006e085c05783e11c12105420d83f7104643e47f7907d18b102be9938401006e02bcae0924d078d02be2c6857d080200dc3648823035e477c7f790f903022bec0bf83dd082a106c8ad83b10b4e33fc19a8fb280674abc019404da04a09dc7c04033809202940268033034a471402480a5009a00cc0d280af01ae03bc795822318c603a456384a318de53a487681b681df11bc1e984410906347463186030c0e088c35d8f3881af035c795822318c6317c24e80e9158d035e241821718c502be0248211015e3cac8128719096e035c05881190371035e074902529f23e0408a80ee815f03a40528049009a00cc0d280af0476120c68e81cd0d8e1b0c06b8e56839b0cc42418afd1a3a272401f813106420af4137845d195e0e6c178834f077620841638ce6815f03a410880af1e56409438c84b71f6e3e0408a81b92ad202c20dccf2b02c343043f640af807e120c0578afd1a1e53a42538caf1a2e155c3d5879d02c2339c1a58d22834b0f642c681a507b2073424181b901b654220e6d02f1c5a38c417a41b9890602bc57e8d0f2146129c18441a5834a085c6318c5f093a2b1c02a8a30834b03a40d685670372428c36f83cd12ce06920b0cafd1a1e32bc673848702c1069605881a509062bf46878caf19ce129c1a58d170f3a348a0dcc967016202bc0d2cf2b204a1c6425b955f025341b43f640338d5e123c24a8823019e1a0434882d305c600cc36f81b9034a0f8c20a841b0832085c0948897039a189c1048f3c839b41f41bd8c5e834b123c340849505a61b7c06786af060a1abc23f8217034a0c2a0d7d0870352085c4c341a18aaa1cc41c440d79a4216c468f40bda05202be2418afd1a4212a4687404d814a012402680af07c21abc074852529d2118a057c049014a0134074858d0afa159c0309367039a006c01a803301ae110c36194e921461b7c0d782cd059e02f41ed81a1015e11a20d0c7d10c3e08ea057c211064248f4af380b1022201cc3eb87cf116244dcaaf8f8a809b03a49e881a107c20f7c35784150836106421c84690dda088c36390f715fe1a4c18f80af034e560c0268a2a863f112421a81d1074a579c1cd831f0eb60524327823d26ed06860d481a101ae11a41118c5888d333ec79540d78d5e12541ee841b01ad118ea0484388887309c21cccfb205110d667d902e863f33ec7c0410b82a60c7c08544218062107a0e6c1cd21ee018220fc2b51e7110261048f38880710bc70490d70352477a0d2c48f0d02033c24a82d301ae1b7c0d2837b98de12a4563430b98be343c0d293ae838b0ddc18540a5838a4d6c052804926a20dec2018fd12049100e1bd802b888200ac4c788550fca23821bdc8a31d910c0e25b853d0e26138209ac211044204d44a341c5814a)))) (q (q (ReplayFast.packedGroup 6 0x3f3c22392ef1f964b443468fb905da0f4c24183e7109a214441883cb0a2618c468f9581190d07e602092ef00724b440fc9059204e24bc82a41f9808202cc0fc42f1925e3e3a0fcc03920ce414425b853d03f10bb6357895c83f300e482882151cc2398c17681f91f261f3c93f42ed885a3edc237847d08ea4fd47d5811901621cbca8f89a88167091c22585ef042a1a8457a87dd01650b2e812892f209908ce0a493e1283507e67c990512bd641620f9c8550fca507a0d0cf2b009324bc79e40418092002402080cd0342488c7598fcd0a824e4c0a1814903cb50f47b541a19f9a10ec1148fd7255e3acc00a8fc10052180443190952876021c7b5814303373ae42688423013e01946f98f251b7615f4ac18199210a0fc42b240cd808200240368049019a014c7e685410aaa3c5421d93271d66115c432886323ea425493581111e2a3acc0128fcd0da2236c04b84ae819b01040048fcd045201247eb80530a7e3c5421d8df3019a3acc012845710ca47d493591d102323dac03e806724c1033606687071ed5033601b84011ff5014e7e680151f8101060208009045201b402480cd034207cc02980eb0aaa04dc21d854108ae21944998947042211e417840ebad123f62029c1e503e603ac2aa8137128e0844029844f08760194906854108ae21944998cff05e20f64238897b2372066a075c44f0876379c2a0802908ae218c84a943b11b602247b28143047a048404f8eb929d6108c267864d0c9e49642d085a30596441c0758ffe83e7079406b8eaf0aaa035c6ad923483cb07940fc843b002a3eec2a0845710c64254a1d88591ec1079621d808f24462cd472d94831f7604447b2808307a654d20d0c049001201040d0806c836f04ec04141a9a836219449988790a7e12dc27286bf022211bc4a390210422437a0d0c0cd2836219443c853f096e04ec041871303421394108888e834324cc43c871303ca0c0a095c43b27d6218c84a8865101621e400a853f2876236c7b08143025e53ac41c8313042204ac06d8feb0da104ae04f80bb2bce11bc1af830301050336b2882331bc608a4224965104220bd47e3808304ee3d8c53c81b70605026e237830280830bb4024809b00120c1402080cd1d0215046c1843b0452115c431909511b650ec4c892611de90336020830501360024114806d0612068484786ad0e620f242aa87b50cea04e404b81a903e6063406695ef2a3e04ac36b847327664afc9838cf9220d0c2618282ed0092002421d830d06123aba186d41d10ca47d42f6830124550106176800906160c1402482ed00120102184c541004a4cba182c04905da10ec04d8009045201b4182830d06123c3c25b853f080226fc449431f93a245dc78b430d80920024036809b05da0c14185c0151e150c162f183048613423c0d086ad07921cc433a81390aaa10ac4f6900129a62952182c0e902620c147f7928b03bb00dc20082bd03ba06bc1fb924d07f6105496283de860b00547dd941d10c657ac1298f6085db002404d806d00920bb418285e31f8d0c167868ead004a0f246f18229096e14f4098809700521e7c7b18067013e278c1828e171f710c161599493188d0bb6004809b00da01241e48de304520bb47e387310aaa04e484781a1085627b423b900115f62952176cf0d05b703a414794f901323d8c10e81491215038e20a841d0c3d026e004806d0092038c16d8083043615042aa809a8083087400a80411d550b6e07185551bc60b66114923481c70b6c114843b0106005416c8d831e1e3c2c25b87130a7e116c4a588650222285443c84e108de25a4071897f2622389a16cc43b0106087416c962f1d5e020c16c80151f760874200957a85b73c3410e80831f8e12dc29e80ee85b30874163c4b70a7e03ba13dc01501063eec19c82678e26252a0d6c9d122ed06a609c85550e620f240c680cd0f6a0ea40ae41a7932e22e484a82d4834b014ca9182aa834712845bd414da89a1f3c702403d85b60b6401e89ba81a3155463680d124c503c6123827a817f003499040b3800242da056c23d02862032017d257236100ae133913c801300ac16389d5001200bc00a8e3d05ea411a017c02f255e00bc024802b058e002421d8015206a3ccc29f845b10ca47d407494c900fa0af409894f901823e1423780a5822a264a017c00926a200241638049005610ec00a90351d9e530ca0d40098012035c017405b806e02b40598378805f002409a800926b600ac16380490a8200244ea843b005e41ec73e8ef320e6155c9f581d510c630ac84a89710c8a50ec4bf8fa6805f150422f8863212a10ec01788e91ddd00be2a0802f08be218c84a80650876016c09791b3128e060405283d9017e074422e80b90346009c47040bf8422117c4358997233502964a393652041016e09d807d0a8200bc217806500b60f64692812f08ea11f44a38211014a07442db8d2b29d22bec05c40a5834e0eac8b8405b827601f422f88650fe240840978f25128e06a40d68c2b017e075404c8ee3237a3a8a017d08519fe29940bd8185128e2db4672813b035a016c03e400980124c9c004925d058e00244ea802f1eb636c417a402f80560b1c00480490a82507443291f5005e4b8c779402f8aaa069411d8f2118d10026052928b014a100401582c7009210ec1768daf1b563d5c7a4853f096e) (ReplayFast.packedGroup 6 0x3e64b0902c80673e041788f92805702fc015806d1e1a154c019811103da3f1c26080f9022617ca0f6c1150be500ce05f802b00da3c3401981ed098201b42a991a883db3f342a98fc703da0a341e48de3035603a4098818b07723fba146c0b11f9a500c7e741ed9f8e154c7dc81ed079200ea12fc55302aa03a445a403b934a3d8c25d803a83db3ee40188fc71f9e112c2f480b10be6022e38983d309764de4416884d10ee0a32019cde303560dec0198fc71092050c7868fcd22963ee2019cde303560dec8118f6309763c342a98fb900660f2401dc445006203a4098818b02862224001909680673ee422283d320463d8c7e69511016100ae05f80331e7e3d0c2a9803b070a3d04123802b236e3d042f481110aa63ce40d183c9089a3d0422580e9134a062c77d814302b2022c3ee937903da2652015c1110aa63cac12f84c1005603e605883c90e62038c3da875d01f100ae110824707a6112c2f489a51df600ac89e80f50fba4dd449983510c19097e79c83d3134a0d7c77d41a3934a1a6201dc5531e7e0e1401d83c904be1cc40d1425f87923d042f485531e72112c07489a502623bec4a7818b26f2050c161403b870a3d0422582471e7e00ec226855301620e2479c84c10eba097a0b9c0370802456c4cf914f2cb6170c0b98b4484bf03a40998b8515462d1425384ab04be2dc48b28b9905a211ec36f43898bd2550c454885d0c6e163c8ad43858076365c6ca837b81d20da69eb8759006e154c2008fef249a0fe49e7848d13e500ee01d8f3e84e70f241c2403b9e5600c42a9803b1e8217a4123913d0c721f743f187471266265c13980b10792432c3da4273844209cc1d587b50e0a550201dc9a51df63cac222803109261aac79c4033817e00cc01d89a51f2a04548f290528697044c0f8c9a51f2900ee01d81f106431004120c13116d907c60198240807700cc832822300e60e6c3eb4033807600cc059906283db453c8ad40f98eae03561e489a5057a25ba019c0bf007603540f6803303e2044419088ff01f2159c0e883c9006e02fc22689b70aa603a40c5815702b251c2190d051055710ac30b41f1879207b4111855300e61f5c45888b906960aaa019c223016200cc08981f10bd2091c225837901120004a2e91250fae0d44b2b41f1934a3e4a019c0d503da088c2a980730fae22c44cb88b90556091c9ff81f1006609ca155d32720a1068e3da80e90262062c5518b850a5a068a0f6c1ed022a26940598f9283db07b405883c90446154c03987d7116222e4155834b03da02c41e4855306423e4a1a7c3d127a10c8611180e90262062c0a1890b01320c82155c80f1f320c4c8d341ed889a088c08c871300e61f5c3ea88b110fa550c4d28f930976139c23780e90802456c1f085c31fdd03560f682ab01620f24111855301aa04441a787310f6a1d1c074947d02860da422581f111724f8a1a7d05106f6409206ac3c90446154c03980d506f6452482881430982038c847813928fa4074298433389820554b2a900101a65662155c2ab02264794ad342ab8446154c03987cf212a035489e91b720a103563e790950fae22e44cb80d483db01341e4855303da04544d28f9306f63e020f6c553044601cc1e4834f06d103568168e2b1c5e0b52026c0b10232088c1998072807702fc2a9893b007601344ea904f1092232c249840101aa07b4155404d807602fc3ac8553009a4f5c1c480bf00760134111902307361f5c03993270d310e6e17b80b0809b01341e48e0b0e620c22026c39b0162088c02680728737408c2498698809b1f3c84887d7101e088c8118103204a3e0442481431af500ee05f87590aa601349eb803b07130f244898e0b279e1cac57d8fee807702fc81184510162087c1c48f91047600ec627438981621c4c15d404da046013481584671f2101368118223009a0f247058705074e3e0425d811500e61f5443e83bd09ce11bc07481312a9a2a421c2c0e9081d013611184d5204602c434c83851f0201cc3eb880f009a08fc8c4438589aa408c34c822302071d642a98445229201cc0a187cf020623421bdc2470bd200c489e86390fba1d1c499899d0f690de6123821f0fba1f8c499899727fe0d44139433386660da683183a720590d7e25d802a869f1f5c45c88b106974ffc38287b50e8e07c21a4c33300e50cd6b42954286671f3c84a87d71162550c89e902a8613413c7e39025088a102213cce2d13aa08a41d38d94848301b4832902f074e3d0a05fc041075e02fa0fec5ef048220d20fcc015206d02fe02092d1008207f40fc80bf0bfe011c13c8da30ce509e626a85ff008e005479b8d9305a61cb42a082790f5a33fa05fc1fd03f201049778039017e3c4c78b8f112bee3c2a05fc1fd03f202fc00a8f2e817f01040fc803903fa0c2400a8f2d2c5202fc4314327885a11bc1ec86bc817f02fcb484309802a3cd20fec1f900824b4479d80391e82111c78692ef1e7a3cac1f381fd10a507e602092d9008207e418492d10692010401c92d103f20c2403683271f763f0cb14886510f2257436c846f06724a72193c01503f10c26184801500724b441934309887600e4968854108b6219435082ec860b27e453884a3093a2a042ed8a6c85db116c43291f5002a38fc81b94c902e23fe20fcc04125b201040fc8fc91f8e12dc29e8fc90072)) (q (ReplayFast.packedGroup 6 0x2c411083ad0a7648343b680bf0e7a1bc411d82ee817f351467984ab02fe2c5202cc0bf254a00ac3b681a5017e250c02c8321055f005454086cf1f7d02fe02c802b0eda0c8480481a5002a02fc385889b1f7610041578cfe817f0c8400a805900561db480481a5017e0cac20082fb2a0a0cccb3a8f12866759d47ea8241022a094c7b442fb880200dc696818105f50cae00a8f0b15ee45ea05fc02b0eda1d0469680bf03020ce401b840105f73fbc1a782fa864300ac3b681a500b23c347e38fcb0e1615243678321063e250c6a28b990e820dd410e8c6e8643045408c8f6304a602c218fc0bf2a0a34ac0bd8b9885a30054168420ba19a082a17dc76d0aae095c226852107ed0abe683818104170d3c7f7405985aa01620d2c405061d01660158059034a1c2c10584010611082e3b6830f299e48dc82641a580561db402c8a83034a1014a8280c4834b00ac3b68059061e533c062c31f15010166015876d007e016419881a50e0a085c1058401080a015402b83092a0a0c7c5898c3918de0beca36837119e232e415788250f8203142a48bdd02de34aa105c02b0eda0694382830f063e541468341a5805601643b683210e16390c7238309081200dc20084370892112c187949707ee412c82885a3091a069413782cf0ec2082a190c76d1a12101402a8057063e351490589db2146511a18fc76d05761fe2187c1ef0b0e388c2f2920b061e149202cc76d0e8202c438683ad19e601640c281a312d634b2188c41f001a1442178c7d923161044a53845485af005416b42e9802a3cb421f829e817b123c05e86cf1626345424e8d20817b02f482a42dd8eda1d0403e8015237e2a0a16bca830e1a3fc2135c211032e341c695826b15010b56015854d2c9109ae02b8185187209ac67842cb8a9a1b3c3c4917a851b061467941e7857a02e20c4d0c1040505d602c8a8281e34fa479f40bf973605ec696405987ae2e6a015d2af005602fc02c803901e201b400a92ef085a05d479b8f5d089a10048ad8e09048e420c6424175802a02cc968904881e300ac02c8039017e03c40ba830b005602fc02c80390bfe011c0ba80f1002a3f0c6ed843f277621940c481e71f75062600a85530a8e27444d282011ec103c605f8059007203c40bac42d031103c605f802b00b200e400a85ff008e10b49778553051a364c07885471e5a4bfc26085630e5a34349ce8f1b066605cc31083c1079a05d418883d91e5103c60788f34851b00ac02c80bf007200548f288d503ef40dc21f854705d907c62cf81f721263fba0abce3503e1016601580bf01d2016403681ab23ca055c6f38015051a3eea0abc02b017e016403685530356269407482d502620f240c595a1028600540ab8f151ed63f0421f811506d24f84b148fe882af03a42a983c90262062c0ac8157028656840d589a5059600547b08f0b087e087416142d580b206ac03680bf01d200ac16a8df3002a3f04146c037089a10048ad8fef06d20fdc2e1848d05190b5602c80bf005601b44d28a150aa606ac074801505aa360c77a8f0b06d212ec2a3831e85ab005404187130356087403987d70faa22c443e9541031e00dc22689b706d229347b6418f949a3d8202cc02b017e01648f2818f05aa41cc1b98f4c85ab00544d2889d1eb63e9c8238115064109be1e183bb05d1063e8f2813104de03a42a983c92b42062c0ab8159002a063c16a82cb20690b5600a80e90aa604c41e4818b02b2055cad091e504de0b2c168c3731e59063e074855302620f240c5815902ae568413789a5113a0b2c00a8f33031e3e12165c037089a10047f78dc107ee14b49e742c3822a242c00187a884e7154c13941ad822a25620c7c1150a8e2e1202cc0bf134a03a4015818f038e00548f28741124e01640d692a91e6e081c8234059a0e63d341108058835b0b0c0d68f5a85871c4c5cd817b0a8e34b20c7c02b017e47944d280e9002a063c16189d500fa40d47cd8f491cd63fbc089821f06f60744a4590708587063c0158015017e479407482c31b363c7c6cc8f2d044211348ad8fef06f6163c0e88f4b048e0d9a161c37300550a3670484170eba548a0c7c02b002a02fc2a9818f05860a3479942c380fa06b67d794c8831f00ac00a80bf0aa626940c782c31e36361c77b8d8b06f612ec793854703590b0e2a989a5051a005477c88090a8e18ac55a418f805602fc8f28553134a081c0c7828d8802151c67f418f802a063c4048958840f088408c9109081602420fec37300f907c616a903682bf3be41b98f8480670f4c222951080574abc05f802b006601b40d58de30aa601242b1872d25de11dc238939d25a615e4995815f0eae081a024cfc7085a4bbc01c80e9134a3d8c25d80491f7211348ad8e091fde15e44434049a5de3f2c01c8fcf05ae52b2019c0bf006600ac01c842d00923cac0c4c44d22b60f1c704404980723d04977804882e71ed43dc832b29d20622019c02b017e00cc088817325fe13040588d0d069505ce019802b017e05cc829811503e105ce36c81a2806700ac01c80bf006610c44539067048e4bbc830892f205e11348ad8e0902e60b749624033805600e401980b320cd07b61659050806700cc36c802a806702fc015803901d22694977842d006611348ad8fef0b863822019c0b1007200cc0f682cb0896087c0fe41ed8072) (q (ReplayFast.packedGroup 6 0x3948e692af00b24bbc058805d1e823ce419a8f3e80bb02c410a805d209e418c08c834880bb0854058804d1c8a3904828913d00ba0de4039405980b200ac072865b25de202400a840525de4abc8e680c9030a10148e692ef255e005406481a1039e411c81a93b111ea53220e7c405239a4bbc957801501920dcc0d040f9a2121044077405981ca016405892af0056196c7a183ad25de3cfc8e682e51e71016607291cd255e02c4015865b080a4bbc10a80f90d3201cc3eb87d5116221f418481a500b103e607489a51f6e579c357855724162baa02cc05907d63e42072c02b017e0394335818301f200ac072866b255e10fc00a81cf1e3607ec7fc41cf802a073c44c8f34839f005421f821f215e07da07cc02b01ca19ac05f80f903071cb42aa810388f2561207cc0e501f24abc79e8f2b125e3d0207cc1ed0162046405980f881cb00ac05f81a70072040c07292af030506ae389854705e1060e00a8f2d1e363ccc300854710ca21e449980e904d9039601580bf034e039207bd09521521404a20858f08fe0dbc07b40e5820600e407292af1e7d03960588103005600e440480bf255e3cac79c871303063cec2a990230eb23bec0d184bb0e2600c404585e701ca22a443b955f09ce13942b3846f09320f8c42a85070fca57520c1d2af0305040e0158039101202fc08181a703fa005410a8373152a40d2081c02b017e040c0d3c555009603a48e28479026643bc8d488c7243613141c59274820700e4034830901620854034802b017e046403987cf0faa42a443e810314e64424389846f082203bc2538039005602fc074823b039e1e6c5654103807240ac081919520ad069608c955f260629ca0d0c0151e6e0ba479941859fe2071c14f807c83073ce425b8449062101e61dc88d0800b001403c93de80ab062c02a818c83030bdc3eb417f81d2079a0bec7130fd2540a0bad03528ba055e3e790950fae22e44cb8e3302ae40d20b7c54b06d501c6111805d00e105a600a892d1e6503b636c80be8193466403e82231e35031e10b8f211a0502fe33880390cdd01763eb81a70f9d016601c865b20c900ae01592d100b100ae02c803900561db402e92ef018e02fc7e187ff0d9e096c1268c94817f005402e805925de00e43468fcf05063ee202ec059019200e401592d925de1db4063801500ba10fc2a680ed048e235479886cf017d03b600a82ed1e69032602c92ef00560ebc06480b303410326977876d018e00e482f86cf04b608fc64a40c58aa204940aa94f5031a0c1c192839280bb023c12d964680b3031402c805d00561db40d284010eda3f940649674818b016402e8052817b206403e405d8056017406b805908021db418780c9017a59d47ab40bd8056031405e40c98802082a062c54d0f0d02f602e805913aa00ac3b68e5f017a10ac2b0925d241a252482e8a1f08e21b3c4f3934320c6091c05fc25b192902f602c805d01ae3cfc200904f0472090405e405d80b200ac3b6805d017e488c8e68a1f01921db400a8f3320861534367917b2cea09ac695964d00ae061461c826919e102fe015805d00b202fc015805d00b21db40d280c481932a0400a86cf208503162a6876d002a3ccc81a9043087e4ec4367886510c609ac3fd895e817f023ca4182dc80bb0164815802b0eda01748e6905d143e1b3c54091cd20ba1db450f86cf1a0e015402b8b13187200c4222892f20c602fc6958551030a415c678919504d2526205fc9e71cbe27542a184a720ae470c68a405d80b200ac3b6904f017e023c59a948300fa1d0438783ad19e605f402e40bf80b2413c15b8f3e817b0164827802b0eda01f43a0870f075a05d202cc02b0eda01640479223166a396c06b813b2d2e435c4a18111042202f404182af1f8e3ee47b1854907a6462ca8840bd80b2023c911802b0eda04ec3a096971286035c59a80bd15061c2c16b40bd81621c341d68d4519e61b3c0be904d00bb1524696405980b24c9c01580bd00ba01643b691cd143e483421580c50272032438290d5017e05a4157876d02de005412b8fbf0ece1b3c66e94f517322f740798f60819300ac3b691cd143e0abc00a8fbf0a9a59d43678d2b00aa0bec6a240c5855e020c386876d002a3c2c7df854d05960874367831f066e31bc6a282c119b902f602c802b0eda473450f805d1f963ee4367842b017a04e406290d51f92156c15440c59bc606ac392855e817b1b3c786821d047631ba02ec2d500b902be3678ff480bb00ac02c80bd018a10ac382870d016204e486a91cd00ba38244a480af01920a0479d405d88561c1438680b1027243542ad876d239a287c05f816901da2a043b78a85050e1b141ce818304f247c4949830500b903160158059239a1db450f80c5017b00ac02c876d239a287c21580bd0e0a1c34058813921aa02fc0b4818504ae1d9c49f41698eda13f4275865102d102fe382876d0a761dec3bf877109fa33c43288d46817b016499382ef005601648e6876d143e02fc05e828d030205fc17dc4f3287105fe3b6817f1a890a363b691cd143e34ac0bfc3a70ff102f6906876d01620eb40bf83630e7a1a1434792350aa2060427980bc82ff0a3469640bf805601643b691cd143e02fc0bf82ef85763caa0bfc1390eda473450f842b0a860e9c6ca8d970ff23cf479d892f13ce3b1c8e18f40817f) (ReplayFast.packedGroup 6 0x10fc01780391e6a52e49a0402f80420074030802b017e097c01d80151df212ec21f8f0b026203a41e485530316050c0178f328093007409880e9009207747f74049803a0124076802a80930074010803b00c20c2c010803b003a01840b440218056030c01580bf003a012c024802b003a02fc02a8021007200ec1298053087e00547f68f6080ab0f24025842b02721cc4071908f0c3e0aac21184c508e21554215900107160152010c02b017e00740258021009300dc2008058804300ac00e80bf007600540748131057a0304237828f0142034c010807f04a600e4030804b02be01242a9875908a221c46af852f08460e2ca9192750365012600a8049206a029481e4049887e06b4168403b80560074030803b00ae3cac0248057003a018401d8f2b005602fc200803700960166227924d22b618fc02c829680af00ec01580571f72012402b801d005602fc01d8fb9011e3f1c0258039089e456c31f805900b5023e21585610c3d016e7e6801d05b63f2202bc03b0056015c33592d1016640b202bc03b005602fc00e803900b610ac30f82ab0ac2015a02dc0390076007401580bf0792012c02d855320461d6402c8215205640947c082bb022a08fc382807329121ecc3eb81d129d222c440791e723b5016e01d8039003a0a8c02bc341205500ee00e806100763cf402b949d1e81015e00e806100763c3401580bf00ae10ac398855520020aac77d8f3b0906052411f81f32881015e01d801d00c2111401880391e7e3c3401580bf1e72015c79d855320461d6477d84bb24ae08fc3ee884d011a51040a1926480af0074030803b1e1a00e42108f3e807700ac05f808f00b6015c7e48f63003a0aac7e385530792007408a803a818719ac05f86d90039023e02d805703ae3d8a02bc02b017e007402b86d90cd5015e00e802b017e178c02b4055a4ea267c23680550dd2454c2e44061811e520a02bc3e5003a00ac05f83c901d204c403080c30aa61d6422882730316056414782bd01a6030429780d50f362bac1ec805702fd030e01c83a720ad018600e813101d200e403483e5005602fc1e4876d0662110402d80610f2e1e9c14782bd01a6085418480c30906031c08e8b7d16fe2d34366892a818f01a41d380f0818741347c7807982920b0a030c50300b608d400e813107ca00ac05f80e9007201a41e4818b02860c2429e8b5880b7094c00e4023802a3cb200ec02300b64c9c00e405ba5de4f5c02d401d804600ac00e8049a5a219aa00ec02b017e008c00e80390092113c8ad863f0802035c01b808300963fec02c80611e1e3c547888a1504cd018604180611fae3d940a68fd280c33c840418a1500e61f5c8fa88b110ca506c3d08fde80930074041802301ae3c3401c8fcd0056113c8ad863f080202fc01b804b1ff63d8c0a680591f91008e02491cd0092008c01580bf030619aa024d2af003a020c011804900c24bbc02980151f76151c03c4061a5de3f1c7dc8fcd1f9e00c422285e900c23c3459a8e5b0222022c7b14061a5de500c7e64049804600ac33583af003a020c0118049087e005478583390b720242024c02b0cd63f2c7dc8fcf00924abc78640499f8e04640248fc91ffa59c42ea402380464734011802b034e02fa011c039003a00ac011865b00da018480492af003a014c00a8fbb00f3020c00a804d1e1501867e396970a923f34041804d1e19008e957801d005602fc01c808300a6008c8118061087e01e47878ef527d61c4c50a85470976529a03cc21d002a020c7dd83390355018601580bf0072007401187592046154c02980831f8e3ee40d18f0d1ec600c43898445043a12ec04585e701ee22a43e788770c2201d427394db0ace000c237849907c6213428387f12665008e00e805300c2007400a802280c3020c7e38fcd1f923c3402ec53d009b087407c402384f63ef200ec04d0046007402e4023809a008c02ed2d100b71004015804b0cd619b402e8fef01ce016c36385bf03e238241f08415082e0db43ae90f880b7100401b915b2b82114c061402380460134015804b00724f5c22780bf22b618fc02d807d0802035c01b8ffb00b209941b98f1f0d4a3bda02dc0d7080200dc92680e900c20164411823b018e016c01b840101d201847fd91a1089e456c9268e0907c2106c23a83f30922067c16f81af21ea05e419e405b9302421a02cc037080203a4030844f136e49341fc855307721234468850713e61094704894900b6062a011c04d264e016200fc119043e01cc3eb87d5116221f40d2401d8856252423884770ac200dc015804b27ae113c05f915b136e155431d85a10c7e4d0c34b801d003e1c7438180232a2a1eca02cc04d25a2013401580590cd60cfc02ec5c70ba2456c20a8e0880b3013420080d7006e03a47fd80610d32074402c8f3f042a0b1202cc037080203a403081d101ae4f5c7fd8699005602fc058804b00b23ce477d871300ba159c084405d897600dc22789b7080238241f0841708de139c43b881100f23cea02cc221030201ca026c02b01ca0164977866d009a47343b692ef10124abc00a80c902ae01747fc8e011fe2049c9f54157802a41147999035048e151c24b405d802a017479a8d8d1e5a049cb14405d802a081c0ba903702ae00040398379216d013602c80e525de4abc8e6805d205640940268f2a80bb))))) (q (q (q (ReplayFast.packedGroup 6 0x354c21e94571d1a151c300886510c6038422680e700ce441473f8e932d0217bc36788ef26f1038674580b7a12a09349669320813b027426a80b701c2500c0ce8e970976151c21e9177000e241a070ce831cfe151ca3591c1156902de04e8941023e027c4d280671aa63a0c745941d10ca21e4181846f26220ec40a3409d813a135405b8e8f00fa12cc0704001a89a05243e78877058601bc27c80010686164a070c43d05f102de967842d087a1354076819d01c203c44ae847d08ea02dc1ec93bb0122219410891f500de001c07c80e3079e154c33295a11e3903e6108951c81c3257407c844d09aa067421e847507b203ec9dd8091129e2534432821101c24eb4071855322cd03ee1ec84d5033a515c21e86650a4e4eec0488865042247d4037800701c623cc0b3947705221ac2071c44d085a135426b91fd277e18a407185e726f2355a07cc4d5033a03c6a5580efac3e37ea076c43d1d0639fc065d5fb0c01027608f89a5087a0274747807d01573ba429f81191ae250fc4c993e108de050c988926e813b515c967811f013e257423a847d08de10b44d2806709aa0f640778153013a03b433280cb051603c405593bf199103c620e936f021a1bdc8fe40ed8456578a065c4d50cca149c7768557140e04640e38aa71d8102760338d531d063a2c0658fab0d7e4be4382870f01da0272077c11f12ba0f6426a926f09a203bc078828b0cca03de8fe93be81df18b44d2809f023e041c1d1926f096a03bc078c22b275903be21e84d50cca3bb42ab8911031a29ec9ca827f0c6228d2065c423083a10b46a98e831d16180406588652536266c43c86bf064e1c3c076c6651d25015601d805481cf08bc34a80e308de12d49a793bf0e0a1ccc9dd40e586521bfc0d840e3885a135c34a87991b750386216869501c2272a063d3db136d030e4558608813711d470e407fa5b6116202ac4d50452527c21f8029002a015403f85ff018636d479a85470c0221944318879212a021c0a1809b1ea6269478284bb156a3c9c1e28227057a04c4a6880c90e0a1c7c2a984e1031a11bc70e91fb24ea09f204dcdb528763c141a3911b1e4e026c98840c3873201fe014843f09aa08a403f8db51eb210b44ae858b0456151c300886302e211d423e878d212a3c9c7d58665010e18a47ae873f0286206437a8aae80ff00a421f822900fe25742c5822b0c022194431886723ea42546fe965324d6021c8b181110232050c0e8930d276a4b9c35c8199057a388448d8f7c80ff39e4300886523ea594c93580c71f49016e07280c280ab01540128039002a08a403f80e301da016c71b8e3b01cd03b673b8e7301cf0e1c30040e38072005426a85af01ce038c2a38415089e1144b408407208e155c90840e7807200a421f865f0c022194431886723ea42546fe926b248e458c08c823d03a216b403e40e3805210fc26a85470c025154432886301b647d484a926b010e044408c814300fa0f140c580e30146155a03fc39900ab00e4a4f805500fe3d4429f8039002a3ccc2278db1005210fc114941b10ca218c43c90952862021ca1d823d02863c0c1a380e709be446c03e870f228e108c8b08f5a8187113c1ff83f5018501fe00a843f00fe03bc6c68d9101da3cba077c43f00b636946d48f4f01db180425b80ee81cf446c25a8af11fee4c4203fc0391a2608f403f876d0cbe0f3c11680ed087e116443190951a2617b43e180f10a7e12dc07d943b27e235dc07340f18bda10fc22c88651b3a368477f84bb26f2039e07389b481db10fc014845910c6425404388651016344c11e85ed0f8603b429f84b701f6052c18093f1292227444da81d105321a1c10881be81db0d1c132407f89aa155c0b782290bda01fc07680e280ff10fc3e18d13038e09946c28d8900fe12dc07340ed887e00a422c8863212a021c0a183c50246062c06d86d10602368c1a340bd9eaa50ec7834055807200a421f949f09aa08a402a85470c02218c84a89a52862021c781823d028603547ad80e301790156a4f805481cb197422883ff0562166c1fa848d09123ed43248f7f0ebe078c90c85de80ab039400a843f134a015402d886901d9015621f8da51b52015478040ef90c60e1c003925e81db3be40298f1a8147055426689e122d20c8c05392750145039611480e481cf10fc014845910c6425404383910492497c0038f0901be046a072cd13047a10fc014845910c64254043814301aa00e421f845910ca16bc26a85ed0f8626940718ef7038e1d049bc870b0d9e27bc4f5891f0516065a071c3c5044e5344af880c90dee035e170832e8147089c266810b0146278206ac65f10bd032609894d1044e0af4af886f70e761a0433f847d2a760afa063c119068e01f2061c65d07fe083c0a840a5844a03ba050c0db011f089cada405b8cba0ffc02d407f8e160b2a02dc59b0b0e07ac2ef405984ee3fe202bc3ff210a15d4a29842f00ca0ac41a6893702c901562f6860110ca0e1c003937880a7086c13b404982320a8201dc873249100be2f6931480571db432d804080430f24398861f0aaa1ecc36287d0803b007401081ef0b0e04c40bf4021805602fc00e85e3003a04c4074802b017e0f2402580490aa6062c0108037089a3fbc4db83b8804300ec01580bf003a012400a813101d20f242a9818b028600840308f0b1e5a) (ReplayFast.packedGroup 6 0x155c05540a387460d94397837c80ab5a247a5403b8076015403e80251cdd01567ac80cb24d900ee96c803b00aa515c012842d087e08ac4ae858b08b2257c432886b10ce47d443a8dfd24d64bc47ce850b054e11d423e80a30e0a43ec07789270e9225ac97a40ef845610b41e786650f1a070470840a38c524dbc4db8faa80ab10fc012845912be219410891f524d60444051403ba5b2015484a88630076117a073c0e724ba0f14077853b027210fc22c8863212a11e48e2908f21460d9433481c920f103be09c83c5087e11e4847866908b6218c84a8025005250c405595ed2921039e83591b51f35038e7818f512876032e84a88632ac102ae014898d28a9028e2c58067013e25741d894dd2bc6070c33284d101ed01569368f4a807715044d74001800200ec02a80a3087e10bc01c8eb30a8e11644328879015603bc74a40ab80723acc3e1812c814700ec000805501463a5474080391d66151c05540a380723a044d28eb3061a3ac202ac0010076015475a80a31d2a12ec06580f11d65032e74a843d235e032c04140a39d6a039c4d28eb080ab000401d8e81012e01547588eb5087a151c4d280a31d29015675a825b049a17bc47e93f08077015400080e3007603ec01c80151f8218044328879031e06da07dc039002a3f0400a89a502563ef201dc055000200ea071c00100aa0054785803b0072271c7e0403b802a00ec7e140e1a4ea2ce2066c09b00fd030e061845e80ff4c3c93a847d07de36ea02ac00100fe015407080cd089e00e42178065045237cc7b588051fbe24dc04d85470c02219443c813b24ea020c08b876481c3015401c80e1019b10fc09d80cc81c303844d28fde81c300a421f941b10c6425404381430452066a03fc00100aa0384071843f08b2219443c807f1eda3fa42a380ef82760762071c00101c201542178839134a45fc108866b01c63f7c7f0925b0081038e335850300825a247f4870b0351038602a842f00ca46bc04180e301de12ec08b86d501c2113426b883f00da154c196812f062e151c5ae40efad123db2071c055046e20e2070d6891fc103363e1808280ab025c066805501c200e44e380ee81c300e4071844f04523c446c18ef5087e00a425d85470c02219443190950112021c11e814501c20ffc158859b1f6a298c290865281c310fc01c8f1501c24d22071c0e3004a00a43cf830d1ed5038e4028ef480ab033402a80e281df26147b540e38052038c012843f283242b4a478f0910ca074406d91f52ca649ac7b5811107d9038e01d8f1681c3001c0718910819b025c066803901c22aac4d289c71fbd038601c80e1004a14fc21d9455128a036ca7c8f2081c312dc29f843b089e00e41148d831e2a00a4a0d886510c6425404488db029617b49a483011222038c158859b1f6a0382071c9191b0235f405f8f230eda2414343949081c311fc84a885b0112144c11e9532819b025c02a80cd155626947ef89411fc1033621f84d50452140c29f84b7019a0ffc0708025120e044412d917f0b9a105420b83f5028d038678b8f15121245da066c66b03be033202ad457016e151c21f858b004a25944a2811900a902deb448f1680ab020c108820d018d000602a8001016d027608a84bb013902dea4f80b7002a3a142a3843f01463a6205bc015016e03842a5853f100d038605b80e3087e00e4767845b251e219205bc0e101c603e40778015016d03e600a8ed081df038c00a8e9909760454ae1857f1bfe266a070c9a501c1038e00a8e8481c3529400a8ed101c63b3205bc9411d9d000602a80008157117c07c8864814703ec070845a813b17bc10c8317081a1fda000d49f0452027400080ef014602dc05540f9a3ea087493f40b7887e02dc07c89a527de041e10e91f51c0601ac03940f9816e0c3421f84d501f252ac74f92891c0608743e7886524be116c11389890cbe3b8205bc43f016e26942a3860101f63a8c070c865000e080205bcd711dd2506c43195eb068e3a8a055c00101de3bc421f80ab1dd6151c22d8865134a47d443c80fb1d4a001ca6d927f0c0a4de2055cd752836218caf583471d49028e114809d00020f1407784d51d22354c747844f01563a2c11380a301365344af880c90e3e4574a7d85a113ed02aea0d8863212a12dc21f8d5324be003496f83471cfd000607780008093046425e4001887e00040248e8300fa151c22d8865134a47d49448e96809310fc02487c31d1d000621f84d5015600047418e9704ca06741194001887e02ac0708001044a0b1c05b4001823210fc77480011d4503867478e8b01c239fa055c43f023e027c2a3845b10ca02ac7418dcb00f902ae21f854708b6219449991f5020e0464039821d0155041e3d08e8e81df00e46ba817100723a4401c8ec50232041c75284bb01dd041e4d280391d8a0464775866112b90276a4f809c81c31c4c08b894a816f099477482771d3d027611480e1016e02744d281070a8e10f422d886529a221e438294db12823a8a083c44d045e031e0b882bd0b16031a05bc09d016e52ac2a3843d01f6116c00392f681f7116c43291f523a201ac48340b7887a58a443180b701f335ac1a340ed845e1cbc332834506fd0386114809d01c23a3c0768e7f097603c62a3946b22ee218c006879281db08a404e8d53068d039e21e80e3a83602dc43140e1885a)) (q (ReplayFast.packedGroup 6 0x2a7c14a400780024abc003402d83d200361138050800f151c03f8001003a0254a35886b10c622e406180c70422001c006801504360352006c00103d242542f4843d06c2404411e866922ea50c4a10876d001a00b4b08839527e2053c25c88e6800f51ac431909510ca47d400a84bb2a625844003891912224b7c8e886690aa63cba063d46b10ca24cc00a800124b64034aa08713018e03564a08f1a818f159c0f4809504c60f141138361020237445148a1d04c228bc2d981bd07020eda061c259000101fe0008037880200dc850801c80d7077c0204059826e01940098e1321aa4614166804b12e605b436f891280ab084402c400b87fe0d347114001800224b40054047871e1652005c00b00aa030c00a803900aa002ca52804725da358c18d8ecb0222162c11b854705fe12ec41c8e98808f00e402a800b1da2529400081fb1d09002e0058135018d002e035805500163bc4063842f1dc60354774941b10c635c4023813b00fa20447518f2508ea11f43c2807e81ab01ac02a80c7085e01946b88047001600ec778400b80d601540638ee3000258a409d800b00f9031e03580551d1e0e0c000406b80d63854035803900aa011c00080c7087e2ac4906858b01aa035c6a98e8b0d3e1504741800b08bd035e0fd8000818f0004131809700721134260825b12ba497406a824711f628ec97c866f273a153c8b3406bad1a015401c800128ae035421e806b03f63a22035c0390002098c06a843d04b6162c04b93bb00d621ac74685471172091ca768a3b146a163c33787a7018d035600083831d21031e51b8a3d0b6228e2041c09b082e132c03f402388a2008a035c8d5000101565208000805f044c03540238eb2196c3244013886604dc86a8e130aa21304032845122ce25cc02a83968003004c011802f00ca0004757842b1ab608a421f80151d5648340a08e1522fe020c759821b0bda116443289330c1a182c382870d0ace408423880c7089e0ff2063c06d1d6a096c335824d008228ec621807726e500be00980231d02356c0008eaf045210fc00a8eab018e00e4759845910ca24cc0838067005d031e00980231d02000475780c725b23aca063c0230026056a02ac43300ca4ef42fd844f026e384c2a890d50a5625cc24487fc805f48342f6842b238a159c2be860b0fa2086c9a1887b0105008e01781b9005e10bc00980010452379c21f80151f76008c01c8fd700aa3f4c22c886510c604ec49990950106494ca1d85ed0436050c7b2860b0242159c810926f08ea02f6268807e80ab00547dd8de7085e0194114803a805f004c0178055007210fc05e91e51fbe5074431909524a650ec0a181e4817b10fcb18843f08b2218c84a925302865484a1d91e51e2102de215888d05620ffc00b86c907ba470c1a64055802610fc01780552d124b647f44055ac6202da017c01300023c3c21f8023007258c47eb4023800203ac009c023000208a400980bd005e04f400a8d6306363b4402a8ece805f00040118013017a031c01c80c3002a3a148e2856728322194499802e818f00040118013017a031c2e780c2818f03e400a80c6819304942a881550e9a0d7486a40c792823a12061c0151d9d02f600a8eca8027527c01180010452004c06180c9007250648f2929110ca218c0638d711d463ba405e944d00f9031e94880c6819300e47478d53085611e409991e51d16507443289330bda483c06540138046000406180132522479496c8ef11d463ba40a4824d2b61031e21f8106802710fc8e2856724ba4a448f280132832041c4324013887e35446a68e8d1cfe3a447458541029212fc2f4941d22ee219443588630026003400883d512661fc43df909510b6023408295bb0a2e1454128824f0dd618cc242820481873a2421f80c300723b8c063809f1b964fca063ce89087e3fb474e40c381863b8c7728e89283235a4126964d02e251ca061cee512823a22011d49f004501568e292a30ace08442b4403b926e0332011c03b00aa008a05ec55f0e4a534202ac9c70072009478490ad2922036c108821903a2563c03e4023800200ec114802300aa0f148e29291044e21eca68857d014757c439280d70e6d01568f2803900aa3d446d892911e0650ec84a886322f60bd47ad4055a3ca10fc8e292910266116443288631266425402a80bd241a15f42a680a3287617b406140a39b461f442f680ca80ab47142b3855502061c145544023804600a421f803908b2218c84a8087028621944998d13047a366c7a48055078a0d1c0648efd01aa2ada02ac5ed1e3e086c30687050e1a3d3432f82ad1e8a50ec77e911b09be108c38082e28077000401d805523ca0054b44903680ab000401d91e5087e028c02a968920e208ac22689a5018e403c7ce82f88147271c02ad1e500a900ee000803b26a200548188015206e4b6ca0e403b800208a4051803a819710ac23c91c528be13fa051c9c7014502ae0e8813e8147028c01480ab2d125074431909511b650ec4aa40c3a38a4a442b38ef71e0e1c3406140abad1e3d4a051c9c700a900ee01d80a30156032c012843f12be084494880e681974a4407140abad1241c2051c0a30e7208bc1e2943502721ce4948842d12b611e48e28d3b1bae09d427680d68147515c02a843f08b2219443191f5212a49ac088822f087e0f1405180ed12d6) (q (ReplayFast.packedGroup 6 0x22a000c07d0002005400e808903024a0c3ee880b013e067ca2b80d1038a04ac4d2817102fe18f4058409f811200740c092830fba24cc0148247012e0124225862d2a8602c4098825b13fa1b9c26c9548802b068c03e8015239e067a00ac5ef04b206040d1807d0092112c43480b100a605fc03389a5023e027c095885701a245fc1d88417028d0006316807f0002007404480970302091c42281d5002a19ac51d883b14450056044807d02e2084c0584001834601f402484d50c5a0054095853d0002162c11592cf12ba10b40f8878d08ea19942938fab02f2071c2ab86290e9244d46994001825614f425b807f034601f40cf871701a248c40c080290002019c08f809f068e0ec405881470e261e8498888af08de46aa000c24d0bd2112c0bf81990292076c11382bd078a04c4a68808d02f2000438f87dd065e53ec9bc83a112ad066605884d502fe073c0a4915f156900560d1807d0092135400a858b04564b3c4ae842d155a11344d2809b03e21e340b8817f1f56199429380b10c52071c18b873f21f626ac26b4015834601f4024844b033e005406889a5013605fc02980b1044e0af41e2813129a257c437b927504fa06646dd953a83e709342eb41f18b1211f44cd41ef8e1607b65409505150501c60c5818f02ae01c40a241e787a6112c25d811523a244a43e79095105a18bc92341e589ce126427241e3a5ba01ba0efc713077a0112060c02522ad01d688b89db01810186112807480a32dbc9db94ac8093012402881df26b60324018949f02ae0714096968d134a0514081813b00c202c20efc05102950776414810a83b318f408541c5ab2e44f2000c0010389073e00086988397000434e41c9800250b20e3c0010ff1070e00091d88383000438c41bf8002371a0dec0011b8506de0008d648367000472e41b18002418a0d7c00120bd06b60008e54835700046b341a9800237220d3c0011cbd06960008e468163000405841a3800236520d0c0011e81067e0008f3e833b0004725419b800239320cbc0011c91063e0008e44831700047204185800239820c1c0011cb106060008e8682ff000477d417980023d0a0bac0011ccd05ce0008e6282df0004727416d800241720b4c0011db5059e000902a82cb000482b415f800241920adc0011f9905660008fce82af00047e34153800237820a8c0011bb9053e0008de28297000479c41458002413a09ec0011c8504e6000904c826f0004829412d8002412a095c0011e75049e0008ed6824b000482c412380023b7208ec00120a1046e0009066822300047e4410d80023e3a085c0011f2104260008f92820f00046e2410580023e32081c0011f1503ee0008f9481f3000474d40f780023e02078c0011ec503be0008fca81db000476c40eb80024152073c00120c103960008e5081c7000472b40d9800240b206bc001204d03560008ec881a3000479540c980024092063c0011f71030e0008e30816b000481740af80023b52054c0011dbd02460008eac81130004786407f80023cf203ec0011b2d0146028804880c317a4225824d04360c5caed808880a30b2400e81f5067e000400e809503ea488c6ca8d971e5604cc074835b01a216140c38f3b1e86050c28c40498002012479c904d00a23b54097949f1f8e597c4224051800201249578f38809304cc0288433244643a409a804880a30004030801d00a10186000921f00a33a1c0008d951b2e479494892351e763bec29d855503963d0a024c62d080e4bb4335825b049a3212013c3a12cf100560008f3d1fb63cfa002c2630452001a000c001000a0072003c095078a59dc09880e902b2018495e4005800248c40008095000e009c00a8049000a02a401c8e3d03d2180443291f5245a078400c884b04aa0a3c14a89a300f9012600081e9000e00e49188005002a49ec81a402d8cbe0f141568913005a1cac57d4005800a00040f480272832219449985ed043a56cc3054005800a48c4000400580a200540008007000a017c7fa400580920012028c5af002a001426a8027000202a4003803900920c341328055012a250c3a081c7015e1c2c54340498092009a002c027087e116443291f51266202c10e922b159203641258e03000a0242016c051078a0ab42a98570804f0004016802680c300645464027800202549528001255e009c0038039002a3cb479988c91e35015604a805f0cbe154c49d83bf03c1014632f83cf0eb2154c54d402780024c9c00081e9027e005400081e9239a001c26a80a90072488c04a8f1b1b263ccc2f6821b00a23cbca0e886512661834382870d1e6e0b4c32f83cf004e05ca028c015000e000491191cd1e623c6c04a842b08a2232c2a880c901ca3be418b8061143e014402a8f3680c3197c52740558d9e3352013c555004d01462a68f36800f000400e8007243e0002013c42b024a131c80093ab2be64bf438e8471016a49d4a22400780fe001c0fc800700fe000400e8027002a25047b99034804f01fc003801500024abc7964007800e0004006cf730039001e03f8001003a00540039045087e003479a8e5b050a018402a8f86801b005400081e90a8e01340068ff8800f005403f8001003a0254003802708c23cca013c0150a8e38f421e8001012a02a40f4845b10ca218c8fa9095245a0064013884b051e022403e823d0232) (ReplayFast.packedGroup 6 0x150c21580bb02d65a0469540bb838e10ac06d847902665a0468a80bb093a208c690416b80fe05e40e3842b00fa5a04b3a89e71626101c0bb816b089e2f742788149288613b40bf9275219e11ac40041b5825606b40bc805f012a48bc03f81c701a2465442988510f7e21bc4f2846f2886159c2de81d124f506b62aa807d04c60b620c9c23d248505f69f3917281fb08fc07e41478e161524149408f8262023a094c025249e075441b4113844e0af4acf950d247d01d685494e32882108c03a410190fa079207ec271102a204c40b880b212a37f4413940e81eb00c42f6802081cb075446b40c5a2821902042c7c7212a021204fc263017e027c5408a6d04461b3c254912f01d9030e0af80b5074e05e2059c3a70191028e81d83a71e9d027e13180bf038e2a0204ec87b0e6d026638586cf03d9022e387815e810f10642fe85fb1b760f8a040c5fd0bc101d62fd91b908fe1572034c22900b501261a385ed221202c200ac40713e90026115878c800f001c058400180ea0274043800100d2012400a842f010204ec058800925061f743ef8933109e550c0b2898f025e059c4a3917f042221140b640098c5a091c0938169096e14f42f49543011622a4335885d114a0022045c5e9089605f4aad846f07a6514c1ff80d481030004217809d010e01a402484d5002a18b4045811102b614f42f48857018e45fc33580410eda1d242ab8192802b005403ad68d0001005603a8001085e005404080b0802b00040348049002a4a0c3ee89331016550c4d281d8802b00040348049010e05a4aa188a9134a03e425d801480eb000409d844b010e00040348049011600a404c80b1013a056c21785e922fe031c4d2807501e10276a4f80008133000409d800100d2012426a844b0c5a02c4a4f815b01de19ac2178713049a096c9258053192e031c07882eb02aa04843a686ff13bd022ea4f8090810f4abc0004075822e022a038c11301f9014686680748013098c004402188821bba00dc11f028d005622589e8800f1c14a6840018002112c003801d012e005400d80250042162c1269247071a1f7406d91f50bee01bc017c11901610086059801d0036112c0ad824d043a175a00dc0b30121005600e844b0c5a00842d78587002a009400d85ff04b6093451b9247071a15bc3ee87df01b6037c06e8883101637f4a0781d105920d4c0c7818b02ae02c40e98315084d006e00a8025003a0b2403840158b0e007404881b7035602bc00a920d00362ac4a21939d0d3e071411880b1024e2584062802e8043112c010802500a2093492387df1bfa503c96c813903aa055a028c025089618b4335807123ca11e4020876d143e2a0453686cf095203bc123838c8043007405792d9003702440b4864b11fd005606a925d015d001e13182290002112c003858b1ee6005400d8021023202c42fb80db049a0e32010c02503c5006e4ae847503e21354216822b0b1606ac0b8878d1f5602c43328629013a47f407c86f70dea3b9a00ac42d12ba08ac2c592d903e211d40d280af1e3a3eac0b892490cca18a405887dd23fa08648fa86f70dea4e2c77381ce800f005413182290002112c0038021003605a4012824d0bde492457a838d0fba086406d91f5016253e48e8810a8037112c2f48087063206ac0938051096e14f41a3801a810f17a422589a506320146225828901f2093410e80530162089c1e2813129a257c459986f729f50086003844b004205a40a2824d071a036c8f2813308f24a440b294390176042c0588099022622b2010c007089617a401091c52522159c2be80510162089c1e2887b01465342028c44b044a07cc11281c3005e03e4982824d2a1d008618c80ae800f112c04a922f02ce487c064800701ae070425b922d00320a3c00dc0b10252076a003c0c302ce269400380f7002f014c058401584c608a400080150b0e07ac00b895d085a0a9200bc2590062112c00b801b02d200940f385ef0dde042c4d28164803717a412c85af0062112c3778021024e066c0cb801a804317a426a82590b5e00c42258869134a02c40e78225011606fc07c81bd0369005e2c38017238a051200bc25907ca16bc9a8821d031e062c0da80ae802b0f945568001002a005c0b680ed01ca06b400dc0251ba9005e1f2840704c608a422594ad10a221541e587e5002e008400d816902ca4bcc2418857096e14f43188512803700c422585e90dde006a010c3e5080e00844ad8144804352b442a87e510a622e42c88031089617a438b8635004204b42878086804316441f28407006218b4906842b242a159c2be85a50e96014468282250d9619a401080b0802f0f942038503002e006c0b4802503ce00d64d2810a803752b442988b9109a24cc2c883e504c6112c31685e924961c5c0ed82510c6a12e40588227078a04046718d050cd21db43a788ed0769005ea5688550fca16441f2803108964d444d28145015e040c38b912901ea021a00ac0310896005400b816d01d617a490f86ef0271005e1f2862d295a16444268933243e48b400c8017003600d414785f90b5602c404f811903b60594241967116f2047c08540158062112c0fa816d01c617a490f89a5000a04e40868015016107d622594ad109a24cc90f922d134a006414780b1013e076c04e810a83b717a411291ea813f3f6c0a24015854e)))) (q (q (ReplayFast.packedGroup 6 0x197c1e789130d52408c01280b1039e1d0c03085fd09961f3c62b88d1212a4b1a026c05b0015012e0a5802d02f215244d2809b006705fc0a5807d006602c40e7821b2316014a019c26304520f1411394d102620af4af886f70e7649d423e9538805b052c03e83cf0cbe154c811875902fe00b405881cf235a086c02985fd0996315c05688d0805b0ab432f83cf12261aa436f82cf29d21d642a993cf2046098c114802d044e1c7c19780e106ee1324a6c400b801600cc00e8067030200de1d380d48067002c003800f006e00cc06a80af07a611144d280f90976012c05489510405012e22283d30cbe154cb10930a8067001c0178041009602c40e78055006615240264033816a00cc07d4055820604dc38682250bda0c5ca5d404b8096038c002404b80960014098867b0d0a1b0c0d481750e76045438586cf1739012e0d28004808326940034037801e002c003818101a2052c22289a502fe01f40298005016100be131822900a9003e8f280068017001c005802f003a019c0d581b70446479405789a501f20a2403987d70f9e1f54407909110fa080c054800f0286020c468400f80ce088c9fc800f267900be003800b23ca269401b802f2462087407c8289031202a201bd1e5134a0f3c32f8553055a1d6448992310e0a4f3ca7486a9043a02bc07c82890bda2bec25d80730fae1f54458887d0c1e5514273402fa46202ba005c0370301001e020800702ca067c0c181b30892009401785af0016059c241898f0566075c426885110aa036c06f810b10f221bc1e587cd0fca4a4490292f311b625a40a281bb08de12dc29e8fb109c212b428988c50d361dbc17e400b801600be0208007033e00940b2804b02ce0acc0eb80db02164a444b495e7028a11bc15e802f1081012e020800702da067c0128165009603940ad404b8082001c0cf802513aa069c0b28029009605143cf801b0215012e0b2802508924a4408581492876312c3ee81d10fe2202c09f8071016101060038169004e001c00e923102ce05948ca88550fca00c422481a7028a59c4065810a804f487c00e4007800e009c020804b0b5e01ac031800101ae04440cd8197088a088c927912f0bae1f5c3e780df01ba091412188b1215220ac28088a10bd501ae0258041004e001c224806b041216bc22480c702a2054c060406b8892009c003820900cf0074048404b8082009c003804b0222019c09480a280cf001c0258063803a049a025c027089208240208007003a031c04b84070906075c53080f10d5e033c4b440418016001c00e8027008204440758129024d01060258007003a009c04b80bf008201ac114806700c501ae003804b017e01042a1801d012e112422780270446245c0358a75085601e42eb823d02c65a0411684f1013d01e621580ed0d9e0272031c0bf02ae2a94077404b8eda112400380270082012c031820900cf00740a780910052009400d879f01e1018e104876d0082012c0a782f502ad01260ea82172969009e003812b011200740c08029004e0ad40a54027834604ac01380b701a2075c0bb4027800e068c03e82f50346007405f80ba802321a4058925f10ee1fb2003c011011a009c10e8049039204140318127005200948b9912f0fa61f546fe887d03be001c1de4063822a025491880d707a6111407481e900c6044c41780b080930044013816f00920232013c08d0a7a12dc0088027014a02c402dc02529a217b410e960e804f023429e84b70892004426a802700ce025402d855701d257a405887410e261fb44eb895080cf03d406a405b89aa025432f83cf04c608a40f4829d244a0d640f04027a4620874224802700f203e2013c1ab04c608a400d4011811a098c114812b0022016c02f80d1186a0602008c08d025604cc0c08011186a0342008c08d025604cc0c084d500ce00442ab81c702fe052429e84490bda06641e28131044e534402895f1004e2f4a008c17f0a7a11242f68199079e00a411395f106264a0400888b680cf098c114807d0037019c269801b082e133c05e4133811a04ac04a922f01ea034204ed681150102360b58263045202740c7818b025a112404685af00b6017c06480c1015d023609681a504c608a404680af004a44cc91580db0f9e4254854943b11b646540818143019225a488d8475082e02f2046c12d0892069404a922f019200c4241919510a221541e587e50196040c0a484bf1186146c046853b1f661d1c11e83cf0cbe0a6a065c0e9012a098c114811f0b0a06440c38557028648cc0c9808c813b05ac04e805f059103064c7884d10aa47d43e687e502f902761318229019600fc0d69291018205bc4ad8133013a101a060c1ad007e03040da92268183112436482e705c21b0c0d480e302ea057423c81490d9e2f245e6849d018106d613182290266027623c91c5085648342be87d109fe02740588363044a4d0c89780db0ea1032e1318229243e049c099929101f2052423c91c5035610ac906857d0fa217b427f80cb013a22a40589091218a15b20d6c26304520f3c32f85552b4248d20b5c263045204ac0a581ad02f2150c0b580b701a2230c0bbd29102fd05ae0da81ad04c608a405d81c70856098c114895b02664a44b408407089e05fc23c91c5085601f4906857d0fa213fc04e80b10c2a43ec18b89ab09d902ee0bc81c70256) (ReplayFast.packedGroup 6 0x594224882911d2042c3ef801b109e263c0b3400f800e000c4ea800f000e000c0088165028202c4049815b10b20772008d0e10005002eaa985c10851001e0018065000e10bc49b800b007e114409d80b10436004400982f30032007c1968015022e005a00ac065085e24dc08381a9019a03dc222896d0029005e3898317002d007ea4f813b085e019449b84510242055408784cd06aa45a44b191470652029c29c9275261e034c22e805712e1006609d80b1085e019449b813d034a269406681030d460322009c13b085e114403290e10026483401e935b00b10046001949f027602c4003842f00ca24dc2288229001e0bcc0088713134a04bc19681cb01e2045c5b1401798a2463c03b8b628023527c0ab400b800e000c005813b01620194217893704c600740db81ab134a03340e190b501a9003e0a080128017000ca4f8066800f00440058111002e04b40b7819d000604bc4a38211000e04ec058823f0f4222a484a90c511d24624404801b0209002e2248003002e00442178007005204ec058801900164d6c8e9802b0d5e155c4b58741001e346c24182b50191002e22480290092002a00cc229029e055c2f6805310ae03c400d80c6802f000c003803f03710056014804902190046a4f8002801f1c34389813680170ad409c40078006001c093800b015e004407c8449001e01ec00b4011815e4d14007c067027602c40b087a080172814033885901f2050441480b0800f4abc001400583aa085c07e4003800e000c0cf800b001e0514002801d012e05a40148025134a042c25d811523a21f3c3e987d5215237f443e801102ce11141f488e325ae0112008d1d10faa21f408a84bb13aa069c22883ff111a166c7da83f90046057c2a483eb1102138c058870508de04c400c919f0ec23dfc19d8d3e8017000c0cf800702da001400e815b02d20754014802522c61f248fa800f028a474401a4005800627540d3819f000e11440078145001605a4017923102be059c1e98445134a042c25d800501620fac43b90a9105a14042f3858f0f460782005c029004a2694085811523a24c643e987d503a237f443e804501b60ef4047870501620ab40454003800e000c005801d012e00cc8f28011004a00544d2801f005a088c92787d70f9e1f4c3ea88b1215237f443e80370082080c061404181ee03ec22288e3028d00de92787d510fa1f4c6fe87cf21520094014865b006e03dc08a81df03fe02c201bc553261500b62288229029e03c4063804123a2196c3e780810059007e0598156802b00cc00380030016007404b91e50022009401485af07ca0ffc2cd868907f2269400f80150082088c92787d70fa61f54458880f1bfa21f401b811503be02c40988a0b0bda55248ed81950e22011a01bc223006d0106078806300d900560ab8103249e1f5c4cb88b10f9e088c11f801523b60734ac4856703a227c4058403784ba03ea00fc65b0eb203149094011803a019c0578037036e06ac1ff82b10b363ed41fc848d004602a43858549134a007c07c8289016209bc0084033801600740038181011200a48f2814b0066034422289a50d5605fa019c0070006002c00e8097030247940a58089034601f47da83ff0562166c1fc802302f21c2c2a489a502fe00cc05881cf0e820eb4ade8a10806712340d1807d04de0044aa480151151006600c82b9260d00568629095047e469c0798aec802304c42288a03140e284429085230ca6284c9a5804f0eee0e7c50c400b8006001c005801123ca269402187cf006600a413180690452197422880410102005401684bb0351010e012806f10d2073a020c02501ee47443e987d51bfa21f40228203077a1b0405a4033a3ca009413180690452197422881a5019202049fd802d80ea538c2c180868023098c03480d1088a47944d288690021005622283d3105a179ca714011829605fc25d83d30162073c417400b84c601a402f818101aa0f4c222803123ca02bc00580a90a92269407c84bb0021002e1e99023055a03e414487050bda12ec9bc8413109a0402001c007001600fc0168097000600940078015006603bc09c80e704461c2c3944033817e04a40ab809900d9005601280290aa6408c00a80ef0272043492781150f9e1f4c3ea90951bfa21f40ef80b1079204c40c8818d1406036c0a18042802b0094014812902ae03c48e887d30faa37f443e804503be036ca4380b0800700fc04b91e50296000c0bc81c7017e07ba001c07f0112075401f80970aa6000c2038a2114c64f44533849f095612945308015203a297a001c07f011207548f29023029605fc25d81a300fa00cc05881cf010623440a18041000603fc3fa87f311621f84a81840b24a50106a078c4b0f92102c46640338aa6022403f803f012e0f240988191031a036c0a1808523f100b6003800b0052003c01f804b080e00b4020804d004a114402d80b1039e1d04112806100aa1f3c3e987d50e2637f443e8a6918ba44240ef828b0bce538c07b402d829600b40bc81c70e16269401987411a16276c85183e08067052c0bc870b0a92071c09880511a1600cc34095be80c7045438585490639012e003800b001e012c020804d004a018c05881cf044a018402a912f0faa1c4c43e9109077a104407d85490fd9018e0058007001e016c025404d8016003c003804d055a)) (q (ReplayFast.packedGroup 4 0x8642a486cf18d628cc0bd8b3a800f0034002c003000206c40078007085e000c000800b0052004408e800501b2111487489a502b21aac0844005800e4d6c0018001000e10bc8748159001600140d74011a3ca003e007800300020474092800b0052001c21790e9056a0562007c00700060004092800f01b2075c42c8108801f04d4003400b8002000c00392af0245001e0038003000206c40d08123005200940058159249e04a43e987d5035e37f443e800f01620b24008811c801f0004001812302b2493c3e98dfd025206bc0988025281e49a40e880db057a161c05c400b8002000c0d080070246009401481b10016047400780b1023201843e987d51bfa21f4008c1df0212269402e8124801f04c40008003034200940078125134a042408a91d126321f4c0e88dfd014249a2007c00100060684012802902e61e7c1a38108801700040018123004a4a448f28109024a0524224814d189602ac058400780060004013811d003a06c491881e901b2111401880e9011e02c42f68053004204944d28108800700e40038003255e05a4014842f21d2056c097800f028a27540d38065027602c411f801108a2269401d800b0216059c08b831706ae111440f8b5b02be050c20392990b6900460038003085e4abc874813b0162056c0b489d5034e) (q (ReplayFast.packedGroup 1 0x2c412d8025023208fc4fe8ba1023e0422004c0050006000496581a1085a06140b992cf12ba002411592d902e2198c3328527023a02c40d7811b0232) (ReplayFast.packedGroup 0 0x30002001400380090246056496c811d02e65a340b881a1012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35560 : (runProg 6 (evenMask 217) (s35560,get4 s35560 0) p35560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7708 u104 104),(R u1 Z3 1)⟩,⟨(R u21 Z1051 21),(R Z4756 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u98 Z1848 98),Z5347,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2758,Z6497,Z2758,Z2758⟩⟩,⟨⟨(R Z298 u66 66),Z3749,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1237,(R (R Z4898 u8 8) u56 56),Z1237,Z1237⟩,⟨(R u44 Z2172 44),Z5527,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2933 121),Z6719,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4002 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1421 91),Z5036,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R Z5771 u36 36),Z2381,Z2381⟩,⟨(R u121 Z3150 121),Z6928,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z821 80),(R Z4330 u36 36),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1553,Z5172,Z1553,Z1553⟩,⟨(R u82 Z2580 82),Z6055,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3283,(R Z7362 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7731,(R u65 Z31 65)⟩,⟨Z1110,(R (R Z4789 u8 8) u36 36),Z1110,Z1110⟩,⟨(R u101 Z1897 101),Z5370,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2800,Z6528,Z2800,Z2800⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3789,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4916,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z5593,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2952 57),Z6775,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4046 u8 8),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1477,Z5071,Z1477,Z1477⟩,⟨Z2414,(R Z5832 u56 56),Z2414,Z2414⟩,⟨Z3192,Z6987,Z3192,Z3192⟩⟩,⟨⟨(R u82 Z913 82),Z4478,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1591 91),Z5192,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z6083,Z2632,Z2632⟩,⟨Z3304,Z7392,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z155,Z3614,Z7790,Z155⟩,⟨(R u21 Z1152 21),(R Z4827 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1969 37),Z5417,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,(R Z6605 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3841,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u74 Z1352 74),Z4947,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2304 101),(R Z5659 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6835,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z717,Z4146,Z717,Z717⟩,⟨Z1508,(R Z5105 u36 36),Z1508,Z1508⟩,⟨(R u44 Z2440 44),(R Z5864 u56 56),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3208,(R Z7014 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z964 91),Z4598,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u80 Z1642 80),Z5253,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2676,Z6252,Z2676,Z2676⟩,⟨Z3337,Z7657,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3670,(R Z7814 u104 104),(R Z191 u66 66)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z4860 u8 8) u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u57 Z2076 57),Z5478,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2896,(R Z6622 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z3881,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1389 91),Z4995,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),Z5705,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3103 u108 108),Z6869,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z805 80),Z4222,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1532,Z5135,Z1532,Z1532⟩,⟨(R u121 Z2523 121),Z5994,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,Z7334,Z3257,Z3257⟩⟩,⟨⟨Z1021,Z4686,Z1021,Z1021⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5313,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2697,(R Z6463 u104 104),Z2697,Z2697⟩,⟨Z3386,Z7680,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7718,(R u1 Z9 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4762 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z5351,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6502 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3756,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1242,(R Z4902 u8 8),Z1242,Z1242⟩,⟨Z2207,Z5567,Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z666,(R (R Z4011 u8 8) u36 36),Z666,Z666⟩,⟨(R u91 Z1427 91),Z5042,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2390,(R (R Z5784 u36 36) u56 56),Z2390,Z2390⟩,⟨Z3170,Z6971,Z3170,Z3170⟩⟩,⟨⟨(R u80 Z825 80),(R Z4355 u56 56),(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u27 Z1560 27),Z5176,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2584 98),Z6059,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨(R Z3290 u56 56),Z7369,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R Z7772 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1133 82),(R Z4802 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z5398,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2804,Z6532,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z486 74),Z3810,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4921,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z5601,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2973 121),Z6818,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4074,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1495 u85 85),Z5081,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2424,Z5844,Z2424,Z2424⟩,⟨Z3196,Z6991,Z3196,Z3196⟩⟩,⟨⟨(R u82 Z922 82),(R Z4499 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1598 91),Z5206,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,Z6087,Z2644,Z2644⟩,⟨Z3308,Z7634,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3620,Z7796,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4838 u8 8),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5433 u36 36),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2853,(R Z6609 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z529 27),Z3860,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1372 27),Z4963,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),Z5673,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6848 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4166,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1512,Z5115,Z1512,Z1512⟩,⟨(R u44 Z2447 44),(R Z5871 u56 56),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3219,Z7024,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z977 91),(R Z4634 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u80 Z1648 80),Z5282,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2681,(R Z6264 u104 104),Z2681,Z2681⟩,⟨Z3352,(R Z7662 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z247,Z3692,Z7833,Z247⟩,⟨Z1206,(R (R Z4866 u8 8) u36 36),Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R Z5490 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2906 u104 104),Z6662,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z3890,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R u91 Z1393 91),Z5000,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R Z5734 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3111 57),Z6875,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4239 u56 56),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1539,Z5146,Z1539,Z1539⟩,⟨Z2542,Z6008,Z2542,Z2542⟩,⟨Z3262,Z7339,Z3262,Z3262⟩⟩,⟨⟨(R u82 Z1027 82),(R Z4711 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1787 u36 36),Z5320,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),Z6474,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3433,Z7685,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,Z7722,(R u1 Z16 1)⟩,⟨Z1095,(R Z4766 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1885 37),(R Z5359 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6512,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z391,Z3775,Z391,Z391⟩,⟨Z1246,Z4906,Z1246,Z1246⟩,⟨(R Z2219 u108 108),Z5578,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),Z6729,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R Z4023 u8 8),Z671,Z671⟩,⟨Z1446,Z5049,Z1446,Z1446⟩,⟨Z2401,Z5793,Z2401,Z2401⟩,⟨Z3175,Z6977,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z829 80),Z4394,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u27 Z1570 27),Z5180,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,Z6067,Z2600,Z2600⟩,⟨Z3294,(R Z7374 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3578,Z7782,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1137,(R (R Z4809 u8 8) u56 56),Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R Z5404 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2821,(R Z6572 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z497 74),Z3816,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1330 u10 10),Z4930,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5633,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2977 121),Z6824,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4106 u56 56),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1500,Z5086,Z1500,Z1500⟩,⟨Z2430,Z5850,Z2430,Z2430⟩,⟨Z3200,Z7005,Z3200,Z3200⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4530,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1628,Z5240,Z1628,Z1628⟩,⟨Z2649,Z6092,Z2649,Z2649⟩,⟨Z3312,Z7639,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z176,Z3647,(R Z7806 u104 104),Z176⟩,⟨(R u7 Z1168 7),(R Z4846 u8 8),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z1998 101),Z5452,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2857,(R Z6613 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z550 91),Z3866,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z4979,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z5688,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3071 44),Z6854,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨(R u80 Z751 80),Z4178,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1516,Z5121,Z1516,Z1516⟩,⟨(R u80 Z2465 80),Z5955,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3236,Z7028,Z3236,Z3236⟩⟩,⟨⟨Z989,(R Z4659 u56 56),Z989,Z989⟩,⟨Z1654,Z5293,Z1654,Z1654⟩,⟨Z2686,Z6449,Z2686,Z2686⟩,⟨Z3373,(R Z7666 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3725,Z7840,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4879 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u98 Z2148 98),(R Z5504 u56 56),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2911 u104 104),Z6680,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z619,(R Z3974 u8 8),Z619,Z619⟩,⟨(R u27 Z1397 27),(R Z5018 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2366,(R Z5747 u56 56),Z2366,Z2366⟩,⟨(R u121 Z3132 121),Z6881,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4258,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1544,(R Z5161 u56 56),Z1544,Z1544⟩,⟨(R (R Z2565 u18 18) u34 34),Z6020,(R (R Z2565 u18 18) u34 34),(R (R Z2565 u18 18) u34 34)⟩,⟨Z3267,Z7344,Z3267,Z3267⟩⟩,⟨⟨Z1032,Z4726,Z1032,Z1032⟩,⟨Z1801,Z5333,Z1801,Z1801⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6482,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3443,Z7699,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3548,Z7726,(R u65 Z25 65)⟩,⟨(R u21 Z1103 21),(R Z4781 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1892 101),(R Z5363 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2793,Z6522,Z2793,Z2793⟩⟩,⟨⟨Z406,Z3783,Z406,Z406⟩,⟨Z1250,Z4910,Z1250,Z1250⟩,⟨(R u44 Z2224 44),Z5587,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2946,Z6770,Z2946,Z2946⟩⟩,⟨⟨Z691,(R (R Z4035 u8 8) u56 56),Z691,Z691⟩,⟨(R u21 Z1461 21),Z5061,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2407,Z5820,Z2407,Z2407⟩,⟨Z3183,Z6981,Z3183,Z3183⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4422,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1584 91),(R Z5187 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,Z6078,Z2621,Z2621⟩,⟨Z3299,Z7384,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z7786,(R u65 Z129 65)⟩,⟨Z1141,(R Z4821 u8 8),Z1141,Z1141⟩,⟨(R u37 Z1959 37),(R Z5412 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),Z6590,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3824,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u74 Z1345 74),Z4935,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2284 37),(R Z5647 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),Z6830,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4126,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1504,Z5091,Z1504,Z1504⟩,⟨Z2434,Z5854,Z2434,Z2434⟩,⟨Z3204,(R Z7010 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z936,Z4546,Z936,Z936⟩,⟨(R Z1632 u16 16),Z5245,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6246,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3316,(R Z7652 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z187,Z3663,(R Z7810 u104 104),Z187⟩,⟨(R Z1196 u85 85),(R Z4856 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5469 u36 36) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2889,(R Z6617 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨(R u91 Z1384 91),Z4986,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,Z5695,Z2339,Z2339⟩,⟨(R Z3099 u108 108),(R Z6859 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z760 80),Z4202,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1527,Z5127,Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z5982,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3245,Z7034,Z3245,Z3245⟩⟩,⟨⟨Z1014,Z4670,Z1014,Z1014⟩,⟨(R u98 Z1752 98),Z5304,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2692,Z6458,Z2692,Z2692⟩,⟨Z3380,Z7676,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z289,Z3743,Z7847,Z289⟩,⟨Z1232,(R Z4887 u8 8),Z1232,Z1232⟩,⟨(R u98 (R u74 Z2161 74) 98),Z5516,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨(R u57 Z2929 57),Z6704,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z628,(R Z3990 u8 8),Z628,Z628⟩,⟨(R u27 Z1401 27),Z5026,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R Z5761 u36 36),Z2377,Z2377⟩,⟨(R u121 Z3142 121),Z6923,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z817 80),Z4290,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1548,Z5167,Z1548,Z1548⟩,⟨(R u98 Z2573 98),Z6038,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3274,Z7349,Z3274,Z3274⟩⟩,⟨⟨Z1040,(R (R Z4747 u8 8) u56 56),Z1040,Z1040⟩,⟨(R Z1814 u97 97),Z5338,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u101 Z2734 101),Z6489,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3451,Z7703,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R Z7709 u104 104),(R u1 Z5 1)⟩,⟨(R u21 Z1055 21),(R Z4757 u8 8),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1854,(R Z5348 u56 56),Z1854,Z1854⟩,⟨Z2760,Z6498,Z2760,Z2760⟩⟩,⟨⟨(R u7 Z320 7),Z3750,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1238,(R (R Z4899 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u44 Z2175 44),Z5529,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2934 121),Z6720,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4006 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1424 91),Z5037,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R Z5775 u36 36) u56 56),Z2382,Z2382⟩,⟨Z3155,Z6929,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z822 80),Z4342,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u27 Z1554 27),Z5173,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2581 98),Z6056,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨(R Z3285 u56 56),Z7366,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3566,Z7732,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1111,(R (R Z4795 u8 8) u56 56),Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z5371,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2801,Z6529,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z443 65),Z3792,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4917 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),(R Z5594 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2953 57),Z6776,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4050,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1483,Z5075,Z1483,Z1483⟩,⟨Z2415,(R Z5833 u56 56),Z2415,Z2415⟩,⟨Z3193,Z6988,Z3193,Z3193⟩⟩,⟨⟨(R u82 Z914 82),Z4486,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u91 Z1592 91),Z5196,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z6084,Z2639,Z2639⟩,⟨Z3305,Z7394,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3615,Z7791,(R Z162 u8 8)⟩,⟨(R u7 Z1154 7),(R Z4831 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u37 Z1970 37),(R Z5427 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,(R Z6606 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4949,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u101 Z2307 101),(R Z5665 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6836,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4147,Z724,Z724⟩,⟨Z1509,Z5108,Z1509,Z1509⟩,⟨(R u44 Z2441 44),Z5866,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3209,(R Z7015 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z967 91),(R Z4606 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1644 80),Z5255,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2677,(R Z6261 u104 104),Z2677,Z2677⟩,⟨Z3339,Z7658,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3689,(R Z7815 u104 104),(R Z193 u66 66)⟩,⟨Z1201,(R (R Z4861 u8 8) u36 36),Z1201,Z1201⟩,⟨(R u57 Z2080 57),(R Z5484 u56 56),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2898,(R Z6624 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z3882,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u91 Z1390 91),Z4996,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R Z5712 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3105,Z6871,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z806 80),Z4226,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1533,Z5136,Z1533,Z1533⟩,⟨(R u121 Z2529 121),Z5996,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3258,(R Z7335 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z1022,Z4690,Z1022,Z1022⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5314,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2698,(R Z6464 u104 104),Z2698,Z2698⟩,⟨Z3388,Z7681,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3519,Z7719,(R u1 Z10 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4763 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z5352,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6503 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3757,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1243,(R Z4903 u8 8),Z1243,Z1243⟩,⟨Z2209,(R Z5568 u56 56),Z2209,Z2209⟩,⟨(R u121 Z2939 121),Z6726,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,(R Z4014 u8 8),Z668,Z668⟩,⟨(R u91 Z1428 91),Z5044,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z5786 u36 36),Z2392,Z2392⟩,⟨Z3172,Z6973,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z826 80),Z4358,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1564 27),Z5177,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 (R u82 Z2586 82) 98),Z6060,(R u98 (R u82 Z2586 82) 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨Z3291,(R Z7371 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R Z7773 u104 104),(R u1 Z92 1)⟩,⟨(R u82 Z1134 82),(R (R Z4803 u8 8) u36 36),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z5399 u56 56),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2805,(R Z6569 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u74 Z489 74),Z3811,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4923,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),(R Z5604 u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2974 121),Z6820,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4090,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1496,Z5082,Z1496,Z1496⟩,⟨Z2425,(R Z5847 u56 56),Z2425,Z2425⟩,⟨Z3197,(R Z7001 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u82 Z924 82),Z4502,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨Z2645,Z6089,Z2645,Z2645⟩,⟨Z3309,(R Z7635 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3642,(R Z7803 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R (R Z4839 u8 8) u36 36),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5443,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2854,(R Z6610 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u27 Z531 27),Z3861,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z4964,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),Z5675,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,Z6850,Z3052,Z3052⟩⟩,⟨⟨(R u7 Z742 7),Z4170,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1513,Z5116,Z1513,Z1513⟩,⟨Z2449,Z5879,Z2449,Z2449⟩,⟨Z3232,Z7025,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z980 91),Z4646,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u80 Z1649 80),Z5285,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2682,Z6270,Z2682,Z2682⟩,⟨Z3353,(R Z7663 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z264,Z3694,Z7834,Z264⟩,⟨Z1212,(R (R Z4867 u8 8) u36 36),Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z5491,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2908 u104 104),Z6664,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z3891,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1394,(R Z5013 u36 36),Z1394,Z1394⟩,⟨Z2356,Z5735,Z2356,Z2356⟩,⟨(R u57 Z3112 57),Z6876,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z810 80),Z4242,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1540,(R Z5152 u36 36),Z1540,Z1540⟩,⟨Z2552,Z6012,Z2552,Z2552⟩,⟨Z3263,Z7340,Z3263,Z3263⟩⟩,⟨⟨(R u82 Z1028 82),(R Z4715 u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1788 u36 36),Z5327,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2706 37),Z6476,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3434,Z7686,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,Z7723,(R u1 Z17 1)⟩,⟨(R u21 Z1097 21),(R Z4767 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5360,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2784,Z6513,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z393 80),Z3776,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1247,Z4907,Z1247,Z1247⟩,⟨(R Z2220 u108 108),Z5579,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),Z6730,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z679,(R Z4026 u8 8),Z679,Z679⟩,⟨Z1447,(R Z5051 u56 56),Z1447,Z1447⟩,⟨Z2403,Z5799,Z2403,Z2403⟩,⟨Z3178,Z6978,Z3178,Z3178⟩⟩,⟨⟨Z830,Z4398,Z830,Z830⟩,⟨(R u27 Z1571 27),Z5181,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,Z6068,Z2616,Z2616⟩,⟨Z3295,(R Z7375 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z7783,(R u65 Z116 65)⟩,⟨(R u82 Z1138 82),(R Z4810 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1940 101),Z5406,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,Z6577,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z498 74),Z3817,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4931,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5635,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z6826,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4110,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1501,Z5088,Z1501,Z1501⟩,⟨Z2431,Z5851,Z2431,Z2431⟩,⟨Z3201,Z7006,Z3201,Z3201⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z4538 u56 56),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1629 u16 16),Z5241,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2651,Z6094,Z2651,Z2651⟩,⟨Z3313,Z7640,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z177,Z3649,(R Z7807 u104 104),Z177⟩,⟨Z1181,(R Z4847 u8 8),Z1181,Z1181⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5454 u36 36),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2858,(R Z6614 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z554 91),Z3868,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z4983,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R Z5689 u56 56),Z2325,Z2325⟩,⟨(R u44 Z3072 44),Z6855,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z753 80),Z4182,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1517,Z5122,Z1517,Z1517⟩,⟨(R u80 Z2471 80),Z5956,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3237,Z7029,Z3237,Z3237⟩⟩,⟨⟨Z995,Z4662,Z995,Z995⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5295,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2688,Z6450,Z2688,Z2688⟩,⟨Z3375,Z7673,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3727,Z7841,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4882 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u74 Z2150 74),(R Z5505 u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2916 57),Z6689,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z621,(R Z3978 u8 8),Z621,Z621⟩,⟨(R u27 Z1398 27),(R Z5019 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R Z5748 u56 56),Z2367,Z2367⟩,⟨(R u121 Z3136 121),Z6882,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z814 80),Z4263,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1545,Z5162,Z1545,Z1545⟩,⟨(R (R Z2567 u18 18) u34 34),Z6022,(R (R Z2567 u18 18) u34 34),(R (R Z2567 u18 18) u34 34)⟩,⟨Z3268,(R Z7345 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z1033,Z4730,Z1033,Z1033⟩,⟨Z1811,Z5334,Z1811,Z1811⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6484,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3446,Z7700,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,Z7727,(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),(R Z4783 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1893 101),Z5364,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2794,Z6523,Z2794,Z2794⟩⟩,⟨⟨(R Z429 u10 10),Z3784,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1252,Z4913,Z1252,Z1252⟩,⟨(R u44 Z2226 44),(R Z5588 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),(R Z6771 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4038 u8 8),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u21 Z1467 21),Z5066,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2408,Z5821,Z2408,Z2408⟩,⟨Z3186,Z6983,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z872 65),Z4446,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),(R Z5188 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,Z6080,Z2626,Z2626⟩,⟨Z3301,Z7385,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z7787,(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),(R (R Z4822 u8 8) u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1960 37),(R Z5413 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2833,Z6591,Z2833,Z2833⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3830,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4939,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u37 Z2285 37),(R Z5648 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6831 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4134,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1505,Z5099,Z1505,Z1505⟩,⟨Z2435,(R Z5857 u56 56),Z2435,Z2435⟩,⟨Z3205,(R Z7011 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z941 27),Z4550,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1635 80),Z5249,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6249,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3317,Z7654,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3665,(R Z7811 u104 104),(R Z188 u66 66)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4857 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5470 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2890,(R Z6618 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨(R u91 Z1385 91),Z4989,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z5699,Z2341,Z2341⟩,⟨Z3100,(R Z6860 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z766,Z4210,Z766,Z766⟩,⟨Z1528,(R Z5128 u36 36),Z1528,Z1528⟩,⟨(R u57 Z2499 57),Z5984,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3246,Z7035,Z3246,Z3246⟩⟩,⟨⟨(R u82 Z1016 82),Z4674,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u98 Z1755 98),Z5305,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2693,Z6460,Z2693,Z2693⟩,⟨Z3382,Z7677,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3745,Z7850,(R Z294 u66 66)⟩,⟨Z1233,(R Z4888 u8 8),Z1233,Z1233⟩,⟨(R u74 Z2162 74),Z5523,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2930 121),Z6706,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z634,(R Z3994 u8 8),Z634,Z634⟩,⟨(R u27 Z1402 27),Z5029,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,(R (R Z5764 u36 36) u56 56),Z2378,Z2378⟩,⟨(R u121 Z3143 121),(R Z6924 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z818 80),Z4303,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1549,(R Z5168 u56 56),Z1549,Z1549⟩,⟨(R u82 Z2574 82),Z6040,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3276,Z7350,Z3276,Z3276⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4752 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1815 u97 97),Z5340,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2738 101),Z6490,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3454,Z7704,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R Z7710 u104 104),(R u1 Z6 1)⟩,⟨(R u21 Z1057 21),(R Z4759 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u98 Z1860 98),Z5349,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2762,Z6500,Z2762,Z2762⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3753,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1240,(R (R Z4900 u8 8) u56 56),Z1240,Z1240⟩,⟨(R u44 Z2177 44),(R (R Z5547 u36 36) u56 56),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2935 121),Z6722,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4007 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1425 91),Z5039,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R (R Z5779 u36 36) u56 56),Z2388,Z2388⟩,⟨Z3158,Z6930,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z823 80),Z4346,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u27 Z1558 27),(R Z5174 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2582 82),Z6057,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R Z3286 u56 56),Z7367,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R Z7770 u104 104),(R u1 Z36 1)⟩,⟨Z1115,(R Z4797 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1902 101),Z5372,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2802,Z6530,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4918,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z5595,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),Z6777,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4054,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1489,Z5076,Z1489,Z1489⟩,⟨Z2416,(R Z5839 u56 56),Z2416,Z2416⟩,⟨Z3194,Z6989,Z3194,Z3194⟩⟩,⟨⟨(R u82 Z916 82),Z4490,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u91 Z1596 91),Z5201,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,Z6085,Z2641,Z2641⟩,⟨Z3306,Z7395,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3616,Z7794,(R (R Z163 u8 8) u36 36)⟩,⟨(R u7 Z1156 7),(R (R Z4834 u8 8) u56 56),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5431,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2841,(R Z6607 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z518 27),Z3858,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z4957,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2310 101),(R (R Z5668 u36 36) u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6837,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u7 Z735 7),Z4158,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1510,(R Z5111 u56 56),Z1510,Z1510⟩,⟨Z2443,(R Z5869 u56 56),Z2443,Z2443⟩,⟨Z3210,Z7022,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z970 91),Z4622,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u80 Z1646 80),(R Z5270 u36 36),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2678,(R Z6262 u104 104),Z2678,Z2678⟩,⟨Z3341,Z7659,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3690,(R Z7816 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1202,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1202,Z1202⟩,⟨Z2086,Z5488,Z2086,Z2086⟩,⟨Z2900,(R Z6626 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z593 74),Z3883,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1391 91),Z4997,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R (R Z5713 u36 36) u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3106 57),Z6872,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z807 80),Z4230,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1535,Z5140,Z1535,Z1535⟩,⟨(R Z2537 u97 97),(R Z5998 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3259,Z7337,Z3259,Z3259⟩⟩,⟨⟨Z1025,(R Z4694 u56 56),Z1025,Z1025⟩,⟨Z1765,Z5315,Z1765,Z1765⟩,⟨Z2699,Z6470,Z2699,Z2699⟩,⟨Z3390,Z7682,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,Z7720,(R u1 Z11 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4764 u8 8) u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z5356,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6504 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3763,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1244,Z4904,Z1244,Z1244⟩,⟨Z2214,Z5572,Z2214,Z2214⟩,⟨(R u121 Z2940 121),Z6727,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,(R Z4018 u8 8),Z669,Z669⟩,⟨(R u91 Z1429 91),Z5045,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,Z5789,Z2395,Z2395⟩,⟨Z3173,(R Z6974 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z827 80),Z4374,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u27 Z1565 27),Z5178,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 (R u82 Z2587 82) 98),Z6065,(R u98 (R u82 Z2587 82) 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨Z3292,(R Z7372 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R Z7774 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1135,(R Z4806 u8 8),Z1135,Z1135⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5400,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2806,(R Z6570 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z492 74),Z3813,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4924,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5613 u36 36) u56 56),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2975 121),(R Z6821 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z705,Z4094,Z705,Z705⟩,⟨(R Z1498 u85 85),(R Z5084 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2427,(R Z5848 u56 56),Z2427,Z2427⟩,⟨Z3198,Z7003,Z3198,Z3198⟩⟩,⟨⟨(R u82 Z927 82),Z4506,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1621,Z5228,Z1621,Z1621⟩,⟨Z2646,Z6090,Z2646,Z2646⟩,⟨Z3310,Z7637,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z173,Z3644,(R Z7804 u104 104),Z173⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4842 u8 8),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z1995 101),(R Z5444 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R Z6611 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z544 91),Z3862,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),Z4967,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),Z5680,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3066 44),Z6851,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u7 Z744 7),(R Z4174 u56 56),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1514,Z5119,Z1514,Z1514⟩,⟨(R u44 Z2452 44),Z5953,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3233,Z7026,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z982 91),Z4650,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u80 Z1651 80),Z5289,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2684,Z6282,Z2684,Z2684⟩,⟨Z3359,(R Z7664 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3696,Z7836,(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),(R (R Z4872 u8 8) u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2112 u97 97),Z5493,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2909 u104 104),Z6666,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z605 74),Z3903,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1395 27),(R Z5014 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,Z5736,Z2358,Z2358⟩,⟨(R u57 Z3118 57),Z6877,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z811 80),Z4246,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1541,(R (R Z5153 u36 36) u56 56),Z1541,Z1541⟩,⟨(R Z2563 u18 18),Z6014,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3264,Z7341,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z1029 82),Z4722,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1791,Z5328,Z1791,Z1791⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6478,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3437,Z7687,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,Z7724,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1098 21),(R Z4776 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1889 101),Z5361,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2790,Z6515,Z2790,Z2790⟩⟩,⟨⟨(R u80 Z396 80),Z3778,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1248,Z4908,Z1248,Z1248⟩,⟨(R Z2221 u108 108),(R Z5581 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),Z6767,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z680,(R Z4030 u8 8),Z680,Z680⟩,⟨(R u21 Z1449 21),(R Z5052 u56 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2404,(R Z5811 u56 56),Z2404,Z2404⟩,⟨Z3180,Z6979,Z3180,Z3180⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4407 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1572 27),Z5184,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2618,(R Z6070 u104 104),Z2618,Z2618⟩,⟨Z3297,(R Z7376 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7784,(R u65 Z117 65)⟩,⟨(R u82 Z1139 82),(R Z4819 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1941 101),(R Z5408 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),Z6579,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z501 74),Z3818,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1332 u10 10) u18 18),Z4932,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨Z2276,Z5636,Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z6827,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4122,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1502,Z5089,Z1502,Z1502⟩,⟨Z2432,Z5852,Z2432,Z2432⟩,⟨Z3202,Z7007,Z3202,Z3202⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4539 u56 56),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1630 u16 16),Z5242,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2656,Z6096,Z2656,Z2656⟩,⟨Z3314,Z7641,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z185,Z3651,(R Z7808 u104 104),Z185⟩,⟨Z1183,(R Z4852 u8 8),Z1183,Z1183⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5457,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2886,(R Z6615 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z4984,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z5690,Z2329,Z2329⟩,⟨Z3074,(R Z6857 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u80 Z754 80),Z4186,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1519,Z5124,Z1519,Z1519⟩,⟨(R u80 Z2477 80),Z5966,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3239,Z7030,Z3239,Z3239⟩⟩,⟨⟨Z1008,Z4666,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5296,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2690,Z6451,Z2690,Z2690⟩,⟨Z3376,Z7674,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3729,Z7843,(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4885 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u98 (R u74 Z2152 74) 98),Z5509,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨(R u57 Z2923 57),Z6690,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z622,(R Z3982 u8 8),Z622,Z622⟩,⟨(R u27 Z1399 27),Z5021,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R Z5749 u56 56),Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z6920,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4267,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1546,Z5165,Z1546,Z1546⟩,⟨(R u98 Z2570 98),Z6024,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3270,Z7347,Z3270,Z3270⟩⟩,⟨⟨Z1034,(R (R Z4741 u8 8) u36 36),Z1034,Z1034⟩,⟨(R Z1812 u97 97),Z5335,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u101 Z2729 101),Z6486,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3447,Z7701,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3551,Z7729,(R u65 Z28 65)⟩,⟨(R u21 Z1105 21),(R Z4784 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1895 101),Z5366,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2795,Z6524,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3786,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1253,Z4914,Z1253,Z1253⟩,⟨(R u44 Z2227 44),Z5589,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2950 57),Z6773,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4042 u8 8),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1470,Z5067,Z1470,Z1470⟩,⟨Z2411,(R Z5824 u56 56),Z2411,Z2411⟩,⟨Z3187,(R Z6984 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u82 Z910 82),(R Z4455 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1586 91),Z5190,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,Z6081,Z2627,Z2627⟩,⟨Z3302,Z7386,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3598,Z7788,(R Z139 u71 71)⟩,⟨Z1148,(R Z4823 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z5415,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,Z6592,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3835,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z4940,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u37 Z2290 37),Z5650,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6833,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4138,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1506,Z5102,Z1506,Z1506⟩,⟨(R u44 Z2436 44),(R Z5858 u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3206,(R Z7012 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z945 27),(R Z4566 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u80 Z1640 80),Z5251,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6250,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3319,Z7655,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3666,(R Z7812 u104 104),(R Z189 u66 66)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4858 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5471 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2892,(R Z6619 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u44 Z574 44),Z3879,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1387 91),(R Z4992 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R Z5702 u56 56),Z2345,Z2345⟩,⟨(R Z3101 u108 108),(R Z6861 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4214 u36 36),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1530,Z5131,Z1530,Z1530⟩,⟨Z2511,Z5986,Z2511,Z2511⟩,⟨Z3247,Z7036,Z3247,Z3247⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4678 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z5307 u56 56),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2695,(R Z6461 u104 104),Z2695,Z2695⟩,⟨Z3384,Z7678,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3746,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1235,(R (R Z4890 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u98 (R u74 Z2163 74) 98),Z5525,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨(R u121 Z2931 121),Z6708,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z3995 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1403 27),(R Z5032 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,(R Z5765 u36 36),Z2379,Z2379⟩,⟨(R u121 Z3144 121),Z6926,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4307,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1550,Z5169,Z1550,Z1550⟩,⟨(R u98 (R u82 Z2577 82) 98),Z6053,(R u98 (R u82 Z2577 82) 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨Z3277,Z7351,Z3277,Z3277⟩⟩,⟨⟨(R u21 Z1046 21),(R Z4754 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1817 u97 97),Z5341,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2740 101),Z6491,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3456,(R Z7706 u104 104),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3510,(R Z7711 u104 104),(R u1 Z7 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4761 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5350,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2771,(R Z6501 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3754,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1241,(R Z4901 u8 8),Z1241,Z1241⟩,⟨(R u44 Z2179 44),(R Z5562 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2936 121),(R Z6723 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z665,(R (R Z4010 u8 8) u36 36),Z665,Z665⟩,⟨(R u91 Z1426 91),Z5040,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R (R Z5783 u36 36) u56 56),Z2389,Z2389⟩,⟨Z3166,Z6931,Z3166,Z3166⟩⟩,⟨⟨(R u80 Z824 80),(R Z4354 u56 56),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u27 Z1559 27),Z5175,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 (R u82 Z2583 82) 98),Z6058,(R u98 (R u82 Z2583 82) 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨(R Z3288 u56 56),Z7368,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R Z7771 u104 104),Z88⟩,⟨(R u82 Z1132 82),(R Z4799 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1903 101),(R (R Z5378 u36 36) u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2803,Z6531,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z450 65),Z3799,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4919,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z5596,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2956 57),Z6778,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4062,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1494 u85 85),Z5077,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2420,Z5841,Z2420,Z2420⟩,⟨Z3195,Z6990,Z3195,Z3195⟩⟩,⟨⟨(R u82 Z920 82),(R Z4498 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1597 91),Z5205,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,Z6086,Z2642,Z2642⟩,⟨Z3307,Z7396,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3619,Z7795,(R (R Z164 u8 8) u36 36)⟩,⟨(R u7 Z1158 7),(R Z4836 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u37 Z1972 37),Z5432,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2849,(R Z6608 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u27 Z522 27),Z3859,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),(R Z4962 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2311 101),(R Z5669 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6838,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u7 Z738 7),Z4162,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1511,Z5112,Z1511,Z1511⟩,⟨(R u44 Z2446 44),(R Z5870 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z971 91),Z4626,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,(R (R Z5273 u36 36) u56 56),Z1647,Z1647⟩,⟨Z2680,(R Z6263 u104 104),Z2680,Z2680⟩,⟨Z3351,(R Z7661 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3691,(R Z7817 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1203,(R (R Z4865 u8 8) u36 36),Z1203,Z1203⟩,⟨(R u121 Z2093 121),Z5489,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2903,(R Z6628 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u80 Z596 80),Z3885,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1392 91),Z4999,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),(R Z5728 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3110 57),Z6873,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z808 80),(R Z4238 u56 56),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1537,Z5145,Z1537,Z1537⟩,⟨Z2541,(R Z6000 u104 104),Z2541,Z2541⟩,⟨Z3260,Z7338,Z3260,Z3260⟩⟩,⟨⟨(R u82 Z1026 82),(R Z4710 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1786 u36 36),Z5316,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z6472,Z2700,Z2700⟩,⟨Z3401,Z7684,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,Z7721,(R u1 Z15 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4765 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z5358,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2778 u38 38),Z6510,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u80 Z390 80),Z3767,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1245,Z4905,Z1245,Z1245⟩,⟨(R Z2217 u108 108),(R Z5577 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),Z6728,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,(R Z4022 u8 8),Z670,Z670⟩,⟨(R u91 Z1430 91),Z5048,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,(R Z5792 u56 56),Z2398,Z2398⟩,⟨Z3174,Z6976,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z828 80),Z4378,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u27 Z1566 27),(R Z5179 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6066,Z2594,Z2594⟩,⟨Z3293,(R Z7373 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R Z7775 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1136,(R Z4808 u8 8),Z1136,Z1136⟩,⟨(R u101 (R u98 Z1938 98) 101),Z5401,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2819,(R Z6571 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R u74 Z495 74),Z3814,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R Z1328 u10 10) u18 18),Z4925,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z5628 u56 56),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2976 121),Z6823,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4098,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R Z1499 u85 85),Z5085,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2429,(R Z5849 u56 56),Z2429,Z2429⟩,⟨Z3199,Z7004,Z3199,Z3199⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4526,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1627 u16 16),Z5235,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2647,Z6091,Z2647,Z2647⟩,⟨Z3311,Z7638,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z174,Z3645,(R Z7805 u104 104),Z174⟩,⟨(R u7 Z1167 7),(R (R Z4845 u8 8) u56 56),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1996 101),(R Z5450 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R Z6612 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z548 91),Z3864,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z4977,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z5687,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),Z6853,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4175 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1515,Z5120,Z1515,Z1515⟩,⟨Z2464,Z5954,Z2464,Z2464⟩,⟨Z3234,Z7027,Z3234,Z3234⟩⟩,⟨⟨Z985,(R Z4658 u56 56),Z985,Z985⟩,⟨(R u80 Z1652 80),Z5292,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2685,Z6284,Z2685,Z2685⟩,⟨Z3372,(R Z7665 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3697,Z7837,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1223 u56 56),(R Z4876 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2117,(R Z5503 u56 56),Z2117,Z2117⟩,⟨(R Z2910 u104 104),Z6678,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u80 Z608 80),Z3963,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1396 27),(R (R Z5017 u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2361,Z5737,Z2361,Z2361⟩,⟨(R u57 Z3123 57),Z6878,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z812 80),Z4250,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1543,Z5158,Z1543,Z1543⟩,⟨(R (R Z2564 u18 18) u34 34),Z6018,(R (R Z2564 u18 18) u34 34),(R (R Z2564 u18 18) u34 34)⟩,⟨Z3265,Z7342,Z3265,Z3265⟩⟩,⟨⟨(R u82 Z1031 82),Z4723,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1799,Z5329,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6480,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3441,(R Z7697 u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,Z7725,(R u65 Z24 65)⟩,⟨(R u21 Z1099 21),(R Z4777 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1891 101),Z5362,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2792,Z6521,Z2792,Z2792⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3780,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1249,Z4909,Z1249,Z1249⟩,⟨Z2222,(R Z5582 u56 56),Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z6768,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,(R (R Z4034 u8 8) u56 56),Z681,Z681⟩,⟨(R u21 Z1455 21),Z5060,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2406,(R Z5819 u56 56),Z2406,Z2406⟩,⟨Z3181,Z6980,Z3181,Z3181⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4410,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1580 91),Z5185,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2619,(R Z6072 u104 104),Z2619,Z2619⟩,⟨Z3298,Z7383,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,Z7785,(R u65 Z118 65)⟩,⟨(R u82 Z1140 82),(R Z4820 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1958,Z5409,Z1958,Z1958⟩,⟨(R Z2829 u56 56),Z6589,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 Z504 74),Z3823,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u82 Z1344 82),Z4934,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2278 37),Z5644,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z6828,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4123,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1503,Z5090,Z1503,Z1503⟩,⟨Z2433,(R Z5853 u56 56),Z2433,Z2433⟩,⟨Z3203,Z7008,Z3203,Z3203⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4542,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1631 u16 16),Z5244,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2662,Z6098,Z2662,Z2662⟩,⟨Z3315,Z7642,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z186,Z3661,(R Z7809 u104 104),Z186⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z4855 u8 8) u56 56),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5461,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2887,(R Z6616 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z4985,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2333,Z5691,Z2333,Z2333⟩,⟨Z3096,(R Z6858 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z757 80),Z4199,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1524,Z5125,Z1524,Z1524⟩,⟨(R (R Z2482 u104 104) u108 108),Z5968,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3240,Z7031,Z3240,Z3240⟩⟩,⟨⟨(R Z1011 u18 18),Z4667,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5300,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2691,Z6452,Z2691,Z2691⟩,⟨Z3378,Z7675,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z287,Z3742,Z7846,Z287⟩,⟨Z1230,(R Z4886 u8 8),Z1230,Z1230⟩,⟨(R u98 Z2160 98),Z5514,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2925 57),Z6691,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z625,(R Z3986 u8 8),Z625,Z625⟩,⟨(R u27 Z1400 27),Z5022,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,Z5750,Z2376,Z2376⟩,⟨(R u121 Z3138 121),Z6921,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4271,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1547,Z5166,Z1547,Z1547⟩,⟨(R u82 Z2571 82),Z6037,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3271,Z7348,Z3271,Z3271⟩⟩,⟨⟨Z1035,(R Z4744 u8 8),Z1035,Z1035⟩,⟨(R Z1813 u97 97),Z5337,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u101 Z2732 101),Z6488,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3449,Z7702,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3563,Z7730,(R u65 Z29 65)⟩,⟨Z1109,(R Z4785 u8 8),Z1109,Z1109⟩,⟨(R u101 Z1896 101),(R Z5369 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,Z6526,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3787,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4915,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z5591,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2951 57),Z6774,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z4043 u8 8),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1476,Z5070,Z1476,Z1476⟩,⟨Z2412,(R Z5828 u56 56),Z2412,Z2412⟩,⟨Z3188,Z6986,Z3188,Z3188⟩⟩,⟨⟨(R u82 Z911 82),Z4470,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1590 91),Z5191,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2630,Z6082,Z2630,Z2630⟩,⟨Z3303,Z7387,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7789,Z141⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z4826 u8 8),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5416,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2837,Z6596,Z2837,Z2837⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3839,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u82 Z1351 82),Z4945,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u37 Z2291 37),Z5656,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6834,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4142,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1507,Z5103,Z1507,Z1507⟩,⟨Z2437,(R Z5863 u56 56),Z2437,Z2437⟩,⟨Z3207,(R Z7013 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4575 u36 36) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,Z5252,Z1641,Z1641⟩,⟨Z2674,Z6251,Z2674,Z2674⟩,⟨Z3326,Z7656,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3668,(R Z7813 u104 104),(R Z190 u66 66)⟩,⟨(R Z1199 u71 71),(R (R Z4859 u8 8) u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5477 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2894,(R Z6620 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u44 Z585 44),Z3880,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1388 91),Z4994,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R Z5703 u56 56),Z2348,Z2348⟩,⟨(R Z3102 u108 108),(R Z6862 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z804 80),Z4218,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1531,(R Z5134 u56 56),Z1531,Z1531⟩,⟨(R u121 Z2516 121),Z5988,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3251,Z7332,Z3251,Z3251⟩⟩,⟨⟨(R u82 Z1019 82),Z4682,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5310,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2696,(R Z6462 u104 104),Z2696,Z2696⟩,⟨Z3385,Z7679,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3747,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1236,(R (R Z4894 u8 8) u56 56),Z1236,Z1236⟩,⟨Z2170,Z5526,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z6715,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z3998 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1404 27),Z5033,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R (R Z5770 u36 36) u56 56),Z2380,Z2380⟩,⟨(R u121 Z3149 121),Z6927,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z820 80),Z4314,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1552,Z5171,Z1552,Z1552⟩,⟨(R u98 Z2579 98),Z6054,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3280,Z7352,Z3280,Z3280⟩⟩,⟨⟨(R u21 Z1049 21),(R Z4755 u8 8),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u98 Z1847 98),Z5345,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2753,Z6492,Z2753,Z2753⟩,⟨Z3463,(R Z7707 u104 104),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35560 ok35560)
