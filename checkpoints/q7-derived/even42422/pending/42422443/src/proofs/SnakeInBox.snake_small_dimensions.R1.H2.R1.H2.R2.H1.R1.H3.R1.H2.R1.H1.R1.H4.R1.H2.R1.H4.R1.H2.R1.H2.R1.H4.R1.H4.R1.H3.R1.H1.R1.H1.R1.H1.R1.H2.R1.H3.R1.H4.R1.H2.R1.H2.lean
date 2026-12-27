import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s22172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870334929666092) (lf 57349) (lf 57349)) (node (lf 6936804533563976614036) (lf 84664140283916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8265136760400524181660) (lf 1062957271447371844) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445881521099734106334)) (node (node (lf 5570207763) (lf 1026943869671735392) (lf 5570207763) (lf 5570207763)) (node (lf 11658900736126696718380) (lf 999920069864292364) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 130307497435301) (lf 3375385)) (node (node (lf 8043618172539944263818) (lf 8265006130714777223212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1859779) (lf 7231862348601457147924) (lf 1859779) (lf 1859779)) (lf 1076488969238724782) (lf 3490135)) (node (node (lf 6912548903) (lf 846775147242684452) (lf 6912548903) (lf 6912548903)) (node (lf 8043744303020015894674) (lf 14898937888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523849851) (lf 94568470110252))) (node (node (node (lf 1138823) (lf 1035935128356700206) (lf 1138823) (lf 1138823)) (node (lf 1466519) (lf 999880487445102604) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 122059079008326) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590897)) (node (node (lf 99516071190675) (lf 126456924340326) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905971869) (lf 107756703186958) (lf 139100905971869) (lf 139100905971869)) (lf 2031844) (lf 3408169)) (node (node (lf 34636831121423) (lf 1008923971792142422) (lf 34636831121423) (lf 34636831121423)) (node (lf 5436399685) (lf 1071938082557263892) (lf 5436399685) (lf 5436399685)) (lf 2007251) (lf 3309933)) (node (node (lf 1342130966965370914) (lf 12616958003) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1098999269653364932) (lf 882795692287361060) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727731888189) (lf 125357413072996))) (node (node (node (lf 4630814725) (lf 1144021519816441908) (lf 4630814725) (lf 4630814725)) (node (lf 8120639513) (lf 140746078552076) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 1153043558988234832) (lf 70925010214945) (lf 70925010214945)) (lf 141304358772929)) (node (node (lf 5838675991) (lf 810742501396086828) (lf 5838675991) (lf 5838675991)) (node (lf 8523341871) (lf 1153024867290284046) (lf 8523341871) (lf 8523341871)) (lf 68726792478821) (lf 3424567)) (node (node (lf 1297089471455674392) (lf 7986610190) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1794243) (lf 8781532969282489057306) (lf 1794243) (lf 1794243)) (lf 8389566565) (lf 3375481)) (node (node (lf 129754989961380) (lf 1112519962998456388) (lf 129754989961380) (lf 129754989961380)) (node (lf 9076798001593970114710) (lf 122056797306916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067049149) (lf 837756401438113822))) (node (node (node (lf 1253511) (lf 107215269527616) (lf 1253511) (lf 1253511)) (node (lf 9224227824150620029082) (lf 990899676335603724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328745918501) (lf 9445795937305731367006) (lf 64328745918501) (lf 64328745918501)) (lf 3547567)) (node (node (lf 12416393365) (lf 1135030261869674592) (lf 12416393365) (lf 12416393365)) (node (lf 11806492703664705568800) (lf 15972810766) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1135037413527748780) (lf 3227973)) (node (node (lf 55528894341157) (lf 806234503587856410) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302181903) (lf 1071946878649925664) (lf 5302181903) (lf 5302181903)) (lf 1040503) (lf 3408255)) (node (node (lf 1466419) (lf 120952453726259) (lf 1466419) (lf 1466419)) (node (lf 14967070875) (lf 12617121852) (lf 14967070875) (lf 14967070875)) (lf 9445872510601273245884) (lf 107214463729704)))) (node (node (node (node (lf 155655) (lf 94567329038380) (lf 155655) (lf 155655)) (node (lf 9002857884217955877012) (lf 107756703039500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9298167940976408625308) (lf 129755526299716) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 123158389456992) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665309) (lf 1071978764487606284) (lf 103916399665309) (lf 103916399665309)) (lf 16040911075) (lf 3244315)) (node (node (lf 121506572230805) (lf 9371954890327439704108) (lf 121506572230805) (lf 121506572230805)) (node (lf 954875284410613892) (lf 7231970434992514236436) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856946257) (lf 3277149)) (node (node (lf 1035923583015338118) (lf 891811143516471332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327672045637) (lf 999920069864292384) (lf 64327672045637) (lf 64327672045637)) (lf 8255135803) (lf 98966516621364))) (node (node (node (lf 1335435) (lf 1144021519413788718) (lf 1335435) (lf 1335435)) (node (lf 1368215) (lf 999883785980035084) (lf 1368215) (lf 1368215)) (node (lf 9371954918370892693662) (lf 8707863110767084290118) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889525313)) (node (node (lf 99516339658901) (lf 138551552344176) (lf 99516339658901) (lf 99516339658901)) (node (lf 9298023808194401697948) (lf 129749620097038) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8255299691) (lf 3162411)) (node (node (lf 122606218076311) (lf 9298276029010826690656) (lf 122606218076311) (lf 122606218076311)) (node (lf 876611) (lf 130851816718356) (lf 876611) (lf 876611)) (lf 2023635) (lf 3408241)) (node (node (lf 7315234853) (lf 107764152664132) (lf 7315234853) (lf 7315234853)) (node (lf 9003002017000365523092) (lf 8707745998485074772004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329366109) (lf 136349911965816))) (node (node (node (lf 11074183301) (lf 1008913531397734458) (lf 11074183301) (lf 11074183301)) (node (lf 12953526425) (lf 90165322481676) (lf 12953526425) (lf 12953526425)) (node (lf 17181712606) (lf 140752253354076) (lf 17181712606) (lf 17181712606)) (lf 141303956119745)) (node (node (lf 10671562903) (lf 94568469889068) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 1062957271447273486) (lf 17114341567) (lf 17114341567)) (lf 68727060930605) (lf 3506491)) (node (node (lf 1335331) (lf 2023438) (lf 1335331) (lf 1335331)) (node (lf 1925259) (lf 1071941381092147226) (lf 1925259) (lf 1925259)) (lf 7852433461) (lf 3473785)) (node (node (lf 4228243471) (lf 13289021510) (lf 4228243471) (lf 4228243471)) (node (lf 8255152219) (lf 8707854084876131860516) (lf 8255152219) (lf 8255152219)) (lf 141304224653533) (lf 1008913529518686238))) (node (node (node (lf 17985282052) (lf 1008922877850550356) (lf 17985282052) (lf 17985282052)) (node (lf 35738222026805) (lf 13288128524) (lf 35738222026805) (lf 35738222026805)) (lf 15906676963) (lf 3244301)) (node (node (lf 50031738707987) (lf 1135043456009207928) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559225) (lf 1071977664975962126) (lf 12953559225) (lf 12953559225)) (lf 69826572574823) (lf 3195211)) (node (node (lf 125906229436579) (lf 84667764465690) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972615) (lf 107757508788256) (lf 14966972615) (lf 14966972615)) (lf 2089207) (lf 3309953)) (node (node (lf 417811) (lf 16577691740) (lf 417811) (lf 417811)) (node (lf 68725987057755) (lf 130854501072956) (lf 68725987057755) (lf 68725987057755)) (lf 115457138711704186634747966) (lf 117660831105064)))) (node (node (node (node (lf 548883) (lf 1144021519279570988) (lf 548883) (lf 548883)) (node (lf 93696104730989123072213014) (lf 120952453185548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 8707854102468317904964) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841377)) (node (node (lf 1220629) (lf 125353654616164) (lf 1220629) (lf 1220629)) (node (lf 106115557138605) (lf 81369229328398) (lf 106115557138605) (lf 106115557138605)) (lf 15503777959) (lf 3178785)) (node (node (lf 120956816408724) (lf 1008905280094470196) (lf 120956816408724) (lf 120956816408724)) (node (lf 1630279) (lf 8191237155624174780436) (lf 1630279) (lf 1630279)) (lf 1657386792662171728) (lf 3211615)) (node (node (lf 162731479343142) (lf 16577232932) (lf 162731479343142) (lf 162731479343142)) (node (lf 12544308434414017740820) (lf 1071978764487606304) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114816747) (lf 105563586388032))) (node (node (node (lf 1597603) (lf 963877534721294388) (lf 1597603) (lf 1597603)) (node (lf 4362543157) (lf 107756703186956) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329693) (lf 14898937936) (lf 70925010329693) (lf 70925010329693)) (lf 70926620958785)) (node (node (lf 117110136316053) (lf 1144052856904466556) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 11006148622) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 3359023)) (node (node (lf 999903581552459926) (lf 98416625664012) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679555) (lf 90170288537626) (lf 1679555) (lf 1679555)) (lf 1859795) (lf 3539313)) (node (node (lf 33538124849165) (lf 13154312260) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104419007622332438) (lf 8191246171619522560036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 114852675792889672658288700) (lf 139648446849150))) (node (node (node (lf 1543626759) (lf 1135014320964337722) (lf 1543626759) (lf 1543626759)) (node (lf 4094124059) (lf 1153011673150554124) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 130857722298476) (lf 15369789603) (lf 15369789603)) (lf 1157564758855778496)) (node (node (lf 14429708439) (lf 864790094971142196) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 1062958370958917646) (lf 12819226783) (lf 12819226783)) (lf 13429788193594314407980) (lf 3375425)) (node (node (lf 15235063971) (lf 130849870561294) (lf 15235063971) (lf 15235063971)) (node (lf 15906611405) (lf 140747824168986) (lf 15906611405) (lf 15906611405)) (lf 16712114357) (lf 3219847)) (node (node (lf 16040452263) (lf 999907975236206643) (lf 16040452263) (lf 16040452263)) (node (lf 6376087579) (lf 9445795905419894161444) (lf 6376087579) (lf 6376087579)) (lf 139104664527037) (lf 107212987826206))) (node (node (node (lf 25840603750407) (lf 1135023667417153620) (lf 25840603750407) (lf 25840603750407)) (node (lf 68723570860085) (lf 120952453726220) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681061) (lf 3162383)) (node (node (lf 1270064576834265106) (lf 864777997390446622) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1597507) (lf 1153051255569743886) (lf 1597507) (lf 1597507)) (lf 69826438324271) (lf 3178833)) (node (node (lf 1026919682631049378) (lf 999897533902471194) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1513271053890756686) (lf 1062957271447273504) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13872528070710259515448) (lf 1026904287253135384)) (node (node (lf 1466515) (lf 15973376110) (lf 1466515) (lf 1466515)) (node (lf 1567320846489067610) (lf 8117459212916736180292) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304358985951) (lf 13087146024)))) (node (node (node (node (lf 1138821) (lf 954870335063883822) (lf 1138821) (lf 1138821)) (node (lf 1515671) (lf 140746078404620) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 13288210502) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808577)) (node (node (lf 10182981044251920580612) (lf 1135032459752079460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139101174472877) (lf 84667764260878) (lf 139101174472877) (lf 139101174472877)) (lf 16644882660) (lf 3178789)) (node (node (lf 18144022454287) (lf 9150593972437638709312) (lf 18144022454287) (lf 18144022454287)) (node (lf 963883583311200390) (lf 8117459186528457113620) (lf 963883583311200390) (lf 963883583311200390)) (lf 111830139851395718072385586) (lf 3309923)) (node (node (lf 1342104577880981538) (lf 882808885621522483) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 134705007206597) (lf 7305757420083579682852) (lf 134705007206597) (lf 134705007206597)) (lf 16846119099) (lf 117660831678550))) (node (node (node (lf 2483134469) (lf 1035935128759353396) (lf 2483134469) (lf 2483134469)) (node (lf 4362543145) (lf 120952453333004) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 999920069864292432) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002337)) (node (node (lf 7822230218758660702340) (lf 837756402578964510) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523358271) (lf 1071946878649925646) (lf 8523358271) (lf 8523358271)) (lf 16846282987) (lf 3506485)) (node (node (lf 53328528793625) (lf 2023436) (lf 53328528793625) (lf 53328528793625)) (node (lf 1695939) (lf 882790194729222170) (lf 1695939) (lf 1695939)) (lf 2007157) (lf 3473779)) (node (node (lf 12684992677) (lf 1112511166905303108) (lf 12684992677) (lf 12684992677)) (node (lf 122609976533143) (lf 990882084149657636) (lf 122609976533143) (lf 122609976533143)) (lf 141304224768221) (lf 878296495940796446))) (node (node (node (lf 1368199) (lf 1008913531800387648) (lf 1368199) (lf 1368199)) (node (lf 138001394393243) (lf 1071960072789655564) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520133) (lf 8781650099156684619868) (lf 59930162520133) (lf 59930162520133)) (lf 3227907)) (node (node (lf 31338296188949) (lf 102265051283514) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581121) (lf 130849266335758) (lf 1581121) (lf 1581121)) (lf 1135037413930598604) (lf 3522881)) (node (node (lf 29140078370853) (lf 891811142442729492) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449747535) (lf 90165322481696) (lf 7449747535) (lf 7449747535)) (lf 16443547861) (lf 3473789)) (node (node (lf 1433773) (lf 1153030364848504883) (lf 1433773) (lf 1433773)) (node (lf 16846135515) (lf 8707746011679214305340) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131196) (lf 1144001176099864606))) (node (node (node (lf 1216014783430647814) (lf 1026938375871692886) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 68723839311917) (lf 14898937868) (lf 68723839311917) (lf 68723839311917)) (lf 16443547845) (lf 3326223)) (node (node (lf 102814874558611) (lf 1008900880973791272) (lf 102814874558611) (lf 102814874558611)) (node (lf 811075) (lf 738671705165398036) (lf 811075) (lf 811075)) (lf 110621361578709332567638062) (lf 3342673)) (node (node (lf 1026919682631049348) (lf 417824) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430150867) (lf 120952453726240) (lf 14430150867) (lf 14430150867)) (lf 16712114361) (lf 86871888715806)) (node (node (lf 93091568025198314593337364) (lf 1071977665580089436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890928797) (lf 9445624786226239815748) (lf 123709890928797) (lf 123709890928797)) (lf 141304358756543) (lf 810742500255236140))))) (node (node (node (node (node (lf 155653) (lf 1008913530458210348) (lf 155653) (lf 155653)) (node (lf 9002857885867424759972) (lf 2147598348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9298167940976811344028) (lf 1071964470836330564) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445881521099734106302)) (node (node (lf 82814444134824463330082835) (lf 1026943873429831776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115557187757) (lf 1062970465587003404) (lf 106115557187757) (lf 106115557187757)) (lf 134705543946405) (lf 3490073)) (node (node (lf 8043618171440365453450) (lf 8412724198492798189612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778691653) (lf 7305649324896429572116) (lf 6778691653) (lf 6778691653)) (lf 1144045712696787118) (lf 3490139)) (node (node (lf 11745419427) (lf 882803944261713956) (lf 11745419427) (lf 11745419427)) (node (lf 1744981) (lf 15838576672) (lf 1744981) (lf 1744981)) (lf 8389615707) (lf 107213927710764))) (node (node (node (lf 1204359) (lf 107214061568046) (lf 1204359) (lf 1204359)) (node (lf 1564839) (lf 1071938082556772364) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 129755660517446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590881)) (node (node (lf 117108257235091) (lf 1135033563021803622) (lf 117108257235091) (lf 117108257235091)) (node (lf 139100905906333) (lf 5368971278) (lf 139100905906333) (lf 139100905906333)) (lf 1925227) (lf 3424553)) (node (node (lf 52229017165839) (lf 1117015860944175200) (lf 52229017165839) (lf 52229017165839)) (node (lf 745551) (lf 120956211920916) (lf 745551) (lf 745551)) (lf 2007219) (lf 3285391)) (node (node (lf 1417261) (lf 12617932860) (lf 1417261) (lf 1417261)) (node (lf 990909030104334484) (lf 107763145932836) (lf 990909030104334484) (lf 990909030104334484)) (lf 70926889492573) (lf 126456924700774))) (node (node (node (lf 1220741) (lf 878307492936286266) (lf 1220741) (lf 1220741)) (node (lf 12953526453) (lf 846766893925957644) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 122060555403356) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751841)) (node (node (lf 2080563219) (lf 837764099160358956) (lf 2080563219) (lf 2080563219)) (node (lf 12953575611) (lf 107757508788238) (lf 12953575611) (lf 12953575611)) (lf 68726792478765) (lf 3506487)) (node (node (lf 1297089473536073758) (lf 417806) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1925315) (lf 108861986488346) (lf 1925315) (lf 1925315)) (lf 8389566549) (lf 3408249)) (node (node (lf 1433647) (lf 108857020432435) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 129753378816036) (lf 1794139) (lf 1794139)) (lf 141304224719085) (lf 878307491057238046))) (node (node (node (lf 1253509) (lf 1116999922857476160) (lf 1253509) (lf 1253509)) (node (lf 1126003273486450842) (lf 999906875724562444) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 59930162274341) (lf 3383707)) (node (node (lf 101165338640532) (lf 1144037461124431968) (lf 101165338640532) (lf 101165338640532)) (node (lf 11806492703664571351072) (lf 17180917774) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 1957999) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 882803943590625306) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 882808885621522464) (lf 7449862223) (lf 7449862223)) (lf 974951) (lf 3441023)) (node (node (lf 434227) (lf 135805658841168) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 120958896275516) (lf 14698569883) (lf 14698569883)) (lf 2089087) (lf 107214866432040)))) (node (node (node (node (lf 286727) (lf 107213927350316) (lf 286727) (lf 286727)) (node (lf 516153) (lf 108856348885004) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 130855037943876) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 10403111059) (lf 1117015865977405536) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 1153051255569743884) (lf 139100906021045) (lf 139100906021045)) (lf 15504007367) (lf 3277083)) (node (node (lf 121508719730843) (lf 1144008871808729132) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026932878448541828) (lf 882786896194338836) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 70926084202577) (lf 3293533)) (node (node (lf 1333096278779019300) (lf 90165322604580) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 51132995510293) (lf 1062970465587003424) (lf 51132995510293) (lf 51132995510293)) (lf 17114833147) (lf 107214464581684))) (node (node (node (lf 1597579) (lf 878304193998700596) (lf 1597579) (lf 1597579)) (node (lf 2023575) (lf 1071941381091704844) (lf 2023575) (lf 2023575)) (node (lf 9371950412022486253726) (lf 8781650087062056714310) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889394241)) (node (node (lf 117108525703317) (lf 139651063988336) (lf 117108525703317) (lf 117108525703317)) (node (lf 9298023808194401632412) (lf 130849265942542) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 909419) (lf 3195179)) (node (node (lf 122608365592731) (lf 9372063005305799114848) (lf 122608365592731) (lf 122608365592731)) (node (lf 876635) (lf 10335027226) (lf 876635) (lf 876635)) (lf 2056419) (lf 3441009)) (node (node (lf 4094009357) (lf 135802840023108) (lf 4094009357) (lf 4094009357)) (node (lf 1098999269653250196) (lf 8781532974780047196196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68726792364093) (lf 136352529350776))) (node (node (node (lf 13221666949) (lf 1026922978950807610) (lf 13221666949) (lf 13221666949)) (node (lf 16711688377) (lf 11006148620) (lf 16711688377) (lf 16711688377)) (node (lf 17181712604) (lf 129757271130206) (lf 17181712604) (lf 17181712604)) (lf 1157564759124410592)) (node (node (lf 10268893319) (lf 1135001674567352364) (lf 10268893319) (lf 10268893319)) (node (lf 12819325103) (lf 1071964470836232206) (lf 12819325103) (lf 12819325103)) (lf 68726792429613) (lf 3522875)) (node (node (lf 303139) (lf 120958292295694) (lf 303139) (lf 303139)) (node (lf 8634058124478226382986) (lf 122056126218266) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980582645) (lf 3506553)) (node (node (lf 7449600047) (lf 13288529990) (lf 7449600047) (lf 7449600047)) (node (lf 6241869851) (lf 8781641061171104284708) (lf 6241869851) (lf 6241869851)) (lf 141304224653501) (lf 1026907585788018718))) (node (node (node (lf 147337511018500) (lf 1026937272601968724) (lf 147337511018500) (lf 147337511018500)) (node (lf 35738222026797) (lf 999907975236206604) (lf 35738222026797) (lf 35738222026797)) (lf 15369789637) (lf 3260685)) (node (node (lf 1270046982769172498) (lf 1144050655263965304) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 17248559293) (lf 1062971565098647566) (lf 17248559293) (lf 17248559293)) (lf 62129856897071) (lf 3260747)) (node (node (lf 125906229502117) (lf 10335182874) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714439) (lf 13153894432) (lf 16040714439) (lf 16040714439)) (lf 2023655) (lf 107212853936152)) (node (node (lf 1482931) (lf 15839158380) (lf 1482931) (lf 1482931)) (node (lf 68725718605909) (lf 140750105870396) (lf 68725718605909) (lf 68725718605909)) (lf 115457138711704186634616894) (lf 123158389325864)))) (node (node (node (node (lf 548899) (lf 878300895061114926) (lf 548899) (lf 548899)) (node (lf 1515699) (lf 122052099031052) (lf 1515699) (lf 1515699)) (node (lf 69825364418591) (lf 8781641078763290329156) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841345)) (node (node (lf 46732801122323) (lf 125357412712548) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115557138589) (lf 9932275726) (lf 106115557138589) (lf 106115557138589)) (lf 131407143526599) (lf 3211553)) (node (node (lf 120958896808090) (lf 9298167918430513791028) (lf 120958896808090) (lf 120958896808090)) (node (lf 6912925767) (lf 8707745989688981749780) (lf 6912925767) (lf 6912925767)) (lf 1657395039200723024) (lf 3318163)) (node (node (lf 162731479343140) (lf 990882084149420068) (lf 162731479343140) (lf 162731479343140)) (node (lf 121510330785989) (lf 1153043558988234784) (lf 121510330785989) (lf 121510330785989)) (lf 17114816731) (lf 107215269888064))) (node (node (node (lf 7158066364012550996100) (lf 1008913530995081268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639465) (lf 108856349032460) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051105) (lf 15838576720) (lf 53332690051105) (lf 53332690051105)) (lf 70926084087873)) (node (node (lf 117110136348821) (lf 711652311524687896) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592315) (lf 990882084149297166) (lf 4362592315) (lf 4362592315)) (lf 15906726115) (lf 3391797)) (node (node (lf 122058542669978) (lf 107764152565772) (lf 122058542669978) (lf 122058542669978)) (node (lf 1794253) (lf 8707601877799440515098) (lf 1794253) (lf 1794253)) (lf 1859763) (lf 3359091)) (node (node (lf 59927477723173) (lf 16577495108) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248573974) (lf 8707755005684329529380) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852675792889672121417788) (lf 139651064234110))) (node (node (node (lf 2617368583) (lf 1144021520219095098) (lf 2617368583) (lf 2617368583)) (node (lf 8254890043) (lf 882808885621522444) (lf 8254890043) (lf 8254890043)) (node (lf 15504007331) (lf 140753327095916) (lf 15504007331) (lf 15504007331)) (lf 1157563659344150720)) (node (node (lf 7895918115861830975622) (lf 954862087518715956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 655374) (lf 17114325167) (lf 17114325167)) (lf 13429788191944845590572) (lf 3408193)) (node (node (lf 1017911383462019235) (lf 140749501890574) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695823) (lf 8781650062872800903194) (lf 1695823) (lf 1695823)) (lf 16980549861) (lf 3391869)) (node (node (lf 16040583343) (lf 999907980940656710) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357961242) (lf 7305793462074738245692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104664395965) (lf 1116999920575774750))) (node (node (node (lf 43433863536647) (lf 1144030866671910996) (lf 43433863536647) (lf 43433863536647)) (node (lf 68723570860077) (lf 122052099571724) (lf 68723570860077) (lf 68723570860077)) (lf 16443613413) (lf 3211535)) (node (node (lf 87421711769747) (lf 1008893185466564638) (lf 87421711769747) (lf 87421711769747)) (node (lf 565315) (lf 7231817312605183361044) (lf 565315) (lf 565315)) (lf 69826438291503) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 1062947928685772826) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 1071964470836232224) (lf 5839167571) (lf 5839167571)) (lf 1693419988264583224) (lf 107212585173016)) (node (node (lf 1482805) (lf 15972884590) (lf 1482805) (lf 1482805)) (node (lf 1567320846287716436) (lf 8191246189211708604484) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 141304358985919) (lf 136352529055784)))) (node (node (node (node (lf 1204357) (lf 1008913530592428078) (lf 1204357) (lf 1204357)) (node (lf 2023609) (lf 882786895388639244) (lf 2023609) (lf 2023609)) (node (lf 123710025162911) (lf 999907975236288582) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743073)) (node (node (lf 10182981059645284720658) (lf 1135032463510175844) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 139101174472861) (lf 10334978062) (lf 139101174472861) (lf 139101174472861)) (lf 1884388) (lf 3227941)) (node (node (lf 52229017165851) (lf 9298167925027583557696) (lf 52229017165851) (lf 52229017165851)) (node (lf 1035941177349128326) (lf 9445624759837960749076) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023669) (lf 3375461)) (node (node (lf 1342130966160048162) (lf 882808889044140092) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 121510330671253) (lf 103365099356196) (lf 121510330671253) (lf 121510330671253)) (lf 9372081034554964132026) (lf 123155772432480))) (node (node (node (lf 4630618117) (lf 107214464221236) (lf 4630618117) (lf 4630618117)) (node (lf 8120705081) (lf 122052099178508) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 1071977664975962192) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002305)) (node (node (lf 7822230220957683957892) (lf 1134993977985957918) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341791) (lf 882808885621522446) (lf 4228341791) (lf 4228341791)) (lf 1941613) (lf 3522869)) (node (node (lf 53330676293663) (lf 122052099334156) (lf 53330676293663) (lf 53330676293663)) (node (lf 1794255) (lf 107762474844186) (lf 1794255) (lf 1794255)) (lf 8389599349) (lf 3506547)) (node (node (lf 15906218149) (lf 1062957276212330564) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568553951430) (lf 999889283538616356) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224768189) (lf 783713205909569566))) (node (node (node (lf 1630343) (lf 1026926277485690944) (lf 1630343) (lf 1630343)) (node (lf 138001528610971) (lf 891820483057057804) (lf 138001528610971) (lf 138001528610971)) (node (lf 59930162520101) (lf 9445732885811436437596) (lf 59930162520101) (lf 59930162520101)) (lf 3318163)) (node (node (lf 1261038683667218452) (lf 1008911880117026880) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 70922862567457) (lf 14764703758) (lf 70922862567457) (lf 70922862567457)) (lf 1135037413930598572) (lf 3547567)) (node (node (lf 55528357437477) (lf 9932529684) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465167) (lf 11006148640) (lf 5436465167) (lf 5436465167)) (lf 16443547829) (lf 3539325)) (node (node (lf 1581231) (lf 655411) (lf 1581231) (lf 1581231)) (node (lf 14832853147) (lf 8781532987974186729532) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345000124) (lf 1144021518340046878))) (node (node (node (lf 1216014783430770703) (lf 117660831318102) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 68723570810925) (lf 15838576652) (lf 68723570810925) (lf 68723570810925)) (lf 16443547813) (lf 3522835)) (node (node (lf 102815008776339) (lf 123152819290152) (lf 102815008776339) (lf 102815008776339)) (node (lf 1614019) (lf 81369229426708) (lf 1614019) (lf 1614019)) (lf 140203773452463) (lf 3391829)) (node (node (lf 1368103) (lf 1466400) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 122052099571744) (lf 14698586323) (lf 14698586323)) (lf 17249018041) (lf 107212988186654)) (node (node (lf 103916265447589) (lf 1153042462899437660) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 13153992772) (lf 139103322218653) (lf 139103322218653)) (lf 140204578824415) (lf 878300894926897196))))) (node (node (node (node (node (lf 286725) (lf 1026915282369413164) (lf 286725) (lf 286725)) (node (lf 9002857885867424759956) (lf 90162369511436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9298167940976811278492) (lf 120959433146436) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445881521099733975230)) (node (node (lf 10134659219) (lf 1035951072684589152) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 1071977664975962124) (lf 106115557187741) (lf 106115557187741)) (lf 9003074083391570215076) (lf 3162395)) (node (node (lf 8043618172539877081226) (lf 1008900882047959084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953940565910645915652) (lf 90169885884436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1144045712428351662) (lf 3178845)) (node (node (lf 15503515811) (lf 1112496871106445348) (lf 15503515811) (lf 15503515811)) (node (lf 51132995625029) (lf 15972810784) (lf 51132995625029) (lf 51132995625029)) (lf 8389615675) (lf 95667981738030))) (node (node (node (lf 1335431) (lf 1116999921649516590) (lf 1335431) (lf 1335431)) (node (lf 1564823) (lf 738675003700232204) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 130855172161606) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590849)) (node (node (lf 117108525670547) (lf 1144040762276560998) (lf 117108525670547) (lf 117108525670547)) (node (lf 7084401006900703232156) (lf 262158) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7449976939) (lf 3457321)) (node (node (lf 52228882915343) (lf 1135030259722092640) (lf 52228882915343) (lf 52228882915343)) (node (lf 876623) (lf 122055723565076) (lf 876623) (lf 876623)) (lf 2056439) (lf 3309935)) (node (node (lf 4094009381) (lf 16577429564) (lf 4094009381) (lf 4094009381)) (node (lf 1098999269653364884) (lf 8117450188125295378468) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70926889492541) (lf 10470121584))) (node (node (node (lf 1351813) (lf 954870335869190202) (lf 1351813) (lf 1351813)) (node (lf 12416622745) (lf 882795691481792524) (lf 12416622745) (lf 12416622745)) (node (lf 15101313244) (lf 129757136912476) (lf 15101313244) (lf 15101313244)) (lf 141304224751809)) (node (node (lf 5838725143) (lf 864785696924631084) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 13153894414) (lf 12953575599) (lf 12953575599)) (lf 68727060930661) (lf 3359035)) (node (node (lf 10625756967207516225560) (lf 1466382) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925339) (lf 10335420442) (lf 1925339) (lf 1925339)) (lf 8389566517) (lf 3424633)) (node (node (lf 3154436111) (lf 108863664291910) (lf 3154436111) (lf 3154436111)) (node (lf 6376104027) (lf 130852890460196) (lf 6376104027) (lf 6376104027)) (lf 141304224719069) (lf 963877533244899358))) (node (node (node (lf 10201645188) (lf 1135014321366990912) (lf 10201645188) (lf 10201645188)) (node (lf 1126004372998078618) (lf 1062957271447273484) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 64328208785445) (lf 3178765)) (node (node (lf 1269787) (lf 136349911810160) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 999920069864292366) (lf 12953575613) (lf 12953575613)) (lf 69826572574827) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 891797393312735258) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989263) (lf 12616957984) (lf 6375989263) (lf 6375989263)) (lf 974935) (lf 3473791)) (node (node (lf 483379) (lf 14764703795) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 122058407919676) (lf 16846119067) (lf 16846119067)) (lf 70927023726687) (lf 107215269134376)))) (node (node (node (node (lf 548871) (lf 1116999921515298860) (lf 548871) (lf 548871)) (node (lf 466983) (lf 5368823820) (lf 466983) (lf 466983)) (node (lf 69825498701911) (lf 140750642741316) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841401)) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 103916399599773) (lf 81366008102926) (lf 103916399599773) (lf 103916399599773)) (lf 16040911047) (lf 3293467)) (node (node (lf 121508719730837) (lf 1008901981559586862) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276495052932) (lf 107762072190996) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 70926084186193) (lf 3342685)) (node (node (lf 162730472685604) (lf 11006271524) (lf 162730472685604) (lf 162730472685604)) (node (lf 64327135043605) (lf 1071977664975962144) (lf 64327135043605) (lf 64327135043605)) (lf 16980599019) (lf 102265051504698))) (node (node (node (lf 1335443) (lf 878307492533633076) (lf 1335443) (lf 1335443)) (node (lf 9076653869361316282518) (lf 90162369658892) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 9445795924111591833670) (lf 1843297) (lf 1843297)) (lf 70926621089889)) (node (node (lf 99516071190661) (lf 1135043458626453624) (lf 99516071190661) (lf 99516071190661)) (node (lf 9298010295745849426076) (lf 882795691481792526) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 876643) (lf 3244331)) (node (node (lf 104464276209814) (lf 9372081019704308629600) (lf 104464276209814) (lf 104464276209814)) (node (lf 1486246157188972610) (lf 7231862351899992031258) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056403) (lf 3457393)) (node (node (lf 7315365933) (lf 13153894451) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 9445615761434799013924) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419804) (lf 138548935221372))) (node (node (node (lf 13221798021) (lf 107214866874426) (lf 13221798021) (lf 13221798021)) (node (lf 16711622809) (lf 990882084149297164) (lf 16711622809) (lf 16711622809)) (node (lf 106993846205060452603936802) (lf 130856782774366) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 1157564759124410560)) (node (node (lf 14429659287) (lf 1008901984512376878) (lf 14429659287) (lf 14429659287)) (node (lf 12819325087) (lf 13288128526) (lf 12819325087) (lf 12819325087)) (lf 13429788193594314408036) (lf 3309885)) (node (node (lf 811043) (lf 122057803939854) (lf 811043) (lf 811043)) (node (lf 14832738501) (lf 129752707727386) (lf 14832738501) (lf 14832738501)) (lf 16712114405) (lf 3539321)) (node (node (lf 7449468943) (lf 16577511494) (lf 7449468943) (lf 7449468943)) (node (lf 6376087635) (lf 8707863092075386617892) (lf 6376087635) (lf 6376087635)) (lf 141304224522429) (lf 1026927928028200990))) (node (node (node (lf 17985536013) (lf 116561319690324) (lf 17985536013) (lf 17985536013)) (node (lf 68723839311931) (lf 1062958370958917644) (lf 68723839311931) (lf 68723839311931)) (lf 15369789605) (lf 3293453)) (node (node (lf 1270064574955216914) (lf 774706004842872862) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 17248559289) (lf 1071978764487606286) (lf 17248559289) (lf 17248559289)) (lf 69826572574799) (lf 3293515)) (node (node (lf 125906229436549) (lf 12013748250) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040845519) (lf 990899676335603744) (lf 16040845519) (lf 16040845519)) (lf 2023639) (lf 878307490654584856)) (node (node (lf 1532083) (lf 16577822828) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 8781641074365243818044) (lf 68725987057749) (lf 68725987057749)) (lf 115457101795695841518534718) (lf 125353654517800)))) (node (node (node (node (lf 9518817198302440767492) (lf 878304193596047406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1564857) (lf 129749619949580) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 8781650085962545086532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808625)) (node (node (lf 46732801155093) (lf 1117018061242564708) (lf 46732801155093) (lf 46732801155093)) (node (lf 139101174472885) (lf 1153002877057400846) (lf 139101174472885) (lf 139101174472885)) (lf 9076870067985174806694) (lf 3277089)) (node (node (lf 120958896808084) (lf 1008908578629353530) (lf 120958896808084) (lf 120958896808084)) (node (lf 98531217821735768159698950) (lf 8781532965983954173972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657395039200706640) (lf 3342687)) (node (node (lf 3959808045) (lf 990890335318802468) (lf 3959808045) (lf 3959808045)) (node (lf 121510330785941) (lf 1071986461069115424) (lf 121510330785941) (lf 121510330785941)) (lf 17114816699) (lf 116558702665812))) (node (node (node (lf 1089541) (lf 1026919680415924276) (lf 1089541) (lf 1089541)) (node (lf 3825639449) (lf 5368971276) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329681) (lf 15972810832) (lf 70925010329681) (lf 70925010329681)) (lf 116061638510497148659564608)) (node (node (lf 6641530511650192507012) (lf 774706007795662878) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592303) (lf 999889283538255886) (lf 4362592303) (lf 4362592303)) (lf 16846266603) (lf 3424565)) (node (node (lf 122058542669974) (lf 135802839924748) (lf 122058542669974) (lf 122058542669974)) (node (lf 1925325) (lf 7231970438291049119770) (lf 1925325) (lf 1925325)) (lf 1728691) (lf 3391859)) (node (node (lf 59926403915789) (lf 990899682174271556) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976631495) (lf 9445624768634053771300) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792886373586534460) (lf 107212987236382))) (node (node (node (lf 4764852231) (lf 954870336271843392) (lf 4764852231) (lf 4764852231)) (node (lf 94905178124558541550665754) (lf 891816085010481164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 140753461313646) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162371)) (node (node (lf 1253401) (lf 864793393506025530) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 120952453726222) (lf 17114325151) (lf 17114325151)) (lf 139104127590605) (lf 3440961)) (node (node (lf 1351717) (lf 806234503185203220) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 9445795899922336022554) (lf 5436465223) (lf 5436465223)) (lf 16980549845) (lf 3416479)) (node (node (lf 130854635823270) (lf 999907976914124870) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967087323) (lf 107764756545596) (lf 14967087323) (lf 14967087323)) (lf 139104127525053) (lf 1134993976845107230))) (node (node (node (lf 1215997190170861574) (lf 1008923977362178134) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35738221977645) (lf 130849266335756) (lf 35738221977645) (lf 35738221977645)) (lf 15906676933) (lf 3260687)) (node (node (lf 102815008792731) (lf 9371954882630858309662) (lf 102815008792731) (lf 102815008792731)) (node (lf 581699) (lf 84672327663636) (lf 581699) (lf 581699)) (lf 110621361578709332567834702) (lf 3260753)) (node (node (lf 1026919682161262724) (lf 1071955127940530202) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107603027) (lf 13288128544) (lf 6107603027) (lf 6107603027)) (lf 1693423836756623416) (lf 1116999920173121560)) (node (node (lf 33538661720085) (lf 16577839214) (lf 33538661720085) (lf 33538661720085)) (node (lf 1567320846489067604) (lf 8707755023276515573828) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 141304358887647) (lf 138551552344104)))) (node (node (node (node (lf 1335429) (lf 1026916381881040942) (lf 1335429) (lf 1335429)) (node (lf 1564851) (lf 81369229328396) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 1071965570347958342) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041)) (node (node (lf 10182981059645083369476) (lf 1144039659006836836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996946589) (lf 90162369658894) (lf 103915996946589) (lf 103915996946589)) (lf 16644882660) (lf 3309861)) (node (node (lf 18144022421519) (lf 9371954901322555981888) (lf 18144022421519) (lf 18144022421519)) (node (lf 1035945575395639430) (lf 9932767252) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056437) (lf 3178861)) (node (node (lf 1342130966965370924) (lf 891816092325429308) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134705007206549) (lf 8707709969688055742500) (lf 134705007206549) (lf 134705007206549)) (lf 2072701) (lf 123158389817440))) (node (node (node (lf 2483200005) (lf 1116999922052169780) (lf 2483200005) (lf 2483200005)) (node (lf 3825541145) (lf 129749620097036) (lf 3825541145) (lf 3825541145)) (node (lf 53332555735073) (lf 1153042459476590672) (lf 53332555735073) (lf 53332555735073)) (lf 141304358969569)) (node (node (lf 1237015) (lf 94568469332008) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 891816085010481166) (lf 8523341883) (lf 8523341883)) (lf 68727060930667) (lf 3359031)) (node (node (lf 53330676293657) (lf 122057803939852) (lf 53330676293657) (lf 53330676293657)) (node (lf 1925327) (lf 8191237158922709663770) (lf 1925327) (lf 1925327)) (lf 8121131093) (lf 3539315)) (node (node (lf 15906349229) (lf 1071964475467087940) (lf 15906349229) (lf 15906349229)) (node (lf 1108007568553951382) (lf 1071946878650286116) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139105067180253) (lf 878297595452440606))) (node (node (node (lf 13355901063) (lf 1026927930309902400) (lf 13355901063) (lf 13355901063)) (node (lf 855787295844221082) (lf 107757508788236) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 55531981545509) (lf 8781713149551467921500) (lf 55531981545509) (lf 55531981545509)) (lf 3326211)) (node (node (lf 1261038684137005078) (lf 123155772211296) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11806492703664705601592) (lf 14898937870) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1067481769849749676) (lf 3178821)) (node (node (lf 29139809902597) (lf 12013699092) (lf 29139809902597) (lf 29139809902597)) (node (lf 6375989319) (lf 990882084149297184) (lf 6375989319) (lf 6375989319)) (lf 16443416757) (lf 3359103)) (node (node (lf 1581229) (lf 1466448) (lf 1581229) (lf 1581229)) (node (lf 14967070931) (lf 9445615774628938547260) (lf 14967070931) (lf 14967070931)) (lf 9445872513899808129212) (lf 107213926793256))) (node (node (node (lf 1204243) (lf 1135024766928781398) (lf 1204243) (lf 1204243)) (node (lf 95509714830349899919687724) (lf 15972810764) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 15369543845) (lf 3227925)) (node (node (lf 6862900449933387776138) (lf 8264952087519248678956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630403) (lf 9932374036) (lf 1630403) (lf 1630403)) (lf 1144045712696983758) (lf 3490133)) (node (node (lf 3154452519) (lf 120952453488672) (lf 3154452519) (lf 3154452519)) (node (lf 14295916691) (lf 140746078945312) (lf 14295916691) (lf 14295916691)) (lf 1153058410315284664) (lf 10470121512)) (node (node (lf 101716973625493) (lf 1062971569863491678) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053717661) (lf 990899676335702084) (lf 139103053717661) (lf 139103053717661)) (lf 140204578693311) (lf 878304193461829676))))) (node (node (node (node (node (lf 548869) (lf 1026927928967725100) (lf 548869) (lf 548869)) (node (lf 9002839869819446395028) (lf 103358119657484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298154428528259072156) (lf 122058944790596) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445881518900173848766)) (node (node (lf 10403094675) (lf 123152819290179) (lf 10403094675) (lf 10403094675)) (node (lf 103916399665325) (lf 1062971565098647564) (lf 103916399665325) (lf 103916399665325)) (lf 1892455) (lf 3195163)) (node (node (lf 103914386186389) (lf 9298167914032467279916) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276964839618) (lf 8707601874500905631764) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 70926084202605) (lf 3195229)) (node (node (lf 15503581351) (lf 891802890870874148) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 17180917792) (lf 46734814781461) (lf 46734814781461)) (lf 8523833403) (lf 107214061928494))) (node (node (node (lf 1597575) (lf 1135014320159031342) (lf 1597575) (lf 1597575)) (node (lf 2023615) (lf 10334978060) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 140750776959046) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889525345)) (node (node (lf 117110136283283) (lf 136352529055856) (lf 117110136283283) (lf 117110136283283)) (node (lf 9298023808194401697964) (lf 120952453333006) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 893035) (lf 3522857)) (node (node (lf 86441664369572614550798358) (lf 1144037459111051360) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 745539) (lf 129752305074196) (lf 745539) (lf 745539)) (lf 2023651) (lf 3375473)) (node (node (lf 3020201997) (lf 891820490371940420) (lf 3020201997) (lf 3020201997)) (node (lf 1098995421161226388) (lf 8191237164420267802660) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70926889361469) (lf 13087506544))) (node (node (node (lf 1613957) (lf 963877535123947578) (lf 1613957) (lf 1613957)) (node (lf 16711622837) (lf 891802890870751244) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 130856648556636) (lf 140752589668572) (lf 140752589668572)) (lf 141304224555201)) (node (node (lf 10268893331) (lf 1008900885000749100) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 999906875724562446) (lf 12953575583) (lf 12953575583)) (lf 62129722662957) (lf 3391803)) (node (node (lf 1297089473536073752) (lf 974862) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1794187) (lf 999883785980477466) (lf 1794187) (lf 1794187)) (lf 7852564533) (lf 3449251)) (node (node (lf 7449468967) (lf 13288128563) (lf 7449468967) (lf 7449468967)) (node (lf 6241869907) (lf 140748495257636) (lf 6241869907) (lf 6241869907)) (lf 141304224719037) (lf 1008893187278503966))) (node (node (node (lf 1269899) (lf 1144021520621748288) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1071964470836232204) (lf 1548349) (lf 1548349)) (lf 13134604257418382426180) (lf 3195149)) (node (node (lf 50031738740763) (lf 139648446742640) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559295) (lf 1062970465587003406) (lf 17248559295) (lf 17248559295)) (lf 62129856929839) (lf 3162443)) (node (node (lf 88255274414894044026257412) (lf 891811142845382682) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449731087) (lf 1071960072789655584) (lf 7449731087) (lf 7449731087)) (lf 2040055) (lf 3539327)) (node (node (lf 417827) (lf 14765416540) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 129754989428796) (lf 1810525) (lf 1810525)) (lf 70927023726655) (lf 116561319460904)))) (node (node (node (node (lf 286739) (lf 1135014320024813612) (lf 286739) (lf 286739)) (node (lf 516135) (lf 114700) (lf 516135) (lf 516135)) (node (lf 53332690001951) (lf 8191345268403510935620) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841393)) (node (node (lf 7748434236364146507923) (lf 1144037463741677664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 882786895388639246) (lf 139100906021037) (lf 139100906021037)) (lf 16040911015) (lf 3490079)) (node (node (lf 103364630364308) (lf 8265006135112823734324) (lf 103364630364308) (lf 103364630364308)) (node (lf 8412670172895966150788) (lf 8117450179329202356244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1657395039200723052) (lf 3162463)) (node (node (lf 1333096278779019300) (lf 12013830180) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 12544308438262509879364) (lf 1153042459476590624) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980598971) (lf 107214867234874))) (node (node (node (lf 1597587) (lf 954870335466537012) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 103358119804940) (lf 1515577) (lf 1515577)) (node (lf 53332690051153) (lf 14764703824) (lf 53332690051153) (lf 53332690051153)) (lf 70926621089857)) (node (node (lf 117108257235077) (lf 1144050657881211000) (lf 117108257235077) (lf 117108257235077)) (node (lf 9298023808193998979228) (lf 90165322481678) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1007723) (lf 3309867)) (node (node (lf 122056462254230) (lf 12012601356) (lf 122056462254230) (lf 122056462254230)) (node (lf 1695949) (lf 7305649328194964455450) (lf 1695949) (lf 1695949)) (lf 2056371) (lf 3482023)) (node (node (lf 7315234829) (lf 13154803780) (lf 7315234829) (lf 7315234829)) (node (lf 12618104422856248672278) (lf 108862657576996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 114852675792889672658419772) (lf 138551552606332))) (node (node (node (lf 1105927) (lf 1116999922454822970) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 999889283538255884) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 140752387571806) (lf 15504023779) (lf 15504023779)) (lf 1157564759124213952)) (node (node (lf 14429642899) (lf 837768497206870068) (lf 14429642899) (lf 14429642899)) (node (lf 17114325179) (lf 999907975236206606) (lf 17114325179) (lf 17114325179)) (lf 13429734148749317144620) (lf 3350935)) (node (node (lf 11208532131) (lf 130853897093134) (lf 11208532131) (lf 11208532131)) (node (lf 15906480325) (lf 130852219371546) (lf 15906480325) (lf 15906480325)) (lf 16712114389) (lf 3187075)) (node (node (lf 11142328850567594819598) (lf 990900775847247923) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8255168603) (lf 8781650068370359042084) (lf 8255168603) (lf 8255168603)) (lf 139104664527069) (lf 86870747643934))) (node (node (node (lf 147337511018500) (lf 1117009268907638868) (lf 147337511018500) (lf 147337511018500)) (node (lf 33539064504365) (lf 655372) (lf 33539064504365) (lf 33539064504365)) (lf 130307497681093) (lf 3326221)) (node (node (lf 1270064576834289691) (lf 8265006123018195828766) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1153027620231151800) (lf 1071986461069115406) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 69826572574767) (lf 3342667)) (node (node (lf 810742502000967812) (lf 990890334647713818) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7584096337) (lf 999906875724562464) (lf 7584096337) (lf 7584096337)) (lf 1693423836756623476) (lf 1008913529116033048)) (node (node (lf 1466531) (lf 15972810803) (lf 1466531) (lf 1466531)) (node (lf 1567305453124927572) (lf 108864805060676) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 141304358985967) (lf 125357412614184)))) (node (node (node (node (lf 1106053) (lf 878307492130979886) (lf 1106053) (lf 1106053)) (node (lf 1515687) (lf 130849265795084) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 8781713136357328388164) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808609)) (node (node (lf 10182836929063844724740) (lf 1117018065000661092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115557073053) (lf 882790193923571726) (lf 106115557073053) (lf 106115557073053)) (lf 16711999717) (lf 3326241)) (node (node (lf 1302559) (lf 1008911877164236864) (lf 1302559) (lf 1302559)) (node (lf 1035945575865442498) (lf 108861583835156) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1007733) (lf 3514795)) (node (node (lf 7181033517) (lf 1062947929356861476) (lf 7181033517) (lf 7181033517)) (node (lf 117112149942421) (lf 7231970443788607258660) (lf 117112149942421) (lf 117112149942421)) (lf 16846250171) (lf 116561320050772))) (node (node (node (lf 1409392645) (lf 1026927929504596020) (lf 1409392645) (lf 1409392645)) (node (lf 8120639541) (lf 262156) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 17180917840) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002361)) (node (node (lf 7822122132367603810436) (lf 810734804814692382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592287) (lf 1062939679260966926) (lf 4362592287) (lf 4362592287)) (lf 16040943843) (lf 3473717)) (node (node (lf 35736342749209) (lf 1466380) (lf 35736342749209) (lf 35736342749209)) (node (lf 1679499) (lf 103364428267546) (lf 1679499) (lf 1679499)) (lf 9224480056518695862450) (lf 3424627)) (node (node (lf 59927477723149) (lf 999906881429028932) (lf 59927477723149) (lf 59927477723149)) (node (lf 118211661586583) (lf 11006509092) (lf 118211661586583) (lf 118211661586583)) (lf 141304224768237) (lf 774706006654812190))) (node (node (node (lf 1237127) (lf 963877535526600768) (lf 1237127) (lf 1237127)) (node (lf 138001528627387) (lf 12616957964) (lf 138001528627387) (lf 138001528627387)) (node (lf 1876069) (lf 8707863122861712195676) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 18143619768341) (lf 1008908581582143546) (lf 18143619768341) (lf 18143619768341)) (node (lf 9371810785588751483038) (lf 122052099571726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104127590573) (lf 3473729)) (node (node (lf 55528894275619) (lf 882803943187972116) (lf 55528894275619) (lf 55528894275619)) (node (lf 6376005711) (lf 882795691481792544) (lf 6376005711) (lf 6376005711)) (lf 16980549813) (lf 3441021)) (node (node (lf 12953444525) (lf 1062958375723958342) (lf 12953444525) (lf 12953444525)) (node (lf 14832853203) (lf 8117450201319434911804) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345131228) (lf 1135014319085289502))) (node (node (node (lf 1216014782356905990) (lf 1026938372113596502) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 68723839311925) (lf 14764703756) (lf 68723839311925) (lf 68723839311925)) (lf 15906676901) (lf 3293455)) (node (node (lf 120407194837147) (lf 1144001175227334686) (lf 120407194837147) (lf 120407194837147)) (node (lf 680003) (lf 9445426601454356086804) (lf 680003) (lf 680003)) (lf 110620845065368920025317422) (lf 3293521)) (node (node (lf 8412526040113556504708) (lf 1112519960179884058) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5704933395) (lf 655392) (lf 5704933395) (lf 5704933395)) (lf 17249018101) (lf 1135014318682636312)) (node (node (lf 93091568025198314593337380) (lf 999920075568562268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218709) (lf 8781541999571487998020) (lf 139103322218709) (lf 139103322218709)) (lf 141304358887615) (lf 139651063988264)))) (node (node (node (node (lf 1597573) (lf 1026927929101942830) (lf 1597573) (lf 1597573)) (node (lf 1466535) (lf 9932275724) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 120959567364166) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 10182981059645284720644) (lf 1144039662764933220) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 139100905971885) (lf 103358119804942) (lf 139100905971885) (lf 139100905971885)) (lf 2031846) (lf 3375401)) (node (node (lf 52229017165847) (lf 1144019866925006912) (lf 52229017165847) (lf 52229017165847)) (node (lf 8486466157489704943750) (lf 999880487445594132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007267) (lf 3195245)) (node (node (lf 1342130966965354530) (lf 1112497972228702268) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 134704470204565) (lf 7305793448880598712356) (lf 134704470204565) (lf 134704470204565)) (lf 68727732019293) (lf 125354795688036))) (node (node (node (lf 4630683653) (lf 1135014320561684532) (lf 4630683653) (lf 4630683653)) (node (lf 8120639529) (lf 130849265942540) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313249) (lf 1071978764487606352) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969537)) (node (node (lf 2080579607) (lf 102265050841128) (lf 2080579607) (lf 2080579607)) (node (lf 4228243487) (lf 12616957966) (lf 4228243487) (lf 4228243487)) (lf 62129722712109) (lf 3408183)) (node (node (lf 1297071879269629976) (lf 135805658841100) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1695883) (lf 8707745992987516633114) (lf 1695883) (lf 1695883)) (lf 8121131061) (lf 3252619)) (node (node (lf 130304812884133) (lf 1071964471440556100) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108003719927611542) (lf 120957285662756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067180221) (lf 878300893987373086))) (node (node (node (lf 13356032135) (lf 1035935129564659776) (lf 13356032135) (lf 13356032135)) (node (lf 1126004373065261234) (lf 13153894412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 64328745918533) (lf 8781713150650979549278) (lf 64328745918533) (lf 64328745918533)) (lf 3514795)) (node (node (lf 10268893333) (lf 1117015863360159840) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705601568) (lf 15838576654) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1135037413930401964) (lf 3195205)) (node (node (lf 55528894308389) (lf 999897533499818004) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 1062939679260966944) (lf 7449731143) (lf 7449731143)) (lf 991351) (lf 3383707)) (node (node (lf 12886327468) (lf 974928) (lf 12886327468) (lf 12886327468)) (node (lf 16846151899) (lf 108864268189756) (lf 16846151899) (lf 16846151899)) (lf 9335178535360133824700) (lf 107214061027368))) (node (node (node (lf 1812111379) (lf 1144031966183538774) (lf 1812111379) (lf 1812111379)) (node (lf 11658900736126696767532) (lf 17180917772) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 134706081079493) (lf 3277077)) (node (node (lf 8043492070650799079562) (lf 8412526040109193527340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1728707) (lf 6936714443421567451156) (lf 1728707) (lf 1728707)) (lf 1144045712696983726) (lf 3359063)) (node (node (lf 2751782919) (lf 130849870561312) (lf 2751782919) (lf 2751782919)) (node (lf 14430134419) (lf 14764703776) (lf 14430134419) (lf 14430134419)) (lf 2056315) (lf 13087506472)) (node (node (lf 103915996881045) (lf 1071978765091717214) (lf 103915996881045) (lf 103915996881045)) (node (lf 9298167940976811344076) (lf 999906875724660804) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 140203773386943) (lf 878307491996762156))))))
set_option maxRecDepth 524288 in
private def p22172 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196639f86588cf71d3c33d46558e9e1952376c74f0e1d146639e85188dd71cec28c46e98e6e1462373c7390a31113638c844c87a71c0c1e9432d8dd60cb2361c6e906591b06376832c8cf71b9c19642118d86084232bc6c10421020e33d8082802b195c00a465d8cba005232cc6590029195632a80149ab3019c0974c7986c231e26abc047061533b62b38cec99f70b0467d4cfd86fe33f2214c2fb0851324e2b48c92993b019c64e410180ce040207ec06701f9040e0338102820b019c082431f85fa0c7a18bc2fd062d18062b4860084cb07b4132426383da098a304c5690c11180e2b4860281ff019c07f438185fe0e02184c2fb0611181e2b48606811f07c4047420583d608120c3c56b030d12562b58494863b0bf418e431985fa0c6222ac30108a90c1e17d8306861f0bec187430d85f60c320a9c1ef02a531962b68c64877715b41dd43c18ada0f021dec56d0779120e17d84828fb30adc3ec4cdf80fe337c0374d55891614da241c04d069a0e64241830e9aa70dac1a54d4d87b23532392c7130e49354623584790a6d353e1a6830b85f60c2a680c4a7035e340263fc04902e5016602b805904592bfe01b803915fd1afe379866700d105e62d583f082e3084428c8c7f0d7d00760bc801d02e135361eb85369837306c1ae835f187d32d632d868c8d0f1d443434707996a1c1a6a5c4a1093e113c24a4d498aee194a333c7510ccd351e17f834a97bb2f5c2d18bdc84c307b41304d458b5613426a1c3790a6d35062bd864c8e6b1cd428c4d3f81920b440964d3d804a05ca347c7170d1d34ee69586f28e3f1c7c3a886f29a730e641c98c1c99b715b466d4d37813a19f639f867c8dbb01fc07846858d0a1d3c36e425f83da097a34bc6cf0d2d33662b68cd8983b12e425b8536983730ac60e8363183530ae1ac8357185534d6017834a9a6717d42814d318b1e097a697c3010a6d34b621883f09a0b0bec682466f8d9e19ba391c5ef0a051a5639186949a571d4438343bf8ada0efa694c70907e134961ea85f51a49349e1ea8d258886109a691c067010e3272690c56d0ad210aa68fc48d0a011a2e391868a9a3b10f46234d1b808e01922e3c5bb0b8e14da68cc05b06353446688806a9a2f16ac0db84d11a2b31bc0364d1383e207bc0194d1198de1342390c7130e421342687cc43087a2e02686c00901d9342e246831a9a130c846134d0781c20192682c04b069a0e6c1844d03806e01a2680c03700de31bc2674cff8e261c82214c04d06191096214833b084933f606783bc995b15a41678cac8c0b15a43024cfb8b02158430784ef0bd133e60f580a9048a081267bc06704bb07b412e4cf5829631b2377c6ef065933ce36f86f2998719bc36786f884bb0b3412e457d8ace15f23e0c0bb01c51eee3dd87b7032a1f023aeccc30eb933c63398cef8ea21c7a640c567190132be65781f899db09346404ceb805600a400c8021067e0334647425583ca0952674c0670432085409647d985660ae43e086bb0fb1339e3688ce58ebe1d72671c3d1024a03b2670c07f01d91b7e3a886de99bf03b466ecc750cc9336e0688cd986f20efa371c66f0d9e1b8a66bc70f0e9e1bc235ac7470d691b163af86c48517019c1458c9a99ab11a429b4cd3826607e265dc55f046e32ea668c52d0bb5332616985008dff157c29e83af0ae6330c37f46bb859e3322330c6610d7507e60f181f8999f15a42c586008df71d5437d4a33946628c41908a348cbf197c06d4ccd83d60a5412185570409330e3af87408e5f08fc2af8cc28d4b1cbc3524ccb80ce10740974cc980ce07b42ca8264998f1b543a2c7470e891d2e13a8cbc81bb037432fc65f0e9508260f582088e67019c0f68732998b162c2ec4cc3832215cc660c6a50e5e1d2265fc1eb0486081265ec23f0abe078c29f8159197715cc0fb81338d661d0a097c12f044a04ca65cc141196f199c65ac7510d2532ce2ab85da9963155c2c585da8db3198436c473385860972331c6630e661462340cca10d0132be36986b38eaa1aca656c5950c091af633186bd042132ae36a86a38e8e1a8a396c72f0e5932a6297822c994f156c1034c878b16321c2eb468382de121232fc65f0d0532960f685690b2a14da651cca302b6056441a4ca3900a057c3fc420383d6080a103c1eb040d32863af86fe993f053c0c4467f8e4619fa64ec3db01fd17860f6825f0a4a08b2100c1eb040117762f0851d0bb9326e0f6858f04c532662b680cd06f20ef264bc1ed04b9325628e852d074931ee0068001078a0cb40378c7b0dcd324e32082c90c091b8617682e704590ece39f86e0875715941d9431b85fa0c6a1d1c3a30a420eaa648c51d0a5a0e82647c0c9018e108c1a38032991b02c41d346a98e9e1aa2645c24305dd322633587098e461c22643c1bd0bb51abe0e680788cb7196c357469d8e261a72642cc7103351aae3a886aa98e331c43554c8387c20d2a636c03918da01aa640c54b0af931fe3aa87348dcb1d3c3724c7d8d5231ee3a7866498f3015403c4c6b85aa162c6354c778cca19c63a7867098eb1d3c3424c738d0e31c63a8867298df1c84389866c98db059434dc6690e7e1a6a1d7c373075d31ae2b4841d0c721812634c36d0a090986167859504c1319e2b484fb030f061c24a4c65819a0ef2631c23104d20b722b7c55f0add) (ReplayFast.packedGroup 6 0xeba741c0c908453a061288b4c9cff33042b94e7d84be040a6aec36b1ab939ee12482ee9cf303341df4e7782b6057c1404d359a6a040a73ac0171b9900b601681749ce70d341834e71836201ba737c3f70aaa175a707c41d05aa181a057c3bf1c1e0ef2051c0af014600ca461c8c3118209a44624e6d80fe00dc73380f09a93308c6048321186517162e28d489ccb031437f40cb81623992063c0cb018e00ca735c03b00d539a61ad80788ea331d433883650ea1399e345866b00dd39962ae820685c30ad40be82e09be70d6c03d48b7824a22da3adc53f1be51986330875a99c70d1419d88bb8ad615a427e405d80ba0c6a45cc049016922de45d88b704e222e2639cc7319c5398e02c80649cc312941ac867a9cbf12f433d4e5d899e115c1864e5b8e8e01b2076c3cb01d939666818e5799120fba72ac3cb07e110261e283570d85100e20183330811394e21681409c97199c3388e4b00d134a6694832c9ca3179420b4ce187963382727ccc306e13936336867700d6392e00080769c93129c0cf4e47807601a2260c2f300760e2c03486650cd219ac33d83b30e12130418242e184720b82722c6070c020854270c51d0af9136e26d833509c1390e2c58c938832324a655c3e10201060e0198d13030608b2170c19119560b82720c2c10bd138fe02d86e89c7b0bec1a6834a8c73162c31c85d69c770a8467c4e398962137a71bc58b0c0934b61e28d2c9c6b0f541b6834a9c6700e4718c1b500d538be000806898d317d46344e2d8d8e1a823abcdef0ead38ae63b8df087030e046d34e298d4a1ada6f4cde9061d389e1a284dc9c4b070c63c4e238886358a66fc39f19bd38861ed81029ac70db46b14e1f87960fba70ec6671c3706bc0364da58ace12622c6c4e109ba16346d2404b88ea012a6bec1a7029635f270cc6590cd135962588d649c2f19e437c4e15823201da67ac1a719e905960a5816499fb0bf4228844f00660c7418d836919f9384e22184049c2312441164e0f86d20c6a706c6711c01008e01180649c170f8409a4e098962140a703c6790ddd37fe2ad8dfe9c0b010423183049c07129c33d4e0180aa0d8403b4dff82d6080a6fec4a70d8537ee20a83ad063137e6253819a9bef040c6d880fe9beb168c21f83f49be708dc2b84df1839a31e26f7c6a3032137b625581a09bd701fc6ea42cf8b2a0b3c3014de9859a040a6f3c70f0b5d37961bc83a488ff048c2198dc287c70f941f1846f88de11fc29b4de39ada36f433c870c9bc3367c6388c7888a7061422981529bbf0d8c33d4ddd848a08126edc3951b4d37661bf83be9adb10cc6b64dd78212021c081416982d200ca365c6cb0a31375608d83d101d9362e1a78d8a9ba71bf43754dd18ea604126e7c3cb023235840764dcd804a05d235ec6bd0d3e06426e5cc1d190531f625381af033e31f40364dc98856108c2fa844a9b8f31c403d4d5385fa354a6e2c11700ed370e6de81410d2a19d26e0c04500c936f61b28dbc9b7f01fc04c4dbd824601da6a3c06706a212c41b68c830602351a6ddc05506c204646dcc0771b6f31dc0344db580fa04121cec3510b9e0e742034db38962320e0338c829b630b3438c4d8b8902362a6a9c4b11aa536be3718c8c8cff01a433f866a82af055c04e4d958aa2365239dc1250e7536b61a784751aad36ae05a855d016d36a6339866700d5369e25a8da5896614da6d1c55b041136860d38d9f8956052c6984d9d9a9a14dc25a834a9b371b0c3884d9985f60d3c1a54d9789621da26c4c3651b113656123857c9b2700b40b94c7f98fe08126c8c1a300d5363e1f185369a8f0d4426c85bd8b9e16f46a68d470a6d363616587189b1712c40dd84dc9b13049403b4d878b8614da6c2c3511b07172426c47478cda199432d86710e8d36061a784811aad35fe339866700d935f632a8d7b8cca01ba6bcc6530ca218262c586089aef0b3c2ca860899ab11cc66a45db8c6e176a6bac32f067a13726b9cc7d033535c6345832c9adf12c426e4d6d878a0fba6b5c66f00d135a623b84dc9acf15542ed4d65869e11d426e4d638bea10826b0c68b0cea01da260c4c107e5357e0a5819a9abb123418b4c8386da320a6adc05b006534ce64c83188cbb129c0a5865d0ddd1d560a887549a6307340cd4d258cca01b268fc3ad0629342e1e580ee99bf0e5c29b4cbb806e01ba647c32b07e132361c58304985731d41e58c2b01d9318e63a83cb01e230ae008867a9837121c2f184f4861f021c07f404b869a012c1cd830e8ed30dac68f475f86d60c623aac46d091211520abc1570ca91d4e2ca82cf04bd1d460928ce30e9f002403b474780f2002c0cd473f869a355a39ec0cb191d1cee01b8cde8e7314fc65d472389721c8a39bc0431a0d17ae1b68d328aeb1574646430585e60c121d7c565075d157e2af85748ae3157c2b845738abe15ca1d8c565076115862b085ea8bdb15842f645e98ac217a218ac2f5062907de0f181f68e6b0acc631471983da34c238bcc1b06aa30aa374c36b1a151b6e1b68d2481071b6c04146cb8db61b2a353c6db0d4d1b3e3a386e88caf1d1c32b465d8d9e197233cc6cf0cf11b0e3a886c2802b1d4400a43d38e2e0f4a380c7170e011bf638b86fc8e271d5439a470f8eaa1d4a363c7550d8d1ac63af86b0889b1c4c22647038e261da2366c7130d99)) (q (ReplayFast.packedGroup 6 0x147464b8215005200640b9820285970b2c09d884b05121e7a165c13b10960bac133885b0d76227415c860b106a08c416e86d50d6a019c3f68ca303ee151444c858f04ca0b2c0ef413b8276216c0ee813b10b63afc0ed881c82773b246f7817f027628143b888350462201413582b30c1634fc09b87cb0cae332a502c029003237bc0bf8177106a2014764860b19d634fc3e58d59140a328c3f64a0580ce28126acc067034e06bc5998119156d04ee440817f106a37bc764860b1a7e04ec09e87cb19d61dc269fc8051d723ad2675c2311a7e20743f6873502fa3aea665cccb1ab233ac44e4def9d823b3c36a81d90fda207411c817d1bdd3b5629d85709da707040aa81d90fda2074768c17d03153b3e159860b1d953b362a281f89d970b7411c87ec9d930d2419b84d90b96172403381130f3d3b1e29f81f69d8b090c761c55704053206322824b19013b06134817f10693ad6014801902ee28b40148019100a05dc75a4ebf832a201275ec0a901c51de64258267106a019c44c82a90a8a16143bc4ebb9bde1b52502ca050232289275cc1a71d6f06a451e4d3f80ce34fa75ac1af16bd3ace014801902e52c960338b249d632a2c0d48a509d5b161412a4eab85a6181a2b0c5810ac12bd631482e28f5b152c6434785805200640ba40739d623aac5708eb314fa00040378067169e19940398c3518ea00241a48337170a0464076844101d6311c62a82510b922bd45f44073986a29f46288067169e3aac759800100de19942538ae10cda196c0058df900e201cc6158c470f0a1d4462686690cfa0024758842d068e0cdc00c8021170a110462a87ad0b9a04341ff8b2907063ab404c4eb39d5629f4759800500722f146928ae102fe00a400c86a902de06e40dd87849d673aac0338b4f15c229f403786650ce22e1408c807706b630d2758c067169e2b845c2811914fa00640108eab00da19ac34a8eaf82823ab606a80649d5729f40bf80290032068c0d3816f17893a06033828f1935394e3688ce50bd138c619b8019092e0c2a709ca69064229ba6e3c1a9149506763548c75033a0664195800f01e133ae20587948fab0d9c6e38d9e8f6f00ec71886e31c091a6e035869b02cd1ec622b838306091eb61a383370b9a384a3d4c22903a91e562c385608caf1d9c36c82dc80a7330c036405180a2014c32b4791858e0bba3c2c0670f221e146fc81cd17d209445a747919c92067c2558c508f1b091c102478580ce3a045f347818cda196c6fc477982220f9c2d845ed848e1544101417f82fe00640108064816715740598cbe82ff17b40bf467f8b96137a0bfc17f146d17b633f817f0ef2069c0d585ec8ef319fc05487790f0205fc72987ad03b207743c287a50f221df431482e08ef305fc0338b2a8bdb2d940ff8b5a85171c7c268417f8cfe02a4058833700ce0064010833f0f2a1df418485ed0ef20a2c08c8a27168a2cec1ad83211c8e0c0c5a186650f3e0c6c3388e3f092e2d3c3d481cd0a7a1cbc0bf8078851719fc05485ed0ef202c419b80190612037c3ca81eb068e019c010833f141e2a6c4a48ad305162b143ea87b7080e0c84181844b159a1e7c18d83190922125c20c86e10c9917b633f80a90efa037c033812f025a102c15882d105aa0b3416387850f621e343c8817d0b0e08e467585ed141e0a2c3d6861303221584753cce50d3d17b62c3817d039a17b46f7876299d71e141a48067067e2a6c0e68503169d0a2e33f80a905161e341288abf03fe0a7c6758ab09ca728dc33f80a905161e341288b6503fe0a7c5ad8ceb834e1e023eac347066e100419f87d50f361de456d813b087e3a9c3db879115c618ec2134b258596325a57ac1bd09bd1f5608c87788f6f1edc552811b15b91ede0928119170119fe033867f144e07cc06a8eab048a0d2419b80e3146e032408c8779021e0a8414e87d50f6e1f3c26f84c914f519fe0f980d51d5609141a48347066e019c19f867f15ea2d1401b835b00d21994334866b0cce19c433e86950de6025c004807700f2045c0e68b4f01c62cac0668dbd169633ac215842d0bea051c1b8844b16a20b6c2868b37169a06f439ec5d509bd19fe0f980d50cfe00a400c873d1c8e01a40368b0d0072068c0d78b05164e12040b9473d83e60354755867f048a19943a88b250cd61a5406a802b0052006419f80e315fa033439e81191ca53aae0338a93141e2a6c33fc03700fe19fc04b4ea9835e01ba753c79507da1eb220ac2fd05fe39e2194c32908291c5633c871483f701140fd4c9f8922327a2e9c5d30a6d3a9620284010696174c2e083951a5d07ee0fd816e9d4710f41b84d07808a341a750cd3b07e134f61a18032823b014408e80769a1b154467c4bd994ca06ac5ec468d802e34f233bc6770e4a13e2194c7150cf201da193c32700220ca468682510d1a196c0cf4d0d84a203c203ac11902861a4c34886870ce201ec03a83231a193a7e0ff816e9d3b053c0b740b9810a037c05c4e9b991201b274cce4f1a053a5e2178e9586ae0dc2713c3331c4d3a4e023830c9d230d6428483709a6b019c1f282591a690cb625381ad04a20cb4360868b0cb603c40078e489d1f1c7c2674dfb878a1bb433884331b7a048c0278dfa9d1b11dc26d4e8b87e235ac3864e898aaa0e92743ccdd00d13a162e584da9caf395c03643af818a) (q (ReplayFast.packedGroup 6 0x363e21f816d85b6050a0b4c16d02d135f600d8d929ad304544f081129ab332240374d4786660d1426f4d3f93ce0e2c4ae4d37837a175426d4b93885e10ec5c94d2f8ad60c7a691c1bd0d3133f61a88d9c99ef0d4426c834507fd20d6197883499db0d5c1e8867a99d70f142558dde99b30f2c1e28b4699af0f4408d80ee99970c0c1fa4ca383d607b41564c5b83e207b40814943886e110462d40f181e2250a64ec559074d326e1f28d8e991b10dc74a4c7f8de63a5a502ce4f00d1279600f803102dd2786043810493b3112420249d18ada034411649cf854e03d415749c38b9638da4d0c56b1b49264e37081de931b0324071498b88ae167426d498783fe0072278c32509e1149e2938cfc92fb00e46be47d5839a1f5239dc3d10e7500960dd8024826708dc09943278c423b52009c013064d25ae0db806c92d30b4409a4965837635a2226c2f90899020e0f480828e7300fc64641e383c61ce205cc0430171256e0228e9c8f2b0af43ca40b3852602ca44ec2951d8922063218cec81970914065484b8aae38ea3aac0cd19b112de25b8754906b0cf426f473d8956067a078c0f1096227bc25181e503ce07340d0827d8cb619b472340f181e206f434c88810076079c0f1897d04fa1cf422b84771326069c34d473d910203c40de84db0ba2172c4f08321139e016c41a84a10e6e15f234cc3510e7909f60f481e51095078663f801c81e31a64078889d034606ec64d81e104f922660e681230fa909f64b489c3131638fc41a89ef0212021c1b38da1193a196c08b8e4c83c30bcc01d81e903ce01ac33286551342256c44c84570cce1bcc376866d0d9a196c078849b0ad6078471f896a83c30d6c1a881e103ca079c0f189650332067c6cf80710656128c4f784d91a8e16742e489d104fa276421a84170c3a0dc244ecc9b113a0096022847702e6136c2e4802512f3328c032489d8d32326c4d0889d12b525ae6d089ee92b700ec4c381ab1c7e01ac4f7866d0956196c4bc489d86a2268401d81b1113201ac22b866d0cb6256a44cc03b03622274035469980760bcc0f481e700aa19543328d9113420c8401d82f303d2079c02a86590d5a195434c896b06a222624bcc1e503ce06ac0cf489983ca079c4bc84a3096222624bcc1e703c613746b48457140a262a4b5c321110227824adc1e503ce13746b784a3113325e44f740f185e607a40f281e71132391c33686650cb631d407580f100e20cac0d0484b8232391c66e80ea906b256c4b5805b007607a40f18e47106a19a433e809701aa3704723866d0d3a26844c681b10606212a4b5c88112d62792664c1bd03bd25ae2ea8881106a0e0c4f2896b06a22012651cced094120d601d81e903c620d47234c9b91022792643c5d510092276336869d1095220644e888112b52c9633286ed082d2b06277841689e30f1421784e709e23a5c66b8416913b22744ed4979839a068244ec979064222744f789c700b6010c17981e503ce391c21e866d0cd6226432d869500ca03540a080711bd928160d88166913b276c190889d05e6013c44c489d8dd2271a44cc1e903ce00ec70c8e46912b332427e4891808a05ca440c03b03d2078c681838b106921de0248e9e90d700ec6d78d0290b710ec1b8442988fa10a2425c1e703c600e40b348359a6e19a240ec1091a4520161ed810b080d1fb61e28e588fb311dc0b947cb890e347c211479f892a126a3c2c24d0af91de60298ea28ee302840194767878a0fc23b1c2ff1a5d0d7617a83c506ba19ea3a2c3c507e51bfe1b28dfa8daf011c184432982460d9421983c506511b460808105010e045235dc1231b8514161478d8c89ff141419e84fe82673b1c099875a8d6f033407146a58b0a16c2165c55d01623772131c23f0abd04ee336806a818b1fb413180c502fe328a062c0c504c600640148173100a04ec1a4833709ba1a92062c26306920cdc26e88910596225411f813b0c5e1884316861510b62264440889d1c8631ac164858b1c6e21dc3e58e6f0816031437f886a8597098c402813b06920cdc01480191b2a05dc44884dd05962264640854b10b61fb465186a50c3a18cc44e88810d76162c31c85d907f60a92352cbd1035e2942165c7ed04c6201444884c90276365441a854504f60cdc1a484dd005200640bb8233194607dc5e886b70c521a9442d818b03b605f440e426383ba216c13188991d02212c76081dd10b6076440e82b50fda08e4448813b05961b5c44a862f05ba1b4436a84bb0d463b4a36bc2cb04c622640ee885b0fda08e444881d9103a04ec01480190a9636540ba81c109761b4430e8633113a220464383fb0f3d1b4615a82dd15821b5c0e6872d0a1d0b2e131889905461e7a131c1dd10b6076440e82b50fda08e4448813b06920cdc2ce862909b2098c16e86d50da21b4c35a874519ca1c3c76a8cfb112a22746ca86bb106a1e142a281c103f202443bc426386920cdc2ce84d903ba216c3f682391122076440e826704da212c35d889d19f63a9c769413b8c163b2409d884b0d7622741318e81113207740ec87ed10b62074448823902fa0ae467d87630ece1a8c36c8ecb04ce07040aa818a84c704ec42582cb0e66216c4028b25103a019c64d889904f233dc3ec86bb113a182c131883504620b7444886d10caf339467d42638276212c03382cb04c6) (ReplayFast.packedGroup 6 0xccc1e183e10ed207540de8d470536077a3b4c1bd043a38e42ce85cb1386250c223814307e223cc47a861d13f503de0de80671a0619ac34a86670de61994338821d044204d407b894f09620db46cc894506b601ec4e481c30ed1253e4f881ed03d6252c4a7843d06b23d7c0a1895305b2172c1534d5392f6383410e822103da07c44b683db020a045c09a8d53126e340c3328671128a27c61ad807b039a27c27cac1ab1db9354e1ed80670962354c1b68e3d139327244d74e0d928a25747ca8e0d1b5a24ca706cf991f36258c4db80671f223e5c4d38e0d0cc93e6e7a8806712d93e661ad8f970cca19c402780771b5a26da7cbc06d00d2068c01c8eff1b5a260a7cac9c912da010c0338d5a890307bc0f5848102ed26de0f681f1022e046409189631f1626da7c9c1ed03e225bc7c589f691ff12ec299852303d605540fa81b308c6121447f4ca38baa328a6a9c3511aa5356e0f781f105fa356a7c8c2fd03de07c40218d5a9f1f08c47c6c269195e1cd27c5c3e102093e262a286a49f0f06f423b8e8d054200722c6c3510b1a173c26d4f85837217547464f8388e633f27c0c1bb08ee3a3400e84a10b9e1e327bfc1b51c6631be6378ee08447085c11182ee9efb003473045c587720ed424584910b893dee3328e469ef31a440a04e11810e09647084f078ca6193c2bd85f904593106174857c8b8b1b8422185c50a6e17c47834c3d8ab614da219cc3d086631026a7c47d1a9d3dde3708d79842a35e27bac099012e0c0c13b84d29ee738743794f71821a101a7b7c08901753db623e89869e673ccc3344d4f809a353a37ac6f51d453dae21e8e988b9b0bac2e645d386a2174a7b4c5c909b53d9e03f897c9e6b046c6f583d11e693d966a6834d08860ffc32783930be214da7b1c24f18f9374e6e9838e9ec3093c0824f5f8882142c1b84f5b834a3d6a7aec0871c213d6e1288f449e5716947954ee78b463b9a7acc23f03153d5e2d583f48e0b33ac38287669eab199c6818b0c9ea70cbc1844f5185f6011c6894dd587a2046c1b18dd500d2004433286670dda33b4379841709ca32327a7c1a700d539c601c8e709e9b0a9c15285d502213d2e22083709e9306a40d78a449e8f1fec0af88069e8b052c39e4f438892249a464c1c111913d060d581a7172d3cfe0fa81669e7b3cec50d803d14893cee01c803716011a6e0fa869a9e731c7c7704cb5996a03aa77fc0451dfd3cde0d28a549e6b1a1c38884169e670ecc1824cd1887a10bc51d45218a4233424cbc1a7132d36960d38bba82e311740b845d38baa36922e0c5c10ba53c5e0d78f16928710f44a14f31887e30e2716ce2d032132a62928ca89e5f09dc4654e4f9c9e01aa5cec1af17393cb612480e293930c844e440ef81d603bc007832b033d3cae16d827e9e53382c0814b9d83562e723a7c38b188903b608c874f01d93c9e14281049e43085c7904f2583562f82791c441184d3c8610a81d49ab300ec6ac8d2d8b4e34b2166c3511b2220741668f209533046c54c4f219a6e097c38c84b509b13c7e0de8e849e3b0d142034f1b86b22bb276ec4ab1db93c662d383f49e2f069c5d94f15834e2d7a789c477130d3c462db8536973b069c5ce4bb9834e2ee2294c529074139461b383d1024a3942787c1231c013bf63388efc9e1b09340714f0b8592140a784c2cd02693c1e2dc864e9df7074477d4a959e022a52782c107061d3c0e2b58567093d3b7601d8edc9e03070c7784eff83d607bc0b74efd903a045c7004efb83a608b277ac1191de936c640e8d911b6236ba75fc1eb1d7d3be60dc801d03be3bde1758d949deb0944724800f01d53bce3218d949de30bac0ef4eef8b4a0b6c1404cbb87860412371c321184918166188321184114b665d86e30e7101762468d5d00ba13f444a83bd0a5a18124bbc97512ee08b2747c5a31d1d3bb60e187469dd706e40ef4ee980b60c72773c4a50a0e1332747c5071d1d261e0dc89869dcb159c2b486508dcf1cb43734ee3985e0e2c58e44d1894a14242684ee1894a14242674edf8386077a76ec3671db707343a3c74700d53b6664d81049daf2b4c76ac32115993b4e227855309413b3e1b5848d0dd2127c02e805f0af608b4765c1d30bee13fa227c4a1093e113c242419d84a206746bd4da587b6042c202444d83fe36920a6c14d089936be0848dae8ecf10cc3b34ec984a20672763c1f300393a1e0a4819a9bab3a1c6ea44a98602054401943cf89520f3c33d4ec587b6041272fce5f07e13b062a984848ebb157c3ae85e89d4f0d647534081810201fc1e94ebf848608b2671cce31a413ae60058df89d6b13ec24c4ea7894a13da74fc3cb07160fba74ec3bf085517362e686529d2b045c40e4ddd8ab20e821afc4a506be19ea375c2c90c0d0f4e1e986ea99af129c0d68ddc8e27094466b42538332066c12984ad0e253a3e25284d09d031c8c29b4e6f8af639ba0fec0e103f939be2fa84430ca1390e04580329c7733042b84e19895613da042c04301be021405b4e11820e040a6f7c0c9045922e62208a7e83fb07f445c40d381be02140694ded894e06a46af4d0f886e343a6efc7371c220c6a6eec5a509a1375e007809c9b870c845344daf87b6101a6b8c3d11ae237aa6d2c087020e22e26d0c3db020127861f089e09b3b07fc0714d939d1e32326c8c3db1bad)))) (q (q (ReplayFast.packedGroup 6 0x80a0f0c2c3048a07ac12f852500b2076c39982450586097c654897b0a3a08140bd87190bc21dc40c4824505961dfc24b81dd03c11dfe3bf87970f5e1eac2a1872e92f725dc67c48cb836e16ac46549778a3a097a2f0c14f0bc11dc6056877092eb04643a88f788e23048c1e2835b087a19cc379871100f62b047514973897a1d9a194c365065125c663b8dbc81ef00ec6d48dbc80230d6c08c8dcf00ee004433986710de203da2c8c5910c0125be1798cea92db0e2c72c496998de01b24b3c5f905a2109a26dc53f0eb611a66f3874288a311446d385c308e6136a228c4dd09be11cc2348f1082a711440a9496381921074098476589d21d924b0c23b0a7e3e324afc4ef0ecb17a4289872d0ec918261a786d68b6b10dc01d8dd48b671d447bd45179e723a42171c4631efd0b7e2d985170b690b4e169860884170b8c10582de867b0cec19e859a92bb14fc669875a92b30b74663875a92af2f9c5ce81a9148525566de8e171919254e023894f80b601924a6c2711f1111c621e8b9288ab11c422a494b810e37a24a2c03b1e750536256814c927b0db467140d380ae034a49bc1bb1d190c9e11f8326926303244b440cf819e3762497c10d1d49055e01e815683fb021c6f481fc91ff32dc72348ed808e11f4186801d0596346a194cdfb06521994717400d86ca19c433d800d1b79239e2848ea691cb016c6ef435f85ea0d7a46ac367023230ac33280690002000c6e748d19cae19b41c18cff1cb9233e02d847d1a36230e6ab8e93065e34ca29ac6f30a6a1bc2298c4691f0511560a8849308a90fa637983e91d2101c66ab804708ae0c24269838300e1147e298851f074922d60d78eda9167297c0d78c088fdb00ec799806e8e1b35b46f1870d000235aa1f2c3e51c211f3e65c8d0288df12d419e805b0dae11bc1bc83188a6b1a1c33880ec8a5300ec17983cb0cf6199403444c19a721302291c1191c01146e036866d0cd633fc3848c8f09a511362a78de486f7092c2a686490af9063e0fb8e29031d07f61d1808703fa019c28d85231922011402c837b0162037c116814f02ea00cc2ac876286f70e8c0438c911b5611341d0837b1cf9146e28d85288a4714d429183a08c2f239c472861711b91f1e46187c7119e09ac46847c784ea09bc46a4455896611523ddc50d17d511be2378d568f7306bc76e453387aa358c66d86da89830bec1a68e3486ff01146e6806485370dfc067808e8443153c2be421f803226a2109c2c90586166a0f8c1bb08ee00720f7ce171be104fe25883511c6903ae21787ec81cb0d3c23a84d8818b31c46f6407186560fca00cc97b01d6251449b813f0031018e3798e4b0de1006649b801900da0d6c08c86650ce201dc000804f001619ac34a86690766393434e821d044203940968071008e01c40318045008603144ae89af131e27ac2318e05012a059a062c14106de22ca038c1ef03e2019406a814106de1f3c3e880328033087c00c8055126e0d6c03686650ce201dc49b8019043e015417a8117024601c44b6835b03da07c403686650cd6199c33887090de601dc6de8117042604140628f92843f24dc09fc1a3035e3bfc4cb40c5878610f472f8ea2803324dc00c8665018a019c034806d006a00e40d18d5b1dfe2622062c9731c66258477f81a300d900661ad86710032031409f8077022e087a09fc937027e087e4b6821383da07c4762413f80b6087411081ed025a019c14d8d911ab63d440858045135e268c4f581b70002002c4ae89a3131e118c34d40c5803219c449b835b03da07c44b389d700ce0a6c6c883db02162564082899d006e340c08b81b70cda19a4335807719fe19f434a804f00123d444d3899d13ae129c06280d51b8226240e088fe818b3dd409f40198ce20d6c0f681f1003201dc6de81170f72045c0388f93126e0d6c4b6805b022e07b40f88067020a3d447c883c307c226dc260895e80e307b40f889731f1627f200cc7bb13d60004027800b0d5224dc1ad821d044200647a8833f00ce0d2418c812d12de06bc6fc81cd087a37ec0e1807112ea1f1c4b884190a05006649b835b0032258c4da80671f22255c7b585091c7e26f200cc1ef03d6084c0628463043e0064033817512c1087e6ad8045131d03160628f9100d219a41d98d3f0609084e2998523043e08741098221090a3bfc0228e3f0346356c0338edd12ed1eee027896700ce3d444e447b992ce3e2c4e94481829600f479f40f79a560d6c21e83cb1d461b0c25e83f081d725ec07b8937128a120410e822101ca04b41ad81190f72068c0de806d0cca19c463a8077001203ac12889a28f733bfc08c835b01ca07b40f5892f0cca19ac3388c750d2a01ec03b81c3009e00243dd80eb032a1ee445a8d130086043c7a682d902860dbc476492f9a0601a40368039035625544c08769821a328a240c94506b61da40008003006a00ec01c8dcf136a26540dd84808ed30d6c03486650ce231d407689e681ef25ec7068d5301ee24bc4b68d030cd61c2408b809103da07c414d8105022a0f840de8931129625343b4876692630f0c09189f7087a1da41f8492f822e07b40f8892f1262048c08283e1127903de07b89368ed316746a340f79c1a03dc4b6829b843a08840f681f101fa382c62d40f79a0619ac38486950122087c10e81ed03e2044408a80f7020a) (ReplayFast.packedGroup 6 0x11cc608801f004e07743478ca284270d0c1a0824b04260bba651cca31152229c31288608c47188c445888d0c42222266dc7af0f4e18843d546238c4622a431688ac8c47189c31188a68f5b304413487fd109a187431788530f5a213a669c59d18221fec140883b197f187431788410f5a20f265cc8330c3e210265bc811101618544064ca99952187431788ae995f32bc30e8629116132be4558613115131ae6358d689953219c30a88629947328c432862110c5328e31786291159323e317888a98ef048c6dc4c7184a203ba637c341003e00bc7ae8107050e02ea09cce9f1b7e04e46704c5b803e009c0324be386820ce420a842a827b2f8c3e4813d0f851e8e3d183130f3130ae0ec8500982330dc60882fd05f634245fc4c11986e0bec1908c0c84e320b4138884297d72fac135826d101d2fae3ff827310c92f8e09c813710b12f765cd87fd04f621425cdc26f04e2203a29ac43d0a692e4e1a18331037a269232fc23f0cbd2cde432883f04d2214257fc53d0add2b0602d831895071bc433888c5839a37ca460c8c11e5e2312526c43b1e3127f67718bfa93f7016c7748d19008e03340528f5293ef074c2f5497192e2340a377c2f30ddd27c62c5854b0c6e17624f5ccc70569279e2c785de8cbf38ec0c9405780ce015c72145738482197c2b9422b845608a46a542d1819a0324215424984920b14168822d019a10aa105ccaf041515ce29e857293af15140ac81f71c523b424e9c293197d159631482dc882f366c20b42b5856a0b721d5c56504221c041d5471196762d0c1908b448a8f3b5c562418f8a8e057c0c740dd81ba15ca273c3c506b610f4388840909ce139438ac07b0e2a105a29ac35b0a6a0dc24e1c2b502fa08e435e49bd896213f2491c43f1e311a662db84d882cb01040b243458b0a136a0f0c5d50d320d140f0452786b6393a1ecc923124a189448b433b869a1b5c1c983991aae016c023833b068e0f6418b8d5b0a4e14da499c38312650c5e2b6856b062d26de6a68393183a38f24dac219042a04d24d4c5d503c1269e1ea84430a660ffa4d2c5d109bd268e13b883a92bb070c39146c9846e2572347c78500c9170e2db85c30ec517462df85d10ec5133619584cc8577069c3ea412785760954093868f0d910b1e1638134933b0f8407f4015807a01fc00a4679839a06a46f040e994ae2afc4d289a30cf22f5417d80471b5a2f9c4ce8be91c7e2f7c0748be3069a1cfc6828d4f061211e457f8b9b072638cc60e86650ce22d946dd8f0f166e320c5f2499d97c219e45ea8dad17ce2afc38cc4a506b606bc0e68747000a00041228df88cf32f8455f832117be38fc5f487190cf22f9a38ccbe1157e0c845ef8e3f0f722fa233cca571b5a2f5433c81a31db919e62558a571b5a2f545f083211dba2d945ef81a700b62e6c0128477126e37040f88be31c4e35f438c88d51bee2cda074cbe116ca2afc1908bd5008e36b45f38be100aa0d844d289a3087a004459b867917ca0f8470d86650cce19c43798c791c023a4475181c3022e2fa4286836d17d617ac39185f5066a03a4215467980aa0d8417a8dbd12aa0f1433986790dde199c25fc4bf00d9185e11c82dc873b0a5c1774395916a185a044c08907290c7e1da831e872b012408681ff072a02ea1a2c345073a376a4cbc0c701c5265625381ad1a89263e175864c931312c422285eb0895260631b8e3692f7092c324822085a30b446f7478d8a8a09dc0fb46818a9e1e1212ec5510f1903d607a812e81f303d412e40db8aa2091c10340af81820dcc04a83b10d02036a052c379015d023e1be80a501f2023a2c8c591199e137a42dc3590a16216a499c4570fd923861fc83a08f77069c76e4733839a1ab601c81a70e8d19761e2842f1d1501de00c89dc802b06a40a5865d002a196433986ad00ee039c72446e9835e24ca227c4571dc10e06267871d0d52367a122cc711cd106163558d5e802f1ba400b8d5d066a12e4074c30906160de46a840158d56052c6fe801501d23922030c43b087e2da202cc061048a367402c40ad85fe0bec1988405075102862cd876280b309144708ca7014202b406587bb0ab60184148829503d60b9424f8f031d7e0e0402c818500661ccc19b830909be113a0f0c1e10d310e0620a82fb06020cc41c08484829f01140a748e9950629842318a4c91c31eec25048b5835e3c523ddcef700c11cce1a48d3c8c2f3adc516440389de39020cec32f0666109a0bfc1ab0339053e0a7817280c305fc030440182fa3d6411f853d1cfd08161b384a51169078619a8f1c80c301842ad8551094105a65f387bb17c10186122820503c2185c67c8203059602843998245080602840f58f03094211b46a6806102d20ce41988763082a100420386470b1610ac22444038afa320432484028ee3159c2b4864a8c2f091410187711b2a185c3bfc4770941185e2ee8cf91cf609141018d9505921dfc22586168eff17746ca8beb0efe05ac25048cb91962f745f348cb8b4e169460846178c2e232c313860f11c5232e474862d11c11dc67818245040607ac370814f040a33e40f0806103ba076c3b8878f8f061e3c0ca87868703137c6a383808e670b1c399477f98a631244658a7e8e6703f40964719815204522f0c1151d8a043a292c1ad14a503f679480fc83c3091416181e112ee)) (q (ReplayFast.packedGroup 6 0x153434746398062007c6ca81748baf00c400f8d9502dd141e2a68484854b0584407813b043d058605b813b182217740b0861d0546141a0b0c0b70276177415082a30062007c2a583f102ee175c2c582fb10222104152889f098e05821f8c30105f6279424242a58a9604ec2eb858b115502de030813b18221e4c05b8b710f560a94315861f0f5e1ecc2a5858b0bad0a965b887ab054a36543c542a58f3a2dc43d580b700c21e4c09d8c1106860cc417d801f05fe0ce401781f317b21dac05a8bdd0f5e17742a583a90bae18e43cb8d350b1e1ecc04a82a50c3a2c4c5878af303460f2c1f8870b094e1c825eec1f316e21eac05b80610f2604ec608830105f60bfc2ce861311961ecc1548c09194a168c2a78b0f012a1e5a5eccb710f5601843c98c1111021ebc31487a696e301843c98b71182102de0308793182202dc3d58b718c5e1e9a05bc0610f26304405b879d0c661e9a05bc0610f262cfc440876b07ee1e5c017801f016e0bec6ca878b012a2c3259fcc1106820cc417d801f05fe00bc3d784070c4a1eac3408d950a9e0832306c8a7115618344544ac9892e14023ecc3410a9e02b2301c6270f39018609d806103ba141e405821f85f622ca030c061027630441a182fb0672087c28388bb0fb2152c3b1858b0c051f660ee8c1102760bec28387d900c201d44f28ed280eb0a5464540618276304417d80610486141c3ec82ef0526336c6ca806180c22f6460882fb00ea1434564829717ae06a44f28ba09593304403a850d00c22f842d2883f115a185445881d783ba1d4c5ee407583ba304409d806117ae075c03a47d986860ce41628f0a83af0bec018801f05d205bc5f381a5175101d609d82fb1822141c0308bd706720d0c5ec81db0a0a140c0ca82c905de0a14427862110a101865ec82d90276304417d824b00c2141c0eb8c1718022dc422087d90386074c1778ac9021601d459f47d982760d0c19c8501092e1f6260bcc1102760bec283850d182d075e1a18339073a075c7854c1786860bec018801f0672076c280816f092e32a240dc2fb1815180e0ed850280c301845ec44e184960b24270860280c3092c60882fb00c2112c40d4507982e14342838c02982f30042858c1690373044446860f111e0b24177839d050a200c424819503b6206a654cf491742286c3ee416182c22ea2635c4c5100d30ae083810905de1e441618d6897b330ac608834106622f6434087af080e189c225879c985704ec608834106620bec00f802f016a2f643d7878b0ed6189c3ce897b080e1e5c04a8b0f0b462c4a5ecccdb18212f5e4078bd3901a18844054b6d90061fac40d883313ae2232556c41d195914965ec81af0a49298617d8c08948b224c26588a88fb3279417d8a651752286c0d387dc841b02d41d341938062007c3ec418d832608340c64a1b9e8e05640ad883690bf219460882ff05fa328c43084970c4e183c42f885910ce0c4c49a885693471d4c415499990360654424493588320eea44ec5690b161d8a3c6c2310f191eb60ca884e8b7b0fb43ce45059046209431088268437069c293413b98220d0c19889650276086c03b8b92843706f417d85670ad2261410d8cb684df32a445588a70c32218210dc2fb034e24d209dcc1106860bec19c813b0436089c2b38569135622ec4e0850b1156229c30c82ef10c104ee17d813b14ba04ec1a1833112ca304417d826f14a6141426c85bd03ba22a465188610bda268a2dec2fb06860ce42858a6703ba328c24b8c2a8a0b0bec09d8c1104de294c1a1833112ca291403b830100560ce42de84d714c210ec44e850b14ce077417d8a53148a068c1a18339155a26640fa8a1b16da140c28287ad0fca057c42e4b6d8682007c017858b0ea6359c3d680bb18d62162556cc11196617b42c58ca89333304465f882c913b068c6088893113a21844cc88a70c3222ac2c5875319661eb441d49998bda152c41d87630b1e1eb244ec89d09bb1fc40af883a84df01dc1a1833112ca0bfc26e84df19aa163c4cc8aad10162134135826f10c2227441d4aad86860cc426f82ff09ba33542c583390a162ab428189bd092e076c6544aad85f6299a4ccc2fb14a504ee17d807706860cc44b28c1105fe0ce409d8be11332137426f8cd519a6162c4058b6d0a16125c27e8bda93332f8417d82fd17a60d541a1833112ca2e5c01c807706820c040158339005e068c0a589990b3a16f45eb806f087619b4335865b0e120fc472a832b166a067c1278abb020a01544cdc1171b71266617d81a306860cc44b28b9709b2115c0a5803905f60bf45e9899b13320bc455d805500d631b433686650d3a19c432a816718f238040618233038a072435e413b85f601dc1a1833112ca304409d8ba119c20d0c198896505f60c0401583390b3a16f45d28cd3155a10ec1a1833112ca0bec17e8b9f06820ce4017806d0cca19ac33386710e121bcc63c8e011caa216c0e18117165a2eac6e8850299a70bec7a0413b807206c409d82fb18220ce4198807706020d0c0158ce30b7a01840d889650d9a33e42f6854b0ec6163c66987ad0896320442c4cf985f6304419c833100ee0c041a1802b19c616f4030859d03622db426b844b1116222444187eb0c5e39da5b6c34306620bfc26e8cb70b163352030c06117fa11045b64ce386860cc4670c4df09b2) (q (ReplayFast.packedGroup 6 0xaa10fcee51e0d08760d68ef480bb0dac02e408183d20202109c3d713b1083619a846e830306c434d40b79e06352a05ac4430a6502be1ac8f5e815b0d8c1e7402b982200ac311802b016a229c6088161015a02bc1a1833103b614140ee8bd309be13240c087ad059216541328285016d06063a98be704e6213a05acc1102c200ac056853b0c420c0417e87f10e5e05f40c0850518ce2282056c8af0c4222aa015c02b041a02bc125856702c20184056821305de087416487630a9a1502056c02b041a02bc0b08061015a0dec2a040ad815e00ac13383430672076c0ee84e1159208340308d95016a0c0c40f87ef100e02b441b40b58fce2064400882f015b08cc4eb402b815e087c2a78681049630440b082270ace0b2417780771726099c18082fd015a0ec401587d9073a0a941f8849b18ce0fec31387730fe2208c11a89d6805730440578161044e092c16482ef0ace01dc5c9821f0d02153c05683b106020ce4198826706860d0400f802b005e0bf449780b5073a0a944f283f1072a126c14e8c6707f71dbc11a8b6c815b0bfc180854f194a0cc41a082fd05260a4420280ad054a07fc1ca85070936319c4cc829d85f6189c21f844111262ee4474421f982202bc1258161044e159c16482ef00ee2e4c018821f0a0e06e443b89e50a9a274c30187a6843f0184608821f0c4e0a7443443b19066189c41d42c382fa060441040af8182304416183b101820fec41680c102c2219c2eb8857041a2154030830310ba153442f87e50f0a08cc057876c8997049459543fb9b2a0ec2161c8590c4e2182152c8030c4e202a113c8ab0c4e223a110c3e7075105860b08c110bc6088430640a186860d0411382c30141088630a860f115905860308c1104420a9410683fb09960dec0b044cb98220a94106860f044201841bd821e87f721c4307886c854b0a94307861111110a96454861b111908860608c1110ca183c43040c1982203042f18cae842321c40b0c3031135030660882d9194608444588c1106020bfc110854d092e1fd465288a302c208e40c088510ac6175c3c281e5056621f43bb80c10d79088610880611822226c0b0820d060621c2106c2fb003e0bfc01786810a9e0884265824704190846608816107f614bc1088c110c52087c0304211982218a418082ff0a9a125c3c28caf10da1fc43b988a10bae329411c8563030221ec42683730182079415982110e020a922a0c89f060621ca297c2fb05fe153c2658b3f0741132e17d82ff07f21a3a1fdcc1105b2328a1d8cca318210a9618983b085430b544b1429d8606220a10fc893060621b20bbc34106620bec17f84070a9e0e9a0b0c2a50c5218ac444413b8626221205bc341005e040c55680fe80c3018460880b702c205dc09d8ca307f6087c265888a843f304403080b702c205dc09d8ca307f618c43178888827718e40b080b7043e04ec2f6810d01b504ee10f817702c202dc030813b1822328c60883fb0542155c662829c843f0184608821f1946087c0bb8161016e30441fd84cb191e2222265c6330c62229a14ec29d111e1864445429d8c62187c457421f853a087c05b816107f605dc60887f10c661faa10fc29d0a9602dc0b083fb043e115c0bb813b18220bec265852f130617641518a1a8997152c2b3830105f60bfc2e0876313e2163c65c815f172e09a4424861f10a50a7610f813b18220bec14e883f0fea057c5d482fb0fea057c454850d17410a96446863311510a7610f817702c202dc608829d0a8218ac31483e7195e20ec44485d702be0fe443d878d10da0dcc35c86fd071d0a760bb8c110c521fc210fc17702c202dc030813b18220a746518507043d0a7618082fb07f60a7476088830c62225a14ec507110618cc449421f913618a4449417780c204ec608830105f605dc10f84850a0e154c651421f80c221740bb8161016e018409d8c1105f6218410f8865194613145d487e502be056c41687210ffd087e18082fb05fe0fec42c861b0c5a219c431856913e2170415189bb0dd21ffa0bbc0b70062007c10f829d054a0a841518176853b0a74152c061043e2174432813b18220bec17e8861194613145fa8d9509950a760b080b700c204ec60883fb10b2218430d862d10ce27c4431421f82c202dc030813b1822087c14e83fb0aa6176442c858b10ce186c430429d80c204ec608886505f630242d28bd4843f06e405b806102760bec17e87ff043e2194430885f09922fd210fc2a113c9058605b816100c20a74432813b0bba0a8c10f87fe853b0bec608813b0c4a1dac4658061054a141c42e87e502be056c3ff829d10591896608859d00c2328c608813b0c4a16746ca8061099700c400f885f02e9058605b813b18220bec0b088cb09960a7415281b90f150a96608859d05491e2e17d8c1102761dac314850709bb1374449476b9752168c5d2462585f60bf45fa85a317e1175e17f82fd1269132e60886290276175c31285071016224c2658a608c4b3044312813b05f6203460485a303522e922ebcc110b3a01842eb8ca282c302dc0b0876b027617741518c1105f622cc406862f10151dae0b082a518211c2e2ad8484854b01846514161816e058415286390e161c8614e85ec8e1718e441f813b0a0e226c17d87f502be2e8a347c54f0741141e18082fb0a0d18e600f80270c72) (ReplayFast.packedGroup 6 0x2cc0ee82fd090a127c19c834303b2140c24a821702f608a478182ff00ee14dc2c7857f02aa05ac305801f004e0194071809104721fcc3f187e512c21f8211cc18b10c62154200881683170acc11c818b0d3e1a8c67286d508061cd42b2426386820bfc19c82fd1d3908de05b80b303ba1932111c327115908863fa87f70fba1f843f885810992136a05bc0b300ee1284608826f02c20d0c19c82fd1e0608840ed8503044602da110c55306020bec018801f05320a542e886828417103430241f9858e078c302418f8466063a0f1c1e3111e10fc3ed41e383c61f2420687c483c71044209887483af227c43c84130f990616458887d08261f5a09bc6e3177904ce17d82fd1a9103d617d82fd13922772059c4a10bb60c0417f80b303e6075c142826901ea04cc4378559194a1764154413381ea09a413380b303ae0a1465182fb05fe1b240998091193a21c2099c0b303ae0a14651826904ce03d409b82370eb61d3436c82b50eb61d0c38786c9012204cc0aa830105f60bf40c284850ab22064633849e830b0c0417f84bb08e608841eb8ca50b0a211209bc30105f6219442a85590eb604cc364874302aa02443878221090903d613482670166075c1428ca30a920a8407a886310c21d6c364874307161c3c35282df0f26210c264828d0ffd03d605981d7050a09a4150854904ce328c11880f5114e1d6c3a186b30e1e07e41c587a70d4a2134146880b0e961fc207ac0b30462075c14282690542099c651842d01ea2564131875b03c61b2415b87430e9a0e2c04a870f0db20b7c57a84bd099205040c2869281eb08c42a4826701ea1dd409b86d50da61ad438781f907161eac35282df109e0a341934137856a0b7441282b70fa6107449840f5846215240f9809504160ec409b87ab0fa6107407a42a184ce328c4568aff0d921d3404a86d90eee1ebc11b886504ce07cc4ac8735056e21443eb828d139e0a82134c0b303ae0a141bd8865068a09a43a9885086f70a141bd43cf85f60bfc6ee437b83e60f3c1a2c2fd17c20c845ef4327914e132440642858c8200ac4568237050a21440ee880f17361832142c64100560c0417f8595194a32b45568c930ab2102c3eb887d1cca21c20ebc0b30c4630443298285115222341b7837b03ad0a163118c110ca602cc193888b11120a140ee888906860cc426f8803099209ec5f3428584ce1e7414b8285100621242648344864f0c9c45380b30c46304432981f303ba202c2a08cbd0fe10c9e1b786231822194c175832686f7188c60882eb0ca50c9e3118c110ca602cc0ebc1d717c102ce059802b0c160c9c320837b1076131c419883d06de15bc3a4872d03ba14543fd437b816600ac19385690a5e17bc00f802705fa02dc02cc22900b20192193c0b3005615a4234837b105a14bc2ca85ef1086141424f8beb064d141617e850486f711a4059853b107a02cc234837b0a7700ac2b482fd0a5e17bc29d85058a0a37fa29dc5690a5e165424f832704f209b43fe4505842e02da1bdc0b308d200ac305823b0a7615c43f0883b0e9a1b641bd89a288d302cc234882d04ce20f4015860b06020bf424f8c6704c6204a234c267064e127a1ebc53b047611a42b843278056182c18082fd18ce0c9c43088a704c6208a193c5690a5e0bf41808c670b2a141440b8825102a1f7c1eb83268a0b0bf4180802b0ad214bc2f7849502f616542828863073a1f92282c02b0c16098c42787f304723aec1bd42638a7608ec4f5857081670c0417e88ad107e02cc651886504761414133849f18ce209c3fa82b5198e098a282c49f0ad214bc06085ef06020bf46338495042e37fc0ef40b38ab622b418082fd04861414133820302aa1fd424f8c670f5e209c059840110e1141612182c90ad214bc2ca885106020bf43088c11093e319c28282ef052206545eb461191521904446836f05d62f82306ccbd0fe9180e3cb83030f41176e2a980771139145626485148bb30bec17f855911c1175e2c5854b0bb5100e4268853080620522b2c565107516be3cc884b10611596420830105fa100c2f4881309c613a40c388388573214c135881085670ae415988528aab2124423840d10a513ce42b840d10cd0f061e087f6875302ac2aa82fb05fe0ff41d443fb89e60fec45544f389de13cc45043c1878210443da43c1881610341e087e882d705ac29942218056182c1a1833105f60bfc25d84d908e6088416f428386860d04198830105fe0ce401781031a6a0a0c27585368ac722a441d827710c10a9615287f48aaf09c459b41f78fea13143f8415f8056182c3f8883b1156218411985450b020ae416e86d50da61ad438781f70b5e057c25d850711251506405827b107514ce18082fb0e1514be18082ff03d630f21e7c75304e30f3c13844eb8ace15a432644e186820bfc19c82fd07760efc068842687830bfc17e80d10781131e2a2853b10790306060802b10c905860158161116111be237880f18d6202a237ca450992131c44d42c781920b1a21fc40f10fd0e7611f839c87f713ac45243f189d220821ebc74d0db20dea1e7c27704da20aa1d8c84f1f1e20f21cec19119820c9a1bdc239056609b42b242a58fc209dc3f2429d8582257a139cf851f01060601e818081430b2405042658a9a0fc211ac4b50d31089e0de867e80bf017c64f402b8b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fec3b185b908de00c42848c0b02bf0764391403180560bec01382ff0062007c032857502ea13745d140d18056018417f833905fa0eec1df80d10be2349a098c559026104de17d82ff079e0e84098c54f094104b65c18c4b02462b7a092c86f07da22b207cc2ff05fa107c1dd40db83ba11ba064c5f119a902e614b8114816f1ebc2de879681670d0c19881dd09bd01660f6858f005f159c2a587628057316c017802b00b20934340857d00b2152c2a68210805f02dc02c856706820cc4180801f05fe009c19c80770af615dc29b802f08a204cc0328415017202cc32286430b8e163c2dc81df084224c46b440b98ace0c0417f85370c7e22742f785f303be11bc0ea826504523af2059c059003e009c03b802f05fe159c19884510266019418085770a6e02dc1a183410b3611bc13282891a1900be62d805905fa159c03b830105fe15dc29b80b7016602e41a1834101b60a342cd85f10c0a17cc2f7857b066200bc064810502c23b5c1138b450266141c09287d70fa213143e640c9931a03240558c6f0261036e0ec8059016617b42b3807701720774074855700b202cc2f6856705fa01dc18082ff0aee14dc05b80b903ba036c76b801f004e019420a8331046a125c22b84bb06721c8c0d1857f0c16329407c818f17c610b42228605025a061409b815e82c30c843718dc3168616d45ba415f8ac6057a09bc3e705fa181476b82fb026e28cc3f6827d0a8616b43ac872d1b3e143a09bc0d505fa048c35d87c30f7e015413b8bde825b0bf409b8b5b07f6048c3de40db8166070205cc30105fe170c2e381c0816702dc0d180590ace0bf403b830105fe15dc29b857f0c160d041988031003e009c19c815500ca1054060813303ba07640dc87231a1a05d422b849701b627c4321858f0b720ea421081151ad202e43028135056202cc1e084f30586062a059c889110a223c059876481b70bf402c80b70662159c03b830105fe15dc29b80c103b2009c018801f00ca06e46868175092e062422b83390e4607740998155034615ec305834306820bc406d80df045a17cc2cd818f01f2096c21682630166181438b8b4517c20f4419640db83460bec1a0833106020bfc01783a7131a04542f083ff194a10b40598be10ac60a940c686a10d4e1acc398851307f6209c40b878d1025030623b8234816f01642b3834106020bfc01780b70a96030431b864300ee14dc2c7810306820ce417e84e102d5030603b8c1100b202dc2a5889d01821e9c3c9861d0f6503062b3854b06020bfc29b858f03b607743c740b780b2159c06d80b702c20304164824b00ee2e4c17740b781b60d0c1a0833105fa137c26c81a308ae02dc20383830fda384a05bc0590686036c19884d9092e115c26f81a3003e009c03284150aee02dc17d82ff005e0e8405d82fd0f4629a460f852d162d036e05b80db00b2159c1a0833106020bfc17e857b0aee04cc096807718b614dc0b78ca5031e19240c9844502ee101c1908dc307062f7c0db87ed0ac613143d7419386820bec00f8339005e110c1688c910f8105de17e8ed700b21114302817701be3c241a0802f01fe2d14092877a831f10541a0833905fa10840fc864e82df0bf476b80b706860d0401781030b3617c42f78605025e1e9c0b785090dc505be5f088b7168905ae2108605025e078a096c26700b202dc06d82fd1dae04cc2bb856706020bfc19c82eb00ee316c15782a90a6e10540ec81b90506329412b87230a0e126c24a822902f604b45f1860503ae118c0fb8b5b031e048c3df40db80b20c0417f802b02c20304164824b05de077413282ad0422153c65240b780b2159c0f5830105fe036c05b85c71b2902de05b82fb05fe04cc62d85750c0605ac0b740db816e01642a88247004e080c12e8dc10162036c0b5860281b7016401380b70aa2091c1018dc101b604cc0b7c7af0f0613243d340db882a01642a8856703d60c0417f853703e60d0419c82fd0b163bcc21087b30b5e082c3ce40b780b2154412380b701b6064c10140db80b2159c0f583430662269205bc0590ace07ac18082ff0aa214dc1a183410662007c013833905fa02dc2e88d3505220a1c0df80c10b36036c31e85f10be6019420a860501be04c43cc879d081e1dea05bc56703d60c0417f85510a6e091c1988dff046a15f2059c2fd0a2e1b8a02cc0b700ee0cc410b834300b2137c78185c280b301dc10b80b70c161284059830105fe0bf40b782230ab614cc781849f02aa14dc2bf80590c9a077c2c7818709c608dc11f82210db21a9c7ac8239041e219c15c8616847308fc7ac820f0eb908de4578863101a213c159826b0bd2339c30b405982de088c18080b3093e0d0c00f802706720bf40ed850300b21252110c74d0abd05be05984a1016e01dc10b860b06860c0417f833902de1f743f987f70fe2156c781849f0a6e088432687f503b6132428187df09de3142110c57f0fe2182c2c787e30442191c0ed87eb0fbe0dbc14e4221857a1f7418082fd03be1f940c3823b04d6138c72982dc82df0bec018801f0fba05bc3f987e11da61fd413d822084470bf418084a105f6085c018801f02de127c0598339068602dc769864d03b6140c24a817b090a14e4099872f0445085e05b84a106020bec17f82370aa63c0c03b85370b72324405b84a1046e154c18082fb09ae) (ReplayFast.packedGroup 6 0x3a02061c05716e9027e0dc8ef080af07a40aa8f031b5a28dc02b847d1a9e355c74984a1065e0cd41c1854f1706027c552835516fe2bf40758037035e129c5c081310e8e070c0f5409f896e00647b683970a6e2a945bf8b65094e387468b86730a1a31e44ae8b8680af055451b8dad17063c0c023835505ea006445a81d700ae01ac33686650d3a030c1a6873f0612115c1c98d5116b62a9402a809f15fa00540a58b2b0caa042c12c807d1c41027e45a809f16c9030e45a805700d6199c37986650ce219b432d835505ea2a9402a8e0116fe2d6c57e80e7002a052c2538267037e25f4724867b0186162409341d79b5a22d41aa82f51a0a2d6c01c8e330cca2a9402a8b7f0296129c32a867b0786075a0f5c5eb170d06fe32e835d097a3a5a098c50d037d039e45a805700d61994338866d0d9a196c1aa82f5038207ac08a88bd0a1a04c402a8e01022e052c253897d18fa19ec03e80e7078603fc5954131954e2a3454f8ded0b5607d409841d780fa075a0f5c1151191075e17a86710d5219ec700819f0796045c12781d682eb011c23e81731d2605d40dc82ca83d3055451b816b154a078e38c8b8483af041459541d58e322d820dfc43b1409015e01c803715f1007e00f80568367007c4cb40c7803e031a0c9c01f1b65063e00f85308317007c67e40a3803e028a0c4c01f1c69060e00f8182830b007c6e5417b803e320a0bbc01f069500ce00f803282df12942848039036a38cc68886650cce0fa41af416b9b5a2e0a0b0c5f50889057e747871f10b505561908b6a827f0f84793899c827b11c45c7413b837e3a3209bc01f06a204fc6d9810f0f4904ce0d28d9e82630b84140412598e6362207cc5091be233c44ca40f58de633bc4ca40e190b6169c21d8ea081bb358468540db836a06cc51740d1834a1202060c3d51c4502f60e682451b3d02e60b9801d02a2157429b40b789f60b4a059c1e703d21952055c29f1d85027e57e848116b5026e33e8dd6812315646a1406187063a4a02cc09f0006026a018c05506c2373c0018dba805f0d446d885d51b5d00ae35f80ae804f35fc291401f98b600ac0178027003e0bec0188a5f05f600ac5b580d500c218f44d789b3085a0d04198833901222f5402c842b022e15dc0a087630d26199c738806d174606dc060813280b30bec01580591589024617d802b16d6035403086430c7a10b41a08331067202445868f0d05a2301c22288051676046c3e7409185f600ac5b580d500c2190c31e89af136610b41a183410672024460284450856045c2bb81410ec61a4c2cd83e50d0e093c6858b3a81230d041988f70804f0bec0158bfb05f600ac0178c5b16d6035400f82fd17de10b401880610c160d5424f84a1004e21b4453887b0a7a2bfc1b987410e86328437d838f07ce3a8c22286f908161a5c1d78140804f0bec17e802b135e26cc03082ff0a8e009c09885090266170c0598cd500b217c4326402785f600ac52f8457135e26cc216806106020bfc2478027181202442ce85c70aa61d8c29285b90a363012048c02b05f626bc4d9806106860d0419c80590bea17ac124864c80b30bec17e802b17de01545b580d5085a1aec60340278056018417f85c3016633542f7864c803f0bf400f82ff004e39e4032402f81220ce407a802b00c20d0418082fb05fe26cc5fd85c30b8e04cc5ea80ab005e18dc02c86450b7213842108c05180e10bc2aa888910b21424135813102be200a055c2fb00562fec04882fd0062018430582ff015602dc43688890a7a2bfc3a186fb017221ec1df8e7909c203e405e87730c76090409e80dc817300ac17d8373071e10f45b540b785f600ac5fd80ab012203d403089b30b8600c4305836f10d214f476987eb02aa197a048c33101ea00c401580610c160d0417d82ff07fe034406d86530c9604942b48bfb180a0dbc05b8869111a14f457f87430df6038443a83730722024405c84511006132409940e18056036c030864b05fe0bf41dd83bf0bea08aa06dc02b00c215dc2b3803101a20cc407a802b00c20d0c17f82fd0ec6036c2f885ef077604c4070813309b2125c01582fb05fa2fec5f7836f027621d2068c34106620ffc01582fb10da222406888a881c300ac17d850917f5036e19c80f50ace1d8c01580610c9e02cc06d813103b61c8a06dc02b00c2193c09980e1092e036a070c1db01c104c6015881a824b00ac17d80ab111604945fe40e187f6208c1fd83f1105103461f68c048157229c1b7888a8143048c273403180560bec07a89b3006202ac2ec80a10f4d02ae0158061026e04c43b185b905fe0bec1d383410662007c013840501560192050c0310bb204dc098876301a200ac03085b90afe0bfc17d83a701220f9c00f802700ca03842ba80df02c205ac0508641045a05ec0b788ad107e1fd429f872e82df05bc3d5802b00c2182c3ad874119ca076c3c38cfb0f6505be41e839d0fc105ae015806106020bec17f864d194a0aa40b5827117a905ae01580610c1622b441f886512c221420b0c02b00c20d0c17d833905fa25ec31e849709fa05bc0b0887d116205ac45141618a8a05820b7c02b05f60bf441c8831108205ae18984e917ed058601580610c1605840b582770f2505ae2d886611d99058611882330fc900c609b802b00c20d0c6c2813302620bec19c89b3135e)) (q (ReplayFast.packedGroup 6 0x31e47aa867281fb0c8407e416f86a2321a062c0c50022353c10140d38c161122062c311018902f60f381e48103034c116407186a207aa016c01b0059015e284850b151500461888011064201c402b8ba3010202f40b78ab1177e10f470d899100aa00641aa86650cce19c437286f318f238041148e910386045c5e38221178905be0b78bc100aa02f44aa8f0f0ce6199c5df84bf03d105be05e8ab302de2ad2111c3550cca19ac333835d0e121bcc3b384bd1d4505be25381af06ba349205ec08100320d541888ab100aa02f44c88d05160a00dc6818db90cce045c379823f04522f1a05ecbc1156201544b88d05160902ce6d68b0681071c645e240819b5a2f0a038c08100e2020c0d3805500ae00e46dd823906aa36e408b812300d219943388c79038605bc33586950dca10f403b82f51b5a27b45a68c4b07c202f44be8c5100fa088408280ff0896314c0598267051a08da0b7c03900d2199c379835502de08a4111409387c2024a111c03900d21994372866d0cb601dc17a8f030446052c253897d1c9219ec03e824f078604145a5822116a1088e6268b4f029625f41f082231c9101862d58f5700c2146a11cc039034e067603b805506aa01ac33686650cce27a46d68cff0e4a19c437286f3188a31e47008f0f0452070c08b8c43189208846238ee11d2214242528457085a355c24d8c1b033908de03b8dad008e2f9c78181df05b20b941748227828e03547314223849e36d2059cbe7038217742d389068107020403881a7180a015401c835505ea0c4403586650ce21b9463c8e010386045c061843d1b761de4787811d0e22301c1f080b31812020c258898906da085e3e58500837f037c03240b386aa05bc2868c0b181a024e1b685f5042e13fa041c03900d61994059866d0cb61a7405e814b12fa26fc5a08c1500fa0f84082824f033e0cac25684af1cae3a2c2a183770a32198c041871b0126089a038c081158a01c46d68ade80e32b6c03b803906aa0bd418881b51c66088c33686650cd6199c67f865b0e121bcc0238f03018608a40df8ae315ba17d42538ded0cf6070c1e585eb09fe2a6c19a848f08a6007c6ab80710dc2125c2ce864c844705bc5704095887a29342d382db1b1e18d40a38281017e02542b94081834e0c44061803900d619943388081097603f402a8f0f046e36b411142379b5a02f4605408180720c44061806b0cce1bcc33286710032020411c823718f2070c1a680470e7e0c24781847908d60e4c6a88c1d04760db42fd850284773c3c01c8dbb06aa312c5a5822900ce313c4db85b90bde0cf40a58f62846f00e403586650ce2380408b8f0f0102199c379866d19fe0d54188873f08ae08dc11d823f048231440578c52848308a47708c54847f1cfc023834d06120e4c6a8846b08f2110c2dc85f11eca109417682e70eaa398a11dcc4b1dc2313211cc0390622030c03586670de6199463a866d0d3a00641aa8239069a011c682873f15be25241848a9308ae11e42358229072635345718d51183a02d42dc85ef0b362b746f58a9b04b212040744239807201ac3368cff0e7e2b7c2278ae0810300e403586670de619a433e86650ce219b467f83e706aa0bd460489ad136208a46068ac500aa36ec7878e011676301c08b881d0db62c340408c0a846f27b477089f482af102463f40819cc23b84268858308b6118411b808102ad08de1ba8dd2846b16dc3264231887a2812115c55d074908a62868f4a844f119c0b34223980e2e8c604803906a2064c6dd8b3a84430db42fa872309fe07bc10bc4871a3e10aa108c24f00fa32ea107c4b10bd507e674c8b0680c3115c03041ef86660f746a88d5683db0f142178ea11d2d01fe21e80c2807b00f403f814b04a2196434486dc824b015409241a983ee19ca0c2c11918e105461b6818481eb0db421540c58022030c0a88a77040601141aa801908fa36b46ab832f06660cd44d084a1141e03d43788ea314f603142868a7f0bd627dc2fa857b1df60b4473140f586aa19c47878c7914f2070c53d85eb1df203d20c2c3df097205da0a8c0c302a2283c53b8a7d087a07bc748415182a236b453d415182a20c845324151802211dc0dd814f9122053c0a8879e802b16ac26681788023030c00881f903da0c8400c8a4b1272297c507834d00aa005453c8f0f12aa19cc28686ab14fe011c6ab830908d611e41c98d4d1aa230742f785b90b36093c0a581a91c91005602a834d12720d5417a80471a0a355c1848a1f08f20e4c00a8185144d082e0d4851683ef1a1c35580ee83d712c46c141318882315207ecdad158900460618131141e07b453b81f90022031653c84a703d1004602a8011144e292c06281c306da0f840fb85eb066a17d400c8203008e3c0c391820b09fe07042298d5706120bac00f84971aa207ac326837d02560a8c14780fc83ef0d5453f81a9094e07da105c1df09fe0bb4173848f08a6007c11640f581d229fc28680f484070c8452f41f9941e07b4525867914f907de28685a305163a8a062c0c518f107b60988a7a81eb03d475141eb88d600640bd836d097234840488dc883d30d5417a83c51c0e3c3a0f2c1e5033d04c6190813083af0a340ef40238036008a0aac321180904c66d68a5e824f36b460240e781ce0764075c68d11d9039e6ab8e9309360cbc1cb839f0912) (q (ReplayFast.packedGroup 6 0x6e01e836d00222f8400181bb1b1612c423b89651d1a0d4406e8b6917fa053c0188665167219c400d40dd9c8e199425086710bae079201ec01117c2000c6c5814f0cca19c401e409393160fd2001c01114de000c0de8d6500220c4404980dd0cca19c437281250962348c0de8d6506c201547008c79022e070c4c4803d06da0f8410b403d80aa0044188803c81bb05547238ba0819f19947a740938962000c69181bd1aca0044188812500ee0044258836100aa2edc01c80690cca19c43728e0118f2024c08b81c306da24f44c48501090e0c541d68423068e0ccc1ee815081273804110801101fa2dea001c0030125006e7008c79022e0372001c01115a6006c0018011096203bc1a7847501ca064c792859d0022033c03640ef803600445f0800300aa0d845db8039036239c46dc80ef0cca045c3388c7901bb070c06e40ef802204dc332867103d103761b683e11c121d4c36840cf8cd61c246188011185e03e43a2401b8022006c537404b887205b200dc01115a6000c2588351009611d407283db06160c1c00d83fd1bed012e02a800300ce12c41a883db02ee0d4c0c4801117c2012c0d88bbb17422d64040c03b18ed012e02a8351000612c4033818900220c4401086650ce200f60f38b771b7a1812010c4bb03d6012c09b4003833a00445f08021000629c451a8251141a0d8402a80dc8007000c1b680210022044c0408f2517c212ec2718aaf00da00e40bf866d0cca070c32d803c810300447928011004e2dda001c02100222f84067801117c23c940b98011000630e40188b7a807b38241308c7504a23b2407788d9057e144439388bf0d6205f40e74021821e00f40088be1004229245068251034a28d408c81a90a45008602584b106a20624010801106223c9409b86650102049209bce6b00de00e45d0408189620db445d80770101043e2588351007a06241ea801117c212ec271810f026e088c28887890e561a8c3be818d03ea057450e8afb1b762a420f5ce6b00de3cf401c8037016505ce5518aaf15ae00e47338712807b00f40088be1009605cc067ca73141a28d4067871282e700445f08f2502e62a8c56b8203158505ce0088003177605cc5bd403d80222f840f5801117c20bd402a803d00aa004417a8f2500062eec7b38b1e824b3b5c5614003824a1d440018d7a83d728347928a0d15ae2a441e881ea807b29245398a1d07a200f20a8c15119aa35ba111c351041215742e784068443048c26542039c8e337438941eb84a239b2040c6711c02045c63c81c300aa0d8437284b106da14047048487091e17fc18a8737075a02020f4c0550022079c5bb80f71861079e5b48dbd17fd06760088b4482e700e46dd415580723d3a0a7c1ab00d903f602a80111b7a148c5a340dd8232037207cc383060d033e34586750a4503160338087006502a603383e302ed024e5378011818a004405480cf01263db407c896b01d103e6049801108fa355c19a83110186033c7b68d4f015203141aa86650cce19c4379822901d2018456d8c4918f23c3c38c81c3188617ac62340938622030c07c80cf018a02a4190809301fa03a40db896b004e199477e8b3a81270314054832106aa03f402a814f02aa00c40d7806d0ef2199411185090ce21b9463c8e010386045c6068c071816024c59d414f81f202a419084bb0c16143422088cb0896177449241278b8214dc1168257055903e606280a906420d5407c8ac5002206e406280a9064230340d784a71de2070c0a740f99ee608a2067c01101520314188812702e6033c6a780eb0346030c07c803701d201840ce40f99a9e03a40308b22819f0c44061817300aa0314054832106aa079c01b8d0312e236e433381170de608a40678c07181a1b6c07ac7191815033e1aa80c50152079c0b98055006e36e408b8dbb12e2049c1908311022a2f546038c0516760f844ce8cab01f2033c3a980f51815079e1908b0c82e70c440618011024e03f46a780a9018a2b6c0308abe829f03141aa874718f2001464241278622030c008814f037211f43468d1b01aa00740f9804502e605247598d7d09523a4c2ae83831342049c03b80a9018a0d540d78c7d00da009c127866d0cca19a4333865b0ce219f43798df91c02016411481c3022e3bc476c8af6829f049c00881b9018a02a41908355035e01b433286670ce21bcc63c822903863bc46064127802206e40548045018a0d5407e847d1d261a340b9801d0706346c0a481f301aa06bc036866d0cd2199c32d867d0de637e402c8229152903f61908ac480c325ac3358709036e10f403040a981fa053c0088127015203147b68adf01d6068c715806c81d711f4075414f824e02a40628adf164e38ac6814127802206ec05484e3062211dc0a740a98152314409380111a9e03f2093c3110186049c07e8011003202a4062847d096e3db46ab89a11d262f9c197833515be31141c18cdf035601546f1806d189619942fd867103cb389428141278622030c07e80a9002203141aa847d1aae1284749832f066611341c18adf164e311402a8de3006e312c6dc81171b9103f60548321181102a60088d810022009400881bb0622030c07e832103ca11dc0f889371e26389c6be868d024e004402280c5062200c43888065015237da0f2c0c501fa0c8400881bb03e224dc66681df0386) (ReplayFast.packedGroup 6 0x29d41e2817e82f7040401a800317fa0f1460185e508720d8c5618123039a1c52080c03516ed012e2c88908806b065c0808191006a182c001804b0bca11240bd4193940e367c521417b886a182c0bd404b86ae10d451f8a1706e2255409186f30df2000436f86970326012c52c4193927e0bcc0de8d2303ca0544251810b0325065e00180350322299c08085e506ae10d43058a091462048c0cb8a5305b6053c0df86eb1c1e23c20dfc8f7012a247a0cbcd230946073433b88c48327288c6b88a2a832300d43058003088e040421a860b032217940bd4191947e0d5c21a83710de219c43798d2b110e2a1450b819102ae048c6f981bd032e2412080c035000604020c8ca851a5a2962080c50b14f900d601a8101032606442f2835106ae10d4305800306e21bcc3338e6b034606fa0c8c0350202064c2f2835106ae10d4305800303ce06441b886f30de21be433386ed0d2e340c0f48abb151e012c08b881d033907a62f2860b1ca203e459a8b091b220b3c7a1419186ae000c5b183710de6199c7388b57037606ac0c841e78bca0d4421a860b000606f40dfc5911e85064e21a8003037e064a0f2cd370f6226a20c9c35716e62b2c0c98370823711242e941018202142c01a8003170a046c57080e9033323fc07c411b85e6142c1a880190c16000c2ea81bd1a4634dc41a834909463c0c0c782130216391c3328ced169d040628580350032182c0018b73159604045ed80f90d26199c73880251755040600189c106a217540de813b1a4634dc0a88bab096a33540d38b1504261cec0858b40806b10d43058003088e00d42f2850b124e053c3038d770dd618046678eab086a142c48a892504da179449382d511e6164c2b48019126e040408d8221007600ac6648a9e820314ac28e821502023b646b48087037a081c0cc41e1807628120dfc03b06ae10d450241938246018a01ac003006a064c723866b0d2a1c240df81e115d203e45f641e19a5a03a20dfcb8d1a5a2d9a0c9cb7315962f6c60980f90e0e34b201ac003006a06f4371803b188e2b840c98b84806b2dcc5658c13002206f45fb8193000200d423f80d5129d064e32e80a90b3a20d20c8c591121505ee0a7892705b2333c722817a829f249c3758916819f25bc067410f829e18b430d88ea807b043c64b806702ed000e01e84b100060d444b2418d87be07ba0a8c76902a106261b4819282e718a40b940918ada024209cc4eb1ec900fe01f813882a304340f04075847a0642001c003007a11dc0dd893703e235d414a815100ea00f423b81bb126e35d431d81db1c11000e01e80030312063423b89a1126e06ec0f285cb0d1a01140ef81f1094215ec12e81bf1df5079601e8477037612840e9cd950039073e08987c6831b00644e240a7805a029c1154189807a062403b836b091a26f42c584b1117611dc22a818d0bea12646ca854b1cea0c7c29b418d86d612c42468895137a11dc6cb89811d69062649b803c826f04dc0c4818d1e622dea0d4c22115322a8a0cec11b158e2dbc08c8b3c82370884550811b152d06662df8257054d064e1dc8e82826f04dc2198b7c831b10e42188b78831311042388435171106161d6832882c3194c0b0864c82ff00ec745417b87b205ec494862f123505ee31486270c4224620b9c60f0c4e24720b6c02d020905962b68d2e82bb08d46c3864c82ab326c07f415183a638242fb8cb0829f237c30a88e2827b235c463826b11b502ee05d813d122609d448d413d84f609e448740bb91fa241c13b89008093021c02481fd017504de4a1813c824b0ab41558243194d043e2cc825e81fb169c6c782db022e3d8413f40f98246012a077c43d146d039601b8b0281bb10f456d403d9c7e00f2062c043018902a603486ff0cc9026e0218453018901061a780a91aad00f6020803c812b26d43c8407182461f3a020c003175e000c25884e3008236b46918acd01ca0d6c0de80c30976307c21e8a69007201a4332866b0ce231d438480ed00e2112c4638bef01261c440838b1680e329a401c80690cca19c41ad8c7501da19b432d843d0a4e099c3058ef10386143c3938d5f1be6052c36284af024209540cc404180062b3400180dd018636b45ef809500e20d445f780410136064c53480690cda19940778b4281373c8c53480690cd630846138695024605b2038c35100e2172422b89a706b62fbc0208dc301e201a433686650cd6272c610869d0ce21a540918165023a37cc4e184370285025600180dd1b5a030c5ef84b1183e10f404a80f90896026c47c88c7022605ec5348c2700da169c16d866d120e1b3426a8e77120503e621e835b0976138c30580f903862fbc02089c7139629a40a587470ef201b4195850f0cda395c394865b07120e141294095800603746d680c300062f7c60f81d901f2026c1b68e090bc629a4613806d0cda19ac36687030d2a1c2404a40f986b612ec271860b041e2fbc02089c713963084534865d01ee1de438685430b4231ec2878385095a1b9a04dc09b184229a46ac8c268137296c5f98bf90072026a049c38b012621aa077c65b18ea0612072c1a714d1037606e8a4703562e6206ec1a71e6d026e2d3865c807b000c60c403183ea39c40c0809b0cd1006e12c82a8800700445378003003607c423b8f1f1b2a1dfa00dc00300220c4400d8d8b0249)))) (q (q (ReplayFast.packedGroup 6 0x29e1ac84a50a120da468c848701de3a4437b872509ea13dc160840b02be1bcc67784d10ac21d84363851708ae3a4c1c185ab0b3e16742f186ab1a56016c18c8e1f04aa029c0c9845303fa0314226898f0405023e153808f055d080e50c8d9f14a107f65008d9f1449029e6ab83371d26016c1b48319076a011c05380330292067a077c0ef14ed07de02388d100d9037606e8aa483df113424e41018202301a0f6c5d5106a0c620f5c003188d07a60018c2482df11441bc816e83cf118c06841e584a204640fb86731c2a002c0048cb5033d055e21e815683b716ac665851a837f125c0ae41b1800629f20d5c1a7029635cc73541a983863a1a0cec4c10611066e66b8a5683333d042558eda83230f541da841b0316173c1ff417f88861b8410f410f8ada043a0becaef0a162bc20bdcd75062e16320bcc66d0cb62f0c628813315bd05ce4d08d550935033e0678a7881f303e462541438b52050a0acc67102b1058e4b9800c82b3048c0ac800c82b700e410d40a989561cca031c359024602a40318007800e028474b415989e237ca01ec25f0b2e00f20abce911a763d5a009ca4b0026289a02ec7191599005e00b836b062e017200bc36d1aba123418b83b5002e13f42fd8d5109350176767805c812b06dc04a414f8006308a009c3cb09563d6c0d2865b00261b02006c3c50019050e2cf8ead05f20bdc365413b8006302a024c1ff0091026e1b48d1900b6026a052c05b1a323ba405280ca82270d5c089413788fa10a42508d950d020dfa09ac011159904be0088c1e82370044612411386b63c6a042c1090109038621b83570ef228140f684c301c1043e2b5831c820310dc5b54071886e01c2042c30f1296021409a40fd8ca60b2432540f9886e2e0a070c00702ad034e0088a68819f10dc51b405d802e017205bc653016e1942065c32f0dad02fe6bb82a8812b3a6c0bc408792a601d464c8ac11dd20cbc24b8d5680eb011c36b830d065e125c68c406581960192025c5f30ca100d66d680208057000c5c24021804230c4010804b000600d403a860b02362f9401580bf189900ae16d844114c63054057802b0df200dc34b8b111d2a050a03ac02100062e04220807517ca0b6c0438095017f01bc53c409595122d4c723866b0d2a050c08c8aec810f0b6c2208c15015e1be434b819d028501d60018021006a2e040de8075189a142c1ac8441015e07843788a29142619c408c88c480eb298c4dc8c1502a22c4401b802a806b182c2238137004200d4025807517fe30e4539803b1c8e19b433586cd0d2a1c2404a8be50b4e248c745838b07862c7c04381ab01f902560de8093012a2c7a049ce471912024a04ac1bd020e3c4c6d288c680eb012c01a860b088e04dc0108003189a142c03a8be505b6245c0a78095150224ec2d388dd124a0454290850b11ba179c16d89170c16004405780e10df2076c1e1869711f624346158d8f028e05f410c822f017e0ef41d58920812b07740d5890480eb000c010860b026e111c01a804b189a142c1ac8075012a2a0446e850b037a24140838a211f0e23ec527815b015e33cc39c40958042182c09b8447006a012c0018c4d06b2142c037807594c6303c7b58b11020e2372025c021170100d63058447026e0084001803500962f9408982db11ba236c375810f11c6092c17782c5119a13bc626404b8006008401a860b088e04dc0de804b17fe30fc61c8a7305e6336401d80950dd6034c03a88e3019e2422069c1bd120a2374149891111f63e1c0ac8bba812b000c61f81bd012a04ec06986291d15034e0de88db1202033e7c38da4812b01d448b86131d1501d630784e509da34a2025cc4d0a16012c0378a81145214d4509406f807600aa025c50b181e2cf429a8ac6806b182c09b8a3b17222dec5b7803b0a160d645024021806a0404067802101a6000c07c8be102e6179416d84390c16012c0d181bb012a01bc5068899149101be1b182f301e200ec0cc806f12822abc33686650cd2052c255869d0cb602b433e819b0e7a19ec0e3824f079a3644548818103ea119422e830302c6016428c86a700e902560d4812f02f61bac477404b800603e45f081730bca0b6c1a884390c161644025891d02f605fc04a8a0c82ff10e40cc81b111c62abc084827282f706a409788f482e729d40cc8ad881f3182c001843901f2179422483510c1606f42c885d51a8e34dc09d83ff125a15643108173188224aa07ccd3708ae06f42ea8d470006278c53a815100762c8422485d506a2000c2e983ff16920e0c6f586850609008601a81010c1610e40678003180617940bd8be114ba2b0c07c86930cce00945d081b1004105ee0018c0306c626ac0de815116163cd408d8b38812b048c04a88f4819f05ec0808035019e2f84617817f05e6169c382417f8872000c61d8a75078a169c0bf40cf8c16111c0808439006a000c0de80cf0276179461d8c0314ea179421c88dd15b20f142d9896d1692041c590413b8c16053c49382d91d56077a067c17b020200d40018191037e10e41b182f30956033c5388a0d078a048c20b40cf85e600ec09d81e515aa033c55741e586c6048c0e6807b0ce6199c723413b83ca2b5409d859d0e0907961b18123039a36dc03d41bf8006064421c8c3b14ea0f1456c819786ca048c5928e46832310e42f2860f1876) (q (ReplayFast.packedGroup 6 0x19c437b87250de634ac0088a6d094a3d5c0e688c509ee13e452a8117090e178c7b681ef085500761ac843d06e21bcc35580110066282c00e8a4680673c5c3bc401d839a02a46f68a6c802b007408980150066012c02b8b8b154e2e346c0805280af36b40258033003a005462e8ae718ae048c46782bb1791012e53b8033803a00540478033009636b45ca404b9b5a016c5778c5f0e1a0e0c36b832f030a0c62019cdad0066023c00e8113002a2aa44678056806736b4047843d003a044c00a805b119e346c06a803315d62adc01c806904621974335817d0b3a1a5438481471ada0b641c18075088a194a019c01d00b6346c07980d5119e10f40478113002a0064087804700c61cdc06f8445010e0294248808d0a1600cc0258c6112ea2d52025c22d08f211ac37080fd016e012c0ef80ab19be35442ef82a31edd00ce08988cf011a016c39b810f1a36037c0528491045a00cc079408d9d4608c4378803902b22f32019c067092e011c04a84530dc200cc025808d1aa1018e00a801d0226023c46780a30a16016c68d810f008e1114043849f092202cc031833f014d02ce079847918ca0e940658ac080c7006402d810f0632018c1db8c610dc235e407140a78032025422980c71eee06ca051c43d046200e40fc408f94fa00540478dad1479023e00e8cd1002a36b402d8a87142a056409186911a36010606a8140803b36b400a8c51003a0102029c0a916b901060208a77002a0d646d68bc901522b9a020c041003b00740d1801500a601b4336865b00b637046c0817515be05242558d3080a7360453d40418082014a02bc0a916bd014e00a816a8083016c1b48d1906b2010402980571a360c641da8019021e11d423c8d51092e0da468c849100b60c641dc80150032043c04780958a160d640be80a917a1015e6ab83371d26016c1b483191a32128468d844d08a6028a029c43d002a0dc47b582310de600e4695805308ea02cc04d8ab70a6a2cca029cd571d260d3c1c18b071c3e026c599404181de0da400a80190082016c1b48d19002a014c68d8319076a0ee400c810f08ea11e42488d51092e015c047c6e10be202e432680e30b76279c04d8be703823b0c0e7405386d23464229805b063200646ab8e93066e0d3c02b80b91a36028c35b404186b23464243805b021e0dc437986f71a561c94029820d0c1201041c18e1f02ae3862029ca150956029a00ac08f002a014c04a88cf1795025600a808f00a631645c68ae9024610dc4fc8a8513de044c02d8e33036a199433586710d2a04746de8df30016346c06a80f3028a115c4e18c6c80a70054047805b012a3704079845700a6031438c8aa6818b142425280c5035e364a062c71915c9014e2848052812b025400a808f00b6346c07984571efe037204ac509002a023c029ca81147228440918a83191900560478015119e27bc089805b00a603145558b9112fe2d8421783c51c66025433287511a3603cc22b8e330cda196c67f8665036a129c0a586ad1c92380c26981c90285031602d8d1b01aa03cc22b843d13de044c0d7806d02be146c33686650cd612f432d86710d2a05040a380c50246047c4a88ab919ea270c6f640c593de2bb44ff8bcf023a33d44e186ac80a7031451f4015811e233c00a80fb097622d402940fb8a12036e0d7815e818b10f4089805b1a362a2450b80d50246050434986910d2a34ac0b186f4802b023c00a850900b6346c51d8cd1140628b407983c51d2e115c37986f10a2e33bc3388f7d0346036c7738e691e02290200ac08f0226142475186f70e4a1bcc6778d2b087a142425d805b1a3603140d180f308ae3b9c00a8eb112ae3bc40e188e7090e27ea079c05b1185031628b8457010e1282047c08f188e03140478b85003a068c07d806d0cd61c2421e842907063d5c07940c5811e2e1400c808f01f606bc036815f018a19ac34a843d06d23464229805b06320ed41dc84bb021e063468d80d50282051c08b82d9022223940c980751c62028a0c9c4a108ae354428d85fd0b3a109c326844a8223016c68d83691a32114c18c83b90032011c14d811101c600cc05c844b0f350316286801909760da468c845300b6031418c83b91a36038c05c8c5482bf01b433386f3087a0dc4191832503ed03ee0478a7c81730da468c848b0922016c18c83b50772043c790857b132612840e08d510b8e17c44c7408f8172023c07d81a3036a007406e40fb80a602e2079c01d037203a206ec719156502e6047850906b212941b48d19090e03bc50880b19d221bdc39280a7839a13da047c0a7011e12ec02981a3003a22d2029c0b100a63a42058c71901b9029e284808f06b206bc3bc408f8976029c0d1801d072a029c0d1808f003b016c00c8dc108fa016c1b48319076a043c0238e93017200740588c94811f029c0d18359094a14241b48d19090e03bc74886f70e4a13d42f184f70df21a5c3798cef00b60c641da84bb008e114c0af806707c2031404780331d62112c773842708ae045c07980fb1d26363c7448065055a255a0afc4a506b23a443788157032a318a0abc1cd1401023e1b48d1908a6029c0d18487094a14241ac80ef1d221bdc39284f703861bcc6778d2b00b60c641da83b90976011c03380c50066023c7498457002a3bc44ab408f834612ec1c18e8900ca055c4ab82eb011d) (ReplayFast.packedGroup 6 0x2e1203fce3f03a900ce1148e330cda196c34e8cff0cca06d43f6803b05e6129c0d581c51c06134c1f580328083007c01e80411c7e013c71986670de60194748806380020402027c0011745010600f805b00ee00f41ad800106d2059402080611c7e2b0418d83b909222e8c6058039094a142468887790a4e1674602844102fe3032025ce3f01e9010600088b2803f021c01e801f009601fc00880c31cd619ac34a860500c6048c07b804f0082370203fc1af0079007e043803d009600440d78e6b01860d6c33386f3045219ac384803b00ee273468487b9094e1d1c37181c318d2027c24780e903ca2d0c046801f00fe076a046c6db018204ac09489d10dc239ba043c03d00220d6c0618f17009639ac33386f304522ebc735866907663814231866d0cb61a7467f866f00760d6c25386ef09a606ac1f581c5006500f651b803d141e021c03ac07501a5021e091843715063a4203ace3f14f900f601e8a7880930f84024403d805200f40778dc3141e0da471f835b1a3229f424384a50a1202c2024c107009101ae0008ac4807b00f471f80d280cb0004605406180022daa025c01100022fba01ec03d009606e4022801901a6016c1b48165129e2b0468c83b50772124424585c100ba038c116810d03fe0b94157405d85d23c84775404b94fa00f400c80d300b60da456081651a320ed41dc8491091617040bf80291496118c51b8a7f0882082a01eca7d01a6016c1b48165003214245608d19077212440748a0f035a073401e871d0336134453f859d02fd00f633886a91d7239a2018c2250f5100a60008a5e803f0c8460f4007837200a2000c0011c7e001a00ac10b1b41001e0088001029e000471f8135000e007c0dc8015094e06bc036866d0cb604dc23e8ef10352224200fc0011c7e005401880010006004478b80c302be1434613803101860054000800300223c5c036815f0cda196c332866b0e12058c78184a7017a0d6c3388c7501da047434a869d00fe0f9c003826700ee011c175801f08ae146c2ce81610af6125c7658e6301aa051c01e8ded19ea070c4e18c6913a900f67818b2f1762019c01e401f9d260e0c1f783f50792131400f8039029637b467a8c7d02ce07240e282331c5a095200fcf03165e007c5d8403d800217d4023807702c2350424b8c691d96074477d8e6302a6031a00fc0471aae128424d83350af6114c2f5801f1df500c60008e3f00620054008835b000e129c0d78d4f1eda04dc58c809f006e3bb2018c0011c7e004460f80150002000c0088f1706b600c428684a71a0a1cfc02e845700d61d1c33681c519fe1a7432d84d3175e00ce0a58cf51c92059c1198757129900c625380111a2a133c22b873f183d00a602d875f019a0dac68c8493021e0d3468284830dae038c4db802903f5006e12d859a800f000471f8006802f016c3af80cd06d63464249810f069a341419d873f09061b5c0718091136e326410a8ce9097217ec01e842707ee166a003c015002e004400380311579001e00b80150002001c00d813708fa03ac21480c31aae07641c183350e1a17ac5f2401b802a00c400b4007802a0d6c008801700ee00040018047035e070400d8033133e2e640038169007219ac25380c300fe1d1c34a804b1dbd00ce00a803180c2030a00dc35b000600cc0614017825e00445668d4f06b60d3400a80c3002201dc0008003008e06bc0e0873f1a0a0c2422b808700ba0e641c9806b0cda19ac333846b1e061a7434a86f30a6e08a400b806317be006c5da80d11635006e2dc8074802f000c26080b50ff220240b48bb503ea2c6a00ac00100ee005c06940019b5a00046a7801515c202340008047069a0054018801106120e4c1c18d051aae01dc1ad808f00b6254c087806501aa35446288b85178a2ca471980390cd2199c33e86f31b7e08a45a7801b18a9023e00a8c24811b005453e40318002353c00a8001069a355c682845714fa03a40238001069a0c241c180151652005401b8031178900560088014810f368c10483991ce5018e21b8c20802b36b400a405d8072039200ac0151846005402e8a6880af042c0924015800200541ac8d4f00ae2aa45af80a91479015e1a68d4f1aae115c02b8f7f0e322a7202bc509094a353c1a68d5708ae280c51683811a9e0e5200ac01500ae14240008d4f00ee02540318b9d17ce05e40364075809602ec1fc88c080c70d346ab86d70726016c0878d510b72011c6a7806508d60e641758139010e17344c783f9017d006e2dc82eb0216006a02bc0011a9e0d6400a805715be02a45e14057869a355c22b8d051efe3404582401592a600046a7833b1a0a01dc53d8015085a1104067818914fe02e40714015869a353c6ab84571b8e145a000c015000204ba029c0a9175d00066d68000803b0d640544001802a0004061400794aa38cc5cc40018002005408d4001802a0004008801d18522b4453681590cca1bc40038068803b142400e8011159e0384505401d887a3a44378801102b21c645354001800214242858359002a00445368ad1003a30b2025c2d905ce0bb4113401d895607340548bb308fa10a424d801d01d6068c72d401d9eda027c28f818680030054008801d00022b4406d8a0a80030d6421e83710de219c4025823100021aba025c47d1aae0ccc197842907060d6421e83710de2))) (q (ReplayFast.packedGroup 6 0x940148001003200cc5588ae3034e02bc6618e6a80430084009402980022a92010c0011da900760008a0e802701ac000c01d0052008401d8001003e11dc0098045000606ec012893703e21a346be806500ba1674713894f12f2311c42585cb1d1637dc1e58b4e8053004c015801e8043007c009805e803b007c0018a7d0027004c0008045003e000c0dd802508ee24dc0f88d750d1a26847598d7d1c4e12846e089790af62204640884b1e3e077c0748031030636344b38d0f0279004e0308a370002007c0dd84770efe3e540e98f1f16c9004622b8ec68003004c008803d009e0d6c00f80030976000400e843d009600ec723805d0cca19c463a80ed169e00a40108c4d0a1e048c1e2865d0e4e37cc32b81968053391c334867d003e000c01d8bc5087a0f9c00083e101360e8c5948093071606f45f4811500810076009801f000600444f7803d009e12ec000804b005200740108c4d0a1e2f144f985b302461cac5a781a71cd603dc33286711be607240288043005e24cc16640438022013c00f800300e203645944029802207ac00f401d802600441ad801f0032000c1a883d50dc627d45e2807300b60da40bb8ac10636128c25981a702960ee41da84910d5a062c735818f0386173c33684a102f6196c2bc854f033e08b467b8191049e10640ee82d68027007c0d8801180260d6c0548049007a0bcc0088043009e2f040508bbe8023004c1ad80a9007a004c00e8f030a16004400f8019175e2f1c02d836915820c6c1dc83b5091612447ca8edd0dc2016407481a30bf206fc742401d8026007400980010086007c01e850b009e00441ad8019174a2e7c5d6898500b60da4560831b07720ed4245849109561b8402c88d50bf22cb40ae809b092e251478f81988027010c01e804f00520bcc0098a79014229da009c01f0086034c02d803d0a160d6c00c836902ca2b0418d83b9076a122c53f84910dc201642fc815d092e15dc78f81731b4e16dc1ef859b04b629dc00980e88087015c1ad80a9007a142c03a80570086014c02d810f003e0d4400c8bc1178e16cc7ca8edd166203a40d1807e8087015c03a835b00c602a4021407f82de07b2021c05700ea013c0088001174e2e7c091805b118a19cc33a86670d2a340c58080431d5d015e01e850b14fe292c027807500520bcc00f835b0b923c0c25581cd029629e409188c50faa19cc0d181a50d561b0c7b480e903420f440a8824f00ae289a03ac075007a142c1ad801900a6016c054810f00662f1a03ac03d0a1600a46e1805b06d2059400c803314fd019600f80031a39017e001806480bb00440f4801e807b012c02e803b06b6013c118803d003e000c623805d007a012c027801f0032000c02f86e313ea016c0ad8437026200cc626405f803e000c5e2405d80ea00f61ad805d0152017401e801f009e0d6c00080ef06e21bcc37b86f10d561c9433880d300b612ac0e6814b026623140d084f709f2046409181210b0e095424386c706361d841b480210f290176027803d14960d6c025803b04622efa01ec03d06b602a4025803d0076013c1ad805d00be28142208bc680bf078400f85c900b6006421684370ee200cc5e0405d807a014e008835b00a500f600f804f00220d6c525803d06e21bcc37b86ab0e4a29a425581cd1abe04cc27b81a314ae121c2ea88351a3100f600c80cf117224e401e8a688097012c024c0490051016602d801f00320da4560831b07720ed424586e1045a15ec25080c902b9013e51b804f16b6007c00187bb1709013e51b835b003e000c0008b7301522d5a025c0010276007a024c35b0152013a01ec05b0065007e00f8adf06b600f402580590076017402282f3003e00640008d4913da016c4a78e3f01aa31447ca8edd039a12ac5f381a300be2c9c4c381ff0e6e037c23d846d12b601fc622823111aa02845a68049189501fe0ff8089021a049a02fc01f007a00046a48e3f18a2016c4f6835b0076006468186650cd219ac03786710cfa1a54629807900be0024019874f013101760258011003e308c02e8bc280bf007c07c812d0281016600f8b82801f07d401d8059012e0c0c007818080bb2b7c1ad8e3f01523142025c01f14f501060fa809d11a601f41008209020608544bb403d803e0004604403386d20c6c2e28318803f00f40208033003200ec179801f0096011476a894f00b6043c71f8ae106b2129428481af1d5208c4688866d0cca199c56d859d19fe39843798ee107863a440578c8d08ae10b45718add031205fc248849a809700f4019801f009638fc55882e315c1012e019801f1dad010600f8aa4806701ac00fc033003e016c03b803d06b60104179803b021e370471f804b1a0e037c0f187b9094e06bc75487470cca19ac33381c30cf61c24379805f078608a41168c55013e03a40f28b4f12960424623843d03b5012e00f8e3f0066016c01e80411b820354025805d0f7201c662680711651017603b804b1c7e016c6e0810f06b60bcc205836915820c6c06683b5090e122c071805d049a03a425081b712d6115c23d866d0cca25a43f685370cb631d44f789f316520e1c1c6838b0afe08740a683d31c05012e71f87b91709010600f803d0002012a019c03d008201fc041835b08c638cc33386f30065020e00f803d1c7e020a03fc01f007a010471f807f05c6) (q (ReplayFast.packedGroup 5 0xbc00287bb1f2a00d400e8f1301d1000600680311a061994338800100560d9c0058019039a010c76e8079003a068c00480068017004c00680311a061994338866d0cb6000401583671f2a073425580e900f201ec005811702320684020824f002900366d68035000200140154003805600060008002800f391c334867d006e0e2c435801101390006000800f1c7e06bc00e801f002601541b082f5007238cc013866d0cca010432d86711b8a0082000c00f035e01dc7818001000e011400984a7003206bc0368665001a00cc03b8f03002e0002003c01300ee3c0c000804d069a001c00f8055004e0104033819d07b6004c000803312e200bc1cd80848043052c701865504223922001c0030069000671f801f0052004c018800f0076000c01a8dbb00820f8402a8361004a008400084e3005a00640348db90cda19ac0d7811719fe1b3438489e11e0a093c0748f2b004500b6000899b103900a6009801f00aa0d8401880330102003a011c5ab094e2654269803d08b2117c181872b07e60f1c1e486ce8003000c018802f001e38fc0118035002601dc68186650cd219ac3388c750cfa1c2478180190002007c435803f0f6e37d463c8e0108ae010400e80290386045c25084b7013e15dc12e8115005a0552011c00f007638fc01a801f06c2015400989711a0636ec019866d0cca36e402083d519fe1a743668671022e31e436d81c30052004c17984a7035e008c0748eef0b4a3cac0f381f309a6093c00e845702d9008e024807d0116008c4be8f2d1dd6007200bc36d008e10a40c6847d026e355c25085f5066a11342bd89f708562634731400792a6001c00b404981fe041409f81d6808b3db423e80e7026d00160e68205035e00143c0806c80870d9c054403f871600fa000c00113f901060008b44807b00042894035800230ca019c001186100c60008bfa805f000458e402b800230d2014c001186d009600089da804300044ef401f8002306200ec001176d006e0008ad280330004617401380022dda007ca6f0003003c000801f00062b82007c019003a0004007801305e62b6c6758f7a801f006400e80130816007c01a80290b6a03c4179802506b20004558894715c62a6c0d384ab1cd606ac33686650cd2070c0e581c70d3a196c056867b0cfa3d141e6824f1b222a4c00780e9037a3bc2007c00f01a2035c06c846502e100660008add0042016c00f801d00263c0c015802905e60d64000801906d22b6c18c831b1c8e12ac1dc83b509161244332806f0a5219ec5718a9b0786016437085f90256057421385770c86369c00d85368057000456e802100b6007c00e80131e06) (ReplayFast.packedGroup 0 0xd800f000600040188367039a12ac00280351b021ab400e40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22172 : (runProg 6 (evenMask 217) (s22172,get4 s22172 0) p22172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h24 h36 h38 h44 h68 h72 h85 h88 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u80 := (R u88 (R u72 (R u68 Z396 68) 72) 88)
  have u104 := (R u88 (R u72 (R u68 Z398 68) 72) 88)
  have u84 := (R u116 (R u88 (R u68 Z1034 68) 88) 116)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4336,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1354,(R (R Z6885 u70 70) u71 71),Z1354,Z1354⟩,⟨Z2377,(R Z7745 u104 104),Z2377,Z2377⟩,Z3258⟩,⟨⟨(R u1 Z415 1),Z4650,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1526 u14 14),(R Z7022 u70 70),(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z2586,Z3432⟩,⟨⟨Z668,Z5457,Z668,Z668⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7205,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2855 u120 120),Z3722⟩,⟨⟨(R u27 Z945 27),Z6358,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2112,(R (R (R Z7469 u44 44) u80 80) u108 108),Z2112,Z2112⟩,(R u57 Z3106 57),(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4404,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1385 91),(R Z6912 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,(R (R Z7777 u44 44) u108 108),Z2429,Z2429⟩,Z3275⟩,⟨⟨Z488,(R Z4696 u120 120),Z488,Z488⟩,⟨Z1545,(R (R Z7072 u71 71) u80 80),Z1545,Z1545⟩,(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120),Z3509⟩,⟨⟨Z732,(R Z5819 u120 120),Z732,Z732⟩,⟨(R u36 Z1819 36),(R Z7270 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2933 121),Z3816⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6505 u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2164 u108 108),(R Z7523 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3168,(R Z4168 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4468,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1404 27),(R (R Z6945 u70 70) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R Z7811 u104 104),Z2455,Z2455⟩,Z3300⟩,⟨⟨(R u27 Z522 27),(R Z5089 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1571 27),(R Z7127 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2758,Z3575⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z6139 u71 71) u104 104),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u101 Z1898 101),Z7360,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57),Z3858⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z6564,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2222,(R (R Z7547 u44 44) u108 108),Z2222,Z2222⟩,Z3194,Z4206⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R Z4540 u120 120),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1496,(R Z6995 u70 70),Z1496,Z1496⟩,⟨Z2559,Z7847,Z2559,Z2559⟩,Z3339⟩,⟨⟨(R u68 Z605 68),(R Z5176 u14 14),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1631 u24 24),(R (R (R Z7156 u44 44) u71 71) u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2805 u120 120),Z3635⟩,⟨⟨Z901,Z6238,Z901,Z901⟩,⟨(R u37 Z1971 37),(R Z7409 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3012 27) 57),Z3882⟩,⟨⟨Z1254,(R Z6605 u104 104),Z1254,Z1254⟩,⟨(R u101 Z2317 101),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3210,(R Z4264 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4354 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1358,(R (R Z6891 u70 70) u71 71),Z1358,Z1358⟩,⟨Z2381,(R (R Z7751 u44 44) u108 108),Z2381,Z2381⟩,Z3263⟩,⟨⟨(R u65 Z441 65),(R Z4660 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1532,(R Z7029 u70 70),Z1532,Z1532⟩,(R u116 Z2621 116),Z3445⟩,⟨⟨Z704,Z5493,Z704,Z704⟩,⟨(R Z1760 u100 100),Z7238,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2862,Z3746⟩,⟨⟨(R Z985 u84 84),Z6366,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2134,(R Z7474 u80 80),Z2134,Z2134⟩,(R u57 Z3124 57),(R Z4138 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1390 91),(R Z6927 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,Z7788,Z2433,Z2433⟩,Z3279⟩,⟨⟨Z497,(R Z4716 u120 120),Z497,Z497⟩,⟨Z1549,(R (R Z7079 u71 71) u80 80),Z1549,Z1549⟩,(R u37 Z2714 37),Z3517⟩,⟨⟨Z763,Z5850,Z763,Z763⟩,⟨(R u37 Z1883 37),(R (R Z7276 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2937 121),Z3827⟩,⟨⟨(R u21 Z1102 21),(R Z6538 u104 104),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2168,Z7528,Z2168,Z2168⟩,Z3175,(R Z4178 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1426 91),(R (R Z6951 u70 70) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z7822 u44 44) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3309⟩,⟨⟨(R u91 Z544 91),(R (R Z5098 u14 14) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1586 91),(R Z7134 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2768,Z3595⟩,⟨⟨Z830,(R (R (R Z6144 u44 44) u71 71) u108 108),Z830,Z830⟩,⟨(R u101 Z1903 101),(R Z7375 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2956 57),Z3862⟩,⟨⟨(R u21 Z1162 21),(R (R Z6574 u44 44) u108 108),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2284 37),Z7554,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3198,Z4228⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4596,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1501,(R (R (R Z7002 u44 44) u70 70) u108 108),Z1501,Z1501⟩,(R u116 Z2568 116),Z3375⟩,⟨⟨Z637,(R Z5190 u14 14),Z637,Z637⟩,⟨(R u88 Z1643 88),(R Z7161 u71 71),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2811,Z3663⟩,⟨⟨Z918,(R Z6261 u104 104),Z918,Z918⟩,⟨(R u101 Z1995 101),(R (R Z7445 u80 80) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3038 91) 121),Z3891⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6632 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2332,(R (R Z7716 u44 44) u108 108),Z2332,Z2332⟩,Z3233,(R Z4284 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4368,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z1377 27),(R (R Z6895 u70 70) u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z7756,Z2392,Z2392⟩,Z3267⟩,⟨⟨Z459,(R Z4678 u120 120),Z459,Z459⟩,⟨Z1537,(R (R Z7045 u71 71) u104 104),Z1537,Z1537⟩,(R u116 Z2630 116),Z3469⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z5634 u120 120),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1765,Z7252,Z1765,Z1765⟩,(R (R Z2882 u24 24) u52 52),Z3752⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R Z6376 u44 44) u108 108),(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨(R Z2141 u44 44),(R Z7481 u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3142 121),(R Z4146 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4440,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1395 27),(R (R Z6936 u70 70) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2438,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2438,Z2438⟩,Z3283⟩,⟨⟨Z501,Z4732,Z501,Z501⟩,⟨Z1553,(R (R (R Z7088 u44 44) u71 71) u108 108),Z1553,Z1553⟩,(R u101 Z2729 101),Z3536⟩,⟨⟨(R Z773 u80 80),(R Z6038 u70 70),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1890 101),(R (R Z7313 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2942 121),Z3832⟩,⟨⟨Z1112,(R (R Z6543 u44 44) u108 108),Z1112,Z1112⟩,⟨(R Z2194 u44 44),Z7534,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3181,(R Z4186 u14 14)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4508,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1455 21),(R Z6958 u70 70),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),(R (R Z7830 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z557 91),(R Z5116 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),(R Z7142 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2777 u38 38),Z3614⟩,⟨⟨(R u65 Z866 65),(R Z6163 u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1939 101),(R (R Z7382 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2976 121),Z3868⟩,⟨⟨(R u88 Z1181 88),Z6581,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z2291 37),Z7565,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3202,(R Z4240 u120 120)⟩⟩,⟨⟨⟨Z317,Z4616,Z317,Z317⟩,⟨Z1507,(R (R Z7010 u70 70) u104 104),Z1507,Z1507⟩,Z2574,Z3382⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z5264 u120 120),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1659,(R Z7171 u71 71),Z1659,Z1659⟩,Z2821,Z3689⟩,⟨⟨(R Z931 u84 84),Z6274,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7450 u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z3074 u52 52),Z4098⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6646 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2353 u14 14) u38 38),Z7735,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3240,(R (R Z4300 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4388,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1381 91),(R (R Z6900 u70 70) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R (R (R Z7769 u44 44) u104 104) u108 108),Z2414,Z2414⟩,Z3271⟩,⟨⟨(R Z481 u14 14),Z4686,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1541,(R (R Z7060 u71 71) u104 104),Z1541,Z1541⟩,(R (R u116 (R Z2695 u84 84) 116) u120 120),Z3488⟩,⟨⟨Z726,Z5735,Z726,Z726⟩,⟨(R Z1813 u100 100),Z7259,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2929 57),Z3773⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6493,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2160,Z7513,Z2160,Z2160⟩,(R u121 Z3150 121),(R Z4160 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1399 27),(R (R Z6940 u70 70) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,(R Z7803 u104 104),Z2445,Z2445⟩,Z3293⟩,⟨⟨Z509,(R Z5061 u14 14),Z509,Z509⟩,⟨(R u27 Z1560 27),(R Z7093 u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2740 101),Z3569⟩,⟨⟨Z784,(R (R (R Z6076 u44 44) u70 70) u108 108),Z784,Z784⟩,⟨(R u101 Z1894 101),(R Z7354 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2946,Z3839⟩,⟨⟨(R u88 Z1132 88),Z6552,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2214,(R Z7540 u104 104),Z2214,Z2214⟩,Z3187,Z4196⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4528,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1483,(R Z6990 u70 70),Z1483,Z1483⟩,⟨Z2547,Z7835,Z2547,Z2547⟩,Z3321⟩,⟨⟨Z577,(R (R Z5134 u14 14) u120 120),Z577,Z577⟩,⟨Z1606,(R (R Z7150 u71 71) u104 104),Z1606,Z1606⟩,(R Z2800 u120 120),Z3619⟩,⟨⟨Z894,Z6198,Z894,Z894⟩,⟨(R u37 Z1961 37),(R (R Z7403 u80 80) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2980 121),Z3877⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z6597,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u101 Z2310 101),Z7694,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3206,Z4250⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4628,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1515,(R (R (R Z7017 u44 44) u70 70) u108 108),Z1515,Z1515⟩,(R u116 Z2581 116),Z3390⟩,⟨⟨Z650,(R Z5320 u84 84),Z650,Z650⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7188 u80 80),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2830,Z3696⟩,⟨⟨(R Z935 u84 84),(R (R (R Z6321 u44 44) u80 80) u108 108),(R Z935 u84 84),(R Z935 u84 84)⟩,⟨(R u121 Z2093 121),(R (R Z7462 u80 80) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u116 Z3093 116),(R Z4122 u14 14)⟩,⟨⟨Z1330,Z6667,Z1330,Z1330⟩,⟨Z2368,Z7740,Z2368,Z2368⟩,Z3247,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4344,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1355,(R (R (R Z6886 u70 70) u71 71) u80 80),Z1355,Z1355⟩,⟨Z2378,(R Z7746 u104 104),Z2378,Z2378⟩,Z3259⟩,⟨⟨Z429,Z4652,Z429,Z429⟩,⟨Z1528,(R Z7024 u70 70),Z1528,Z1528⟩,Z2587,Z3437⟩,⟨⟨Z669,Z5488,Z669,Z669⟩,⟨(R u36 Z1726 36),Z7206,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2856 u120 120),Z3739⟩,⟨⟨(R u91 Z973 91),Z6362,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2117,(R (R (R Z7471 u44 44) u80 80) u108 108),Z2117,Z2117⟩,(R u57 Z3111 57),(R Z4132 u14 14)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4408 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1387 91),(R Z6915 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R (R Z7779 u44 44) u108 108),Z2430,Z2430⟩,Z3276⟩,⟨⟨Z489,Z4704,Z489,Z489⟩,⟨Z1546,(R (R (R Z7074 u71 71) u80 80) u104 104),Z1546,Z1546⟩,Z2700,Z3510⟩,⟨⟨Z733,(R Z5847 u120 120),Z733,Z733⟩,⟨(R u37 Z1879 37),(R (R Z7272 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2934 121),Z3823⟩,⟨⟨Z1095,(R (R Z6506 u44 44) u108 108),Z1095,Z1095⟩,⟨(R Z2165 u108 108),(R (R Z7524 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z3172,(R Z4172 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4472,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1421 91),(R Z6948 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,(R (R Z7818 u44 44) u108 108),Z2464,Z2464⟩,Z3302⟩,⟨⟨(R u27 Z524 27),(R Z5090 u14 14),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1580 91),(R (R Z7129 u71 71) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2762,Z3578⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R (R Z6141 u44 44) u71 71) u108 108),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u101 Z1899 101),(R (R Z7363 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57),Z3859⟩,⟨⟨Z1148,(R Z6569 u104 104),Z1148,Z1148⟩,⟨Z2276,(R (R Z7549 u44 44) u108 108),Z2276,Z2276⟩,Z3195,Z4212⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4544,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R Z1498 u85 85),(R Z6996 u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2560,Z3341⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5177 u14 14),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1632 u24 24),(R (R (R Z7157 u44 44) u71 71) u108 108),(R Z1632 u24 24),(R Z1632 u24 24)⟩,Z2806,Z3641⟩,⟨⟨Z904,Z6254,Z904,Z904⟩,⟨(R u37 Z1972 37),(R Z7434 u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3014 27) 57),Z3883⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6624 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z7712 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211,(R Z4268 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4356 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z1363 27),(R (R Z6892 u70 70) u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2382,(R (R Z7752 u44 44) u108 108),Z2382,Z2382⟩,Z3264⟩,⟨⟨(R u65 Z443 65),Z4664,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1533,(R Z7035 u70 70),Z1533,Z1533⟩,(R u116 Z2623 116),Z3446⟩,⟨⟨Z707,(R Z5505 u120 120),Z707,Z707⟩,⟨(R Z1761 u100 100),(R Z7249 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2867,Z3747⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R Z6369 u104 104),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z2135,(R Z7476 u80 80),Z2135,Z2135⟩,(R u121 Z3132 121),(R Z4140 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1392 91),(R Z6930 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2434,Z7789,Z2434,Z2434⟩,Z3280⟩,⟨⟨Z498,(R Z4720 u120 120),Z498,Z498⟩,⟨Z1550,(R (R Z7080 u71 71) u80 80),Z1550,Z1550⟩,(R u37 (R u21 Z2716 21) 37),Z3519⟩,⟨⟨Z766,Z5851,Z766,Z766⟩,⟨(R u37 Z1885 37),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121),Z3828⟩,⟨⟨(R u21 Z1103 21),(R Z6540 u104 104),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2169 u108 108),Z7529,(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z3178,(R Z4180 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4490,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z6952 u44 44) u70 70) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z7824 u44 44) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u91 Z546 91),(R Z5100 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1590 91),(R Z7135 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2771,Z3596⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6146 u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1904 101),(R (R Z7378 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2973 121),Z3863⟩,⟨⟨(R u21 Z1163 21),(R (R Z6575 u44 44) u108 108),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z2285 37),Z7555,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3199,Z4230⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4598,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1502,(R Z7004 u70 70),Z1502,Z1502⟩,(R u116 Z2570 116),Z3376⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z5191 u14 14),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u88 Z1647 88),(R Z7164 u71 71),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2813,Z3666⟩,⟨⟨Z927,(R (R Z6265 u44 44) u108 108),Z927,Z927⟩,⟨(R u101 Z1996 101),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4052 u14 14)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6642 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2335,(R (R Z7717 u44 44) u108 108),Z2335,Z2335⟩,Z3234,(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1378 91),(R (R Z6896 u70 70) u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2401,Z7757,Z2401,Z2401⟩,Z3268⟩,⟨⟨Z469,(R Z4680 u120 120),Z469,Z469⟩,⟨Z1538,(R (R (R Z7046 u44 44) u71 71) u108 108),Z1538,Z1538⟩,Z2632,Z3470⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5636,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u36 Z1773 36),Z7254,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2884 u24 24) u52 52),Z3756⟩,⟨⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z6377,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,⟨Z2148,(R Z7482 u80 80),Z2148,Z2148⟩,(R u121 Z3143 121),(R Z4148 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4444,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1396 27),(R (R Z6937 u70 70) u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2439,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2439,Z2439⟩,Z3284⟩,⟨⟨Z504,(R Z4933 u120 120),Z504,Z504⟩,⟨(R u27 Z1554 27),(R Z7089 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2732 101),Z3564⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z6062 u70 70),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u101 Z1891 101),Z7317,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2943 121),Z3833⟩,⟨⟨Z1113,(R (R Z6544 u44 44) u108 108),Z1113,Z1113⟩,⟨(R Z2195 u44 44),Z7536,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3182,(R Z4188 u14 14)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4512,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1456 21),(R Z6982 u70 70),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2529 121),(R (R Z7831 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3316 u120 120)⟩,⟨⟨Z560,(R Z5118 u14 14),Z560,Z560⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7145 u44 44) u71 71) u104 104) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2778 u38 38),Z3615⟩,⟨⟨(R Z878 u85 85),(R Z6166 u71 71),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1958,Z7390,Z1958,Z1958⟩,(R u121 Z2977 121),Z3874⟩,⟨⟨(R u88 Z1183 88),Z6582,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2299,Z7688,Z2299,Z2299⟩,Z3203,Z4244⟩⟩,⟨⟨⟨Z319,Z4620,Z319,Z319⟩,⟨Z1509,(R (R Z7011 u70 70) u104 104),Z1509,Z1509⟩,(R u116 Z2578 116),Z3384⟩,⟨⟨Z645,(R Z5294 u120 120),Z645,Z645⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7178,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2824,Z3690⟩,⟨⟨(R Z932 u84 84),Z6282,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u57 Z2067 57),(R Z7451 u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3076 u44 44) u52 52),(R Z4108 u120 120)⟩,⟨⟨Z1307,(R (R Z6647 u44 44) u108 108),Z1307,Z1307⟩,⟨(R (R Z2354 u14 14) u38 38),Z7736,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3241,(R Z4304 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4396,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1382 91),(R Z6907 u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2415,(R Z7771 u104 104),Z2415,Z2415⟩,Z3272⟩,⟨⟨(R Z482 u14 14),Z4688,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1542,(R (R (R Z7061 u44 44) u71 71) u108 108),Z1542,Z1542⟩,(R (R u116 (R (R Z2696 u84 84) u100 100) 116) u120 120),Z3491⟩,⟨⟨Z728,Z5736,Z728,Z728⟩,⟨(R Z1814 u100 100),Z7264,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2930 121),Z3775⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6495,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2161,(R (R Z7515 u44 44) u108 108),Z2161,Z2161⟩,Z3155,(R Z4162 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4456 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1401 27),(R (R Z6941 u70 70) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2449,(R Z7806 u104 104),Z2449,Z2449⟩,Z3294⟩,⟨⟨Z510,(R Z5071 u14 14),Z510,Z510⟩,⟨(R u27 Z1565 27),(R Z7118 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2753,Z3570⟩,⟨⟨Z787,(R Z6081 u70 70),Z787,Z787⟩,⟨(R u101 Z1895 101),(R (R Z7355 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2947 57),Z3840⟩,⟨⟨(R u88 Z1134 88),Z6558,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2217 u108 108),(R Z7541 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3188,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4530,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1489,(R Z6992 u70 70),Z1489,Z1489⟩,⟨Z2548,Z7836,Z2548,Z2548⟩,Z3326⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z5141 u14 14),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1622,(R (R (R Z7152 u44 44) u71 71) u108 108),Z1622,Z1622⟩,(R Z2801 u120 120),Z3620⟩,⟨⟨Z896,(R (R Z6205 u44 44) u108 108),Z896,Z896⟩,⟨(R u37 Z1962 37),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2981 121),Z3879⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z2311 101),Z7695,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3207,Z4252⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4636 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1518,(R (R (R Z7019 u44 44) u70 70) u108 108),Z1518,Z1518⟩,(R u116 Z2582 116),Z3410⟩,⟨⟨Z656,(R (R Z5399 u84 84) u120 120),Z656,Z656⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7194 u80 80) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2850,Z3708⟩,⟨⟨Z936,(R (R (R Z6322 u44 44) u80 80) u108 108),Z936,Z936⟩,⟨(R u121 Z2096 121),(R (R Z7463 u80 80) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u116 Z3096 116),(R Z4124 u14 14)⟩,⟨⟨Z1344,Z6670,Z1344,Z1344⟩,⟨Z2371,(R (R (R Z7741 u44 44) u104 104) u108 108),Z2371,Z2371⟩,Z3251,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4346,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1356,(R (R Z6887 u70 70) u71 71),Z1356,Z1356⟩,⟨Z2379,(R (R Z7748 u44 44) u108 108),Z2379,Z2379⟩,Z3260⟩,⟨⟨(R u65 Z434 65),Z4656,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,(R Z7025 u70 70),Z1529,Z1529⟩,Z2592,Z3441⟩,⟨⟨Z670,(R Z5490 u120 120),Z670,Z670⟩,⟨(R Z1737 u38 38),(R (R Z7208 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2857 u120 120),Z3742⟩,⟨⟨(R u91 Z977 91),Z6364,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2122,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2122,Z2122⟩,(R u57 Z3112 57),(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1388 91),(R Z6918 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,(R (R Z7780 u44 44) u108 108),Z2431,Z2431⟩,Z3277⟩,⟨⟨Z492,Z4708,Z492,Z492⟩,⟨Z1547,(R (R (R (R Z7075 u44 44) u71 71) u80 80) u108 108),Z1547,Z1547⟩,(R u37 Z2703 37),Z3512⟩,⟨⟨Z739,(R Z5848 u120 120),Z739,Z739⟩,⟨(R u37 Z1880 37),(R (R Z7273 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2935 121),Z3824⟩,⟨⟨(R u21 Z1100 21),(R (R Z6508 u44 44) u108 108),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2166 u108 108),Z7525,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3173,(R (R Z4174 u14 14) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4480,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z1423 91),(R Z6949 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z7820 u44 44) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3303⟩,⟨⟨(R u27 Z531 27),(R Z5091 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1584 91),(R (R (R Z7130 u44 44) u71 71) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2764,Z3589⟩,⟨⟨(R Z802 u8 8),(R (R (R Z6142 u44 44) u71 71) u108 108),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1901 101),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57),Z3860⟩,⟨⟨(R u21 Z1160 21),(R Z6570 u104 104),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2278 37),(R (R Z7550 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3196,Z4224⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),Z4548,(R (R (R u68 Z191 68) u84 84) u100 100),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨(R Z1499 u85 85),(R Z6998 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2561,Z3372⟩,⟨⟨Z618,(R (R Z5187 u14 14) u120 120),Z618,Z618⟩,⟨(R u88 Z1634 88),(R Z7158 u71 71),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2808,Z3642⟩,⟨⟨Z906,Z6257,Z906,Z906⟩,⟨(R u37 Z1973 37),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3015 27) 57),Z3884⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6629 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z7713 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3219,(R Z4272 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4360,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1364 27),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2388,(R (R Z7753 u44 44) u108 108),Z2388,Z2388⟩,Z3265⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1534,(R (R Z7038 u71 71) u80 80),Z1534,Z1534⟩,(R u116 Z2626 116),Z3447⟩,⟨⟨Z716,(R Z5568 u120 120),Z716,Z716⟩,⟨(R Z1762 u100 100),(R (R Z7250 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2873,Z3749⟩,⟨⟨(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R Z6373 u44 44) u108 108),(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,⟨Z2137,(R Z7477 u80 80),Z2137,Z2137⟩,(R u121 Z3136 121),(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4428,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1393 91),(R (R Z6932 u70 70) u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,Z7795,Z2435,Z2435⟩,Z3281⟩,⟨⟨Z499,Z4724,Z499,Z499⟩,⟨Z1551,(R Z7085 u71 71),Z1551,Z1551⟩,(R u37 (R u21 Z2719 21) 37),Z3521⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5852,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7310,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2940 121),Z3829⟩,⟨⟨(R u21 Z1104 21),(R (R Z6541 u44 44) u108 108),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2170,Z7530,Z2170,Z2170⟩,Z3179,(R Z4182 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4500 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1430 91),(R Z6953 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2511,(R (R Z7825 u44 44) u108 108),Z2511,Z2511⟩,(R Z3312 u120 120)⟩,⟨⟨(R u91 Z548 91),(R Z5108 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1591 91),(R (R (R Z7138 u44 44) u71 71) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2774 u38 38),Z3603⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z6150 u71 71),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1936 101),(R (R Z7380 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2974 121),Z3864⟩,⟨⟨(R u21 Z1164 21),(R (R Z6576 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2287 37),Z7558,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3200,Z4232⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R Z4608 u120 120),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1504,(R Z7006 u70 70),Z1504,Z1504⟩,(R u116 Z2571 116),Z3378⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z5218 u120 120),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u88 Z1650 88),(R Z7165 u71 71),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2814,Z3668⟩,⟨⟨Z929,(R (R Z6266 u44 44) u108 108),Z929,Z929⟩,⟨(R u101 Z1998 101),(R Z7447 u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4080⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6644 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z7721,Z2341,Z2341⟩,Z3237,(R Z4290 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z1379 91),(R (R Z6898 u70 70) u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,Z7761,Z2404,Z2404⟩,Z3269⟩,⟨⟨Z475,Z4682,Z475,Z475⟩,⟨Z1539,(R Z7052 u71 71),Z1539,Z1539⟩,Z2646,Z3472⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z5689 u120 120),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1791,Z7255,Z1791,Z1791⟩,(R (R Z2885 u24 24) u52 52),Z3757⟩,⟨⟨(R u21 Z1044 21),Z6378,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2150,(R Z7486 u80 80),Z2150,Z2150⟩,(R u121 Z3144 121),(R Z4154 u14 14)⟩⟩,⟨⟨⟨Z35,Z4446,Z35,Z35⟩,⟨(R u27 Z1397 27),(R (R (R Z6938 u70 70) u80 80) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2443,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2443,Z2443⟩,Z3287⟩,⟨⟨Z506,(R Z5058 u14 14),Z506,Z506⟩,⟨(R u27 Z1558 27),(R Z7090 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2734 101),Z3566⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z6064 u70 70),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u101 Z1892 101),Z7343,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2944 121),Z3835⟩,⟨⟨Z1114,Z6546,Z1114,Z1114⟩,⟨Z2207,Z7538,Z2207,Z2207⟩,Z3184,(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4520,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1470,(R Z6983 u70 70),Z1470,Z1470⟩,⟨Z2537,(R (R Z7832 u44 44) u108 108),Z2537,Z2537⟩,Z3317⟩,⟨⟨Z565,(R Z5127 u14 14),Z565,Z565⟩,⟨(R u91 Z1598 91),(R (R Z7146 u71 71) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2796,Z3616⟩,⟨⟨Z883,Z6178,Z883,Z883⟩,⟨(R u37 Z1959 37),Z7396,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2978 121),Z3875⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z6583,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z7690 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3204,Z4246⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4624,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1511,(R (R Z7014 u70 70) u104 104),Z1511,Z1511⟩,(R u116 Z2579 116),Z3386⟩,⟨⟨Z647,Z5297,Z647,Z647⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7181 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2827,Z3692⟩,⟨⟨(R Z933 u84 84),Z6286,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u57 Z2070 57),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z3077 u44 44) u52 52),Z4112⟩,⟨⟨Z1324,(R (R Z6648 u44 44) u108 108),Z1324,Z1324⟩,⟨(R (R Z2355 u14 14) u38 38),Z7738,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3245,(R Z4308 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4398,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1383 91),(R (R Z6909 u70 70) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,(R Z7774 u104 104),Z2418,Z2418⟩,Z3273⟩,⟨⟨(R Z484 u14 14),Z4690,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1543,(R (R Z7068 u71 71) u80 80),Z1543,Z1543⟩,(R u116 (R (R Z2697 u84 84) u100 100) 116),Z3495⟩,⟨⟨Z729,Z5737,Z729,Z729⟩,⟨(R Z1815 u100 100),(R (R (R Z7265 u44 44) u104 104) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2931 121),Z3810⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6498,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2162,Z7519,Z2162,Z2162⟩,Z3158,(R Z4164 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1402 27),(R (R Z6943 u70 70) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2450,(R Z7807 u104 104),Z2450,Z2450⟩,Z3296⟩,⟨⟨Z512,(R (R Z5073 u14 14) u84 84),Z512,Z512⟩,⟨(R u27 Z1566 27),(R Z7119 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2755,Z3572⟩,⟨⟨Z796,(R Z6082 u70 70),Z796,Z796⟩,⟨(R u101 Z1896 101),Z7357,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2949 57),Z3841⟩,⟨⟨(R u88 Z1136 88),Z6562,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2219 u108 108),(R Z7544 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3192,Z4200⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4532,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1494 u85 85),(R (R Z6993 u70 70) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2551,Z7840,Z2551,Z2551⟩,Z3327⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z5174 u14 14) u120 120),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1628 u24 24),(R (R (R Z7153 u44 44) u71 71) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2802 u120 120),Z3632⟩,⟨⟨Z897,(R (R Z6206 u44 44) u108 108),Z897,Z897⟩,⟨(R u37 Z1969 37),(R Z7405 u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2982 121),Z3880⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u101 Z2313 101),Z7696,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3208,(R Z4256 u84 84)⟩⟩,⟨⟨⟨Z406,Z4644,Z406,Z406⟩,⟨Z1522,(R (R (R Z7020 u44 44) u70 70) u108 108),Z1522,Z1522⟩,(R u116 Z2583 116),Z3415⟩,⟨⟨Z665,Z5436,Z665,Z665⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2853 u120 120),Z3713⟩,⟨⟨(R u27 Z941 27),(R Z6325 u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2100 121),(R (R Z7467 u80 80) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3101 u108 108),(R (R Z4126 u14 14) u84 84)⟩,⟨⟨Z1347,Z6678,Z1347,Z1347⟩,⟨Z2374,(R Z7742 u104 104),Z2374,Z2374⟩,Z3253,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4348,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1357,(R (R Z6890 u70 70) u71 71),Z1357,Z1357⟩,⟨Z2380,(R (R Z7749 u44 44) u108 108),Z2380,Z2380⟩,Z3262⟩,⟨⟨(R u65 Z437 65),(R Z4659 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1531,(R Z7028 u70 70),Z1531,Z1531⟩,Z2594,Z3443⟩,⟨⟨Z703,Z5492,Z703,Z703⟩,⟨(R Z1759 u100 100),Z7212,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2861,Z3743⟩,⟨⟨(R u91 Z980 91),Z6365,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2126,(R (R (R Z7473 u44 44) u80 80) u108 108),Z2126,Z2126⟩,(R u57 Z3118 57),(R Z4136 u14 14)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4416,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,(R (R Z7781 u44 44) u108 108),Z2432,Z2432⟩,Z3278⟩,⟨⟨Z495,(R Z4712 u120 120),Z495,Z495⟩,⟨Z1548,(R (R Z7076 u71 71) u80 80),Z1548,Z1548⟩,(R u37 (R u21 Z2710 21) 37),Z3515⟩,⟨⟨Z747,(R Z5849 u120 120),Z747,Z747⟩,⟨(R u37 Z1882 37),(R (R Z7275 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2936 121),Z3826⟩,⟨⟨(R u21 Z1101 21),Z6534,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2167 u108 108),Z7526,(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3174,(R (R Z4176 u14 14) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4484,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z1424 91),(R Z6950 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7821 u44 44) u108 108),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3306⟩,⟨⟨(R u91 Z541 91),(R Z5095 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1585 91),(R Z7132 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2766,Z3591⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z6143 u44 44) u71 71) u108 108),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u101 Z1902 101),(R Z7372 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2955 57),Z3861⟩,⟨⟨(R u21 Z1161 21),(R (R Z6573 u44 44) u108 108),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z2281 37),(R (R Z7551 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3197,Z4226⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4552,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1500,(R Z6999 u70 70),Z1500,Z1500⟩,(R Z2562 u52 52),Z3373⟩,⟨⟨Z634,(R (R Z5189 u14 14) u120 120),Z634,Z634⟩,⟨(R u88 Z1641 88),(R Z7160 u71 71),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2810,Z3661⟩,⟨⟨Z908,Z6258,Z908,Z908⟩,⟨(R u37 Z1974 37),(R Z7442 u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3029 91) 121),Z3886⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6630 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,(R (R Z7715 u44 44) u108 108),Z2329,Z2329⟩,Z3220,(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4364,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z1371 27),(R (R (R (R Z6894 u44 44) u70 70) u71 71) u108 108),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2389,Z7754,Z2389,Z2389⟩,Z3266⟩,⟨⟨Z455,Z4672,Z455,Z455⟩,⟨Z1535,(R Z7043 u71 71),Z1535,Z1535⟩,(R u116 Z2627 116),Z3465⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z5601,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1763,Z7251,Z1763,Z1763⟩,(R (R Z2881 u24 24) u52 52),Z3750⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R (R Z6374 u44 44) u108 108),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R Z2138 u44 44),(R Z7478 u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z3138 121),(R Z4144 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,(R (R Z6935 u70 70) u80 80),Z1394,Z1394⟩,⟨Z2437,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2437,Z2437⟩,Z3282⟩,⟨⟨Z500,Z4728,Z500,Z500⟩,⟨Z1552,(R (R Z7087 u71 71) u104 104),Z1552,Z1552⟩,(R u37 (R u21 Z2720 21) 37),Z3524⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z6030 u70 70) u71 71),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u101 Z1889 101),Z7311,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2941 121),Z3830⟩,⟨⟨(R u21 Z1105 21),(R (R Z6542 u44 44) u108 108),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2193 u44 44),(R (R Z7532 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3180,(R Z4184 u14 14)⟩⟩,⟨⟨⟨Z88,Z4504,Z88,Z88⟩,⟨Z1447,(R Z6954 u70 70),Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z7826 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u91 Z554 91),(R Z5115 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1592 91),(R Z7140 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2776 u38 38),Z3613⟩,⟨⟨(R u65 Z859 65),(R Z6162 u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1937 101),(R (R Z7381 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2975 121),Z3866⟩,⟨⟨(R Z1173 u24 24),Z6577,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2290 37),Z7559,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3201,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z4612,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1505,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z1505,Z1505⟩,Z2573,Z3380⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z5261,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R Z1655 u80 80),(R Z7170 u71 71),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2815,Z3670⟩,⟨⟨(R Z930 u84 84),Z6270,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u36 Z2028 36),(R Z7448 u80 80),(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R (R Z3073 u44 44) u52 52),Z4096⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6645 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7734 u44 44) u108 108),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3239,(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1380 91),(R (R Z6899 u70 70) u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z7766,Z2406,Z2406⟩,Z3270⟩,⟨⟨(R Z480 u14 14),Z4684,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1540,(R Z7058 u71 71),Z1540,Z1540⟩,(R u116 Z2675 116),Z3475⟩,⟨⟨Z724,(R Z5734 u120 120),Z724,Z724⟩,⟨(R Z1812 u100 100),(R (R Z7258 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z2915 57),Z3763⟩,⟨⟨(R u21 Z1046 21),Z6390,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2152,Z7512,Z2152,Z2152⟩,(R u121 Z3149 121),(R Z4156 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4448,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z6939 u44 44) u70 70) u80 80) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,(R (R (R Z7802 u44 44) u104 104) u108 108),Z2444,Z2444⟩,Z3291⟩,⟨⟨Z507,(R Z5060 u14 14),Z507,Z507⟩,⟨(R u27 Z1559 27),(R Z7092 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2738 101),Z3568⟩,⟨⟨Z783,(R (R (R Z6074 u44 44) u70 70) u108 108),Z783,Z783⟩,⟨(R u101 Z1893 101),(R (R Z7346 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2945 121),Z3837⟩,⟨⟨Z1115,Z6550,Z1115,Z1115⟩,⟨Z2211,(R (R (R Z7539 u44 44) u104 104) u108 108),Z2211,Z2211⟩,Z3186,Z4194⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4524,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1477,(R (R (R Z6985 u44 44) u70 70) u108 108),Z1477,Z1477⟩,⟨Z2541,Z7834,Z2541,Z2541⟩,Z3319⟩,⟨⟨Z566,(R Z5131 u14 14),Z566,Z566⟩,⟨Z1603,(R (R Z7147 u71 71) u104 104),Z1603,Z1603⟩,Z2797,Z3617⟩,⟨⟨Z892,Z6194,Z892,Z892⟩,⟨(R u37 Z1960 37),(R Z7401 u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2979 121),Z3876⟩,⟨⟨(R u88 Z1229 88),Z6590,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z2307 101),Z7691,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3205,Z4248⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4626,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1513,(R (R (R Z7016 u44 44) u70 70) u108 108),Z1513,Z1513⟩,(R u116 Z2580 116),Z3388⟩,⟨⟨Z648,(R Z5309 u120 120),Z648,Z648⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7187,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2829,Z3694⟩,⟨⟨Z934,Z6288,Z934,Z934⟩,⟨(R u57 Z2074 57),(R (R (R (R Z7461 u44 44) u80 80) u104 104) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u116 Z3089 116),Z4116⟩,⟨⟨Z1329,Z6654,Z1329,Z1329⟩,⟨Z2367,Z7739,Z2367,Z2367⟩,Z3246,(R Z4312 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z6910 u44 44) u70 70) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,(R (R Z7776 u44 44) u108 108),Z2427,Z2427⟩,Z3274⟩,⟨⟨(R Z485 u14 14),Z4692,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1544,(R (R Z7071 u71 71) u80 80),Z1544,Z1544⟩,(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120),Z3508⟩,⟨⟨Z731,(R Z5749 u120 120),Z731,Z731⟩,⟨Z1817,(R Z7267 u104 104),Z1817,Z1817⟩,(R u121 Z2932 121),Z3811⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6500,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2163,Z7522,Z2163,Z2163⟩,Z3166,(R Z4166 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1403 27),(R (R Z6944 u70 70) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2451,(R Z7810 u104 104),Z2451,Z2451⟩,Z3297⟩,⟨⟨(R u27 Z518 27),(R (R Z5076 u14 14) u84 84),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1570 27),(R (R (R Z7121 u44 44) u71 71) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2757,Z3574⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z6096 u70 70),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u101 Z1897 101),Z7359,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2950 57),Z3854⟩,⟨⟨Z1139,Z6563,Z1139,Z1139⟩,⟨(R Z2220 u108 108),(R (R Z7546 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3193,Z4204⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1495 u85 85),(R (R (R Z6994 u44 44) u70 70) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2558,Z7846,Z2558,Z2558⟩,Z3337⟩,⟨⟨(R u68 Z593 68),(R Z5175 u14 14),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1630 u24 24),(R (R (R Z7155 u44 44) u71 71) u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2803 u120 120),Z3633⟩,⟨⟨Z898,Z6214,Z898,Z898⟩,⟨(R u37 Z1970 37),(R Z7408 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3003 27) 57),Z3881⟩,⟨⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R (R Z6603 u44 44) u104 104) u108 108),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R u101 Z2316 101),(R (R Z7698 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3209,(R Z4260 u84 84)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4648,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1524 u14 14),(R (R (R Z7021 u44 44) u70 70) u108 108),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z2584,Z3417⟩,⟨⟨Z666,Z5437,Z666,Z666⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7204,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2854 u120 120),Z3716⟩,⟨⟨(R u27 Z944 27),(R Z6343 u80 80),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u121 Z2106 121),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3105,(R (R Z4128 u14 14) u84 84)⟩,⟨⟨Z1350,Z6683,Z1350,Z1350⟩,⟨Z2376,(R Z7743 u104 104),Z2376,Z2376⟩,Z3257,Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22172 ok22172)
