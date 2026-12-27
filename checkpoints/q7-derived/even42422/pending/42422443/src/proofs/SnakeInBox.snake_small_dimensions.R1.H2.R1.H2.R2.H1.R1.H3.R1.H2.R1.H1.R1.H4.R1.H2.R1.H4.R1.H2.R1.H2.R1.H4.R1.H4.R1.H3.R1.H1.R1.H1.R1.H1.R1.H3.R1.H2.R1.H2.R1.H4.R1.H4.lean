import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s15577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8191291202118238208026) (lf 57349) (lf 57349)) (lf 12953526453) (lf 16175128805) (lf 1144001176099864606)) (node (lf 783713206178758790) (lf 1035941177416278150) (lf 16712114357) (lf 1080987069293920352)) (node (lf 34636831121423) (lf 1080987069898653896) (lf 70926889590849) (lf 114361223217232)) (node (lf 97318121824421) (lf 140202833862871) (lf 3342663) (lf 1071941383105658906))) (node (node (node (lf 1335435) (lf 1153024869438324768) (lf 1335435) (lf 1335435)) (lf 106115557138589) (lf 137454927306978) (lf 138549740404776)) (node (lf 5838725143) (lf 1794253) (lf 1153058410315284664) (lf 76974941724680)) (node (lf 122606218076303) (lf 1108007568553951382) (lf 141304224751809) (lf 990868892963012616)) (node (lf 7449468943) (lf 6510338129) (lf 3244381) (lf 130852890706030))) (node (node (node (lf 9597689991) (lf 1071965574777389126) (lf 9597689991) (lf 9597689991)) (lf 17114325151) (lf 1974385) (lf 1144024266716463128)) (node (lf 101165338640520) (lf 6376005711) (lf 141304224719037) (lf 12013830284)) (node (lf 53330676293657) (lf 6376104027) (lf 3162383) (lf 891809492369981448)) (node (lf 434227) (lf 123710025113761) (lf 3408249) (lf 990900779068653638))) (node (node (node (lf 900803497552822404) (lf 8781641085360360095824) (lf 900803497552822404) (lf 900803497552822404)) (lf 9445602264933327044768) (lf 2056437) (lf 9371954881531346681884)) (node (lf 103914654638235) (lf 16040845519) (lf 140203773386943) (lf 140749501988992)) (node (lf 810740302977712260) (lf 123709890928797) (lf 3211553) (lf 90169484083214)) (node (lf 1515687) (lf 1876069) (lf 14228217940) (lf 7674539167076483022862)))) (node (node (node (node (lf 286727) (lf 936838893184614432) (lf 286727) (lf 286727)) (lf 12953526425) (lf 16712081637) (lf 1135030260728823904)) (node (lf 7600842271574514024582) (lf 1646791) (lf 991351) (lf 1135039060915486832)) (node (lf 86441664369572064459407374) (lf 981902380739747986) (lf 70926620958785) (lf 135804451520604)) (node (lf 101716705222821) (lf 140202699579551) (lf 3260747) (lf 891800696545394720))) (node (node (node (lf 9463472261) (lf 8191345248612301635616) (lf 9463472261) (lf 9463472261)) (lf 4362592303) (lf 13503584177088541540430) (lf 17047289982)) (node (lf 14429659287) (lf 1925327) (lf 16980599003) (lf 1112477078017802248)) (node (lf 8191075032088930599054) (lf 8120885333) (lf 9482770506747171700928) (lf 8781289765007005958152)) (node (lf 131404458762415) (lf 6510321745) (lf 3211615) (lf 114361021595728))) (node (node (node (lf 10134610055) (lf 999920075367235676) (lf 10134610055) (lf 10134610055)) (lf 106115691323553) (lf 17248952559) (lf 8265105198911463276568)) (node (lf 102814874558611) (lf 7449731143) (lf 1153060609606779068) (lf 16577331340)) (node (lf 106113677893785) (lf 14832853203) (lf 3326223) (lf 1071953477465128968)) (node (lf 1466531) (lf 141302345474209) (lf 3219847) (lf 990906276626792528))) (node (node (lf 900812294652502148) (lf 13758963845) (lf 2023651) (lf 1117002671636545600)) (node (lf 121508719730843) (lf 1513271053890756686) (lf 9445881518900173848766) (lf 98418103107610)) (node (lf 1026919682161262724) (lf 9298167940976811344076) (lf 3424553) (lf 990869992743075854)) (node (lf 1466519) (lf 15369789605) (lf 16644137080) (lf 936845489046421518)))) (node (node (node (node (lf 9518817198302440767492) (lf 936845490254381088) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 9150449853405299277976) (lf 16174882985) (lf 13423018008)) (node (lf 14161240211) (lf 13490512009) (lf 2040055) (lf 9150593984532266614870)) (node (lf 122606352326811) (lf 16443482325) (lf 141304359002361) (lf 639588122027474952)) (node (lf 11342749833) (lf 9371954918371161129118) (lf 3244369) (lf 1071944681640542240))) (node (node (node (lf 1155205) (lf 122057603186782) (lf 1155205) (lf 1155205)) (lf 12953575611) (lf 140203773452463) (lf 7822122132363240767512)) (node (lf 270361) (lf 1053962173398220938) (lf 17114816699) (lf 1071955126732570632)) (node (lf 8191210140077751713934) (lf 8120885273) (lf 3195139) (lf 846764700002942984)) (node (lf 132503030849705) (lf 70925010313249) (lf 3391845) (lf 140749300662400))) (node (node (node (lf 13356032135) (lf 999907981544636486) (lf 13356032135) (lf 13356032135)) (lf 106115557105825) (lf 141303419363505) (lf 9298167903037351002136)) (node (lf 8043618171440365453450) (lf 7449731087) (lf 70927023726687) (lf 135802974732358)) (node (lf 864779649745649816) (lf 16846151899) (lf 3277077) (lf 7674737322161552801800)) (node (lf 103916265447589) (lf 1153045214564941984) (lf 3309953) (lf 999920072951316572))) (node (node (lf 85771370446980) (lf 125358017413252) (lf 1859795) (lf 9371954901322555981888)) (node (lf 121508719730829) (lf 1513271053890756686) (lf 70927023841345) (lf 1071955127940530202)) (node (lf 15503532199) (lf 1826911) (lf 3424567) (lf 720660612170121242)) (node (lf 2023591) (lf 1892455) (lf 1080947482781679640) (lf 990895281644732430)))) (node (node (node (node (lf 1335429) (lf 891816091050360864) (lf 1335429) (lf 1335429)) (lf 855787295844221082) (lf 1117024664419893416) (lf 123155906297886)) (node (lf 10182981059645553180690) (lf 14027399305) (lf 2039929) (lf 9372063005305799114848)) (node (lf 122606352326799) (lf 5839052823) (lf 141304358969569) (lf 96766419599368)) (node (lf 163831125229602) (lf 6510338141) (lf 3227993) (lf 108862658150470))) (node (node (node (lf 1543577607) (lf 120958896963676) (lf 1543577607) (lf 1543577607)) (lf 12819325087) (lf 8855513644349823500462) (lf 1008916277895102488)) (node (lf 101715631349897) (lf 1810637) (lf 8658067549) (lf 87970325880864)) (node (lf 53328528793629) (lf 8120967193) (lf 3211529) (lf 96768030212104)) (node (lf 131953275027624) (lf 123710025212113) (lf 3260783) (lf 122058408296542))) (node (node (node (lf 1188963496369373188) (lf 1153042463503417436) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 141300197695665) (lf 16174948529) (lf 8264852999531353325596)) (node (lf 51129505521691) (lf 14027448463) (lf 141304358887647) (lf 135804451127388)) (node (lf 1335331) (lf 12839492374438441861204) (lf 3277083) (lf 8781587002582412951560)) (node (lf 466983) (lf 15504023779) (lf 10604339230) (lf 1153043559793819742))) (node (node (lf 1171471) (lf 12027664488512300269574) (lf 8121131061) (lf 1080980472224153684)) (node (lf 990895282853224588) (lf 1008921229322191048) (lf 70927023743073) (lf 12013928612)) (node (lf 162731479343142) (lf 69825364418591) (lf 3162439) (lf 891797398010511386)) (node (lf 4362543145) (lf 16040911047) (lf 864777999202385950) (lf 1071953478673088538))))) (node (node (node (node (node (lf 155653) (lf 8781587012478017601562) (lf 155653) (lf 155653)) (lf 12416622761) (lf 15504023721) (lf 1008911878976176192)) (node (lf 927828394254614662) (lf 1035945575462789254) (lf 16980549845) (lf 1117015866312949856)) (node (lf 52229017165839) (lf 14430150867) (lf 70926889525313) (lf 120958292983900)) (node (lf 11342766245) (lf 123710025162911) (lf 3162443) (lf 90170692042784))) (node (node (node (lf 1335443) (lf 8117504229121800667168) (lf 1335443) (lf 1335443)) (lf 139101174472861) (lf 1024113) (lf 138550948364346)) (node (lf 10268893331) (lf 1925325) (lf 8523849851) (lf 135799082385416)) (node (lf 122606218043535) (lf 1108003719927611542) (lf 141304224555201) (lf 999876092217769992)) (node (lf 97318524477583) (lf 8657838175) (lf 3277149) (lf 140748495356032))) (node (node (node (lf 10134560903) (lf 990906279042711632) (lf 10134560903) (lf 10134560903)) (lf 1581121) (lf 8657969263) (lf 7896161310237346398232)) (node (lf 101165808427144) (lf 7449747535) (lf 141304224522429) (lf 11007000695)) (node (lf 10625756950164884652056) (lf 6241869851) (lf 3211535) (lf 936845488643768328)) (node (lf 483379) (lf 141302345490593) (lf 3424633) (lf 999907978323411014))) (node (node (node (lf 900812293645844612) (lf 9445732885811436437596) (lf 900812293645844612) (lf 900812293645844612)) (lf 9445602263833815416992) (lf 2007267) (lf 963880282023968798)) (node (lf 121506840682651) (lf 14966972559) (lf 9445881521099734106334) (lf 140754065391744)) (node (lf 1026919682362613922) (lf 123709890863261) (lf 3277089) (lf 96766553849870)) (node (lf 1515671) (lf 195720855199842) (lf 14362435670) (lf 792721504877150222)))) (node (node (node (node (lf 548871) (lf 990882088713158688) (lf 548871) (lf 548871)) (lf 16711688377) (lf 16175112393) (lf 85772107743256)) (node (lf 1204243) (lf 13490512009) (lf 1040503) (lf 8265105231896812109908)) (node (lf 88521357615255) (lf 1744981) (lf 70926084087873) (lf 122058408616030)) (node (lf 97318121808009) (lf 9371954918371161194702) (lf 3342667) (lf 936836692819181600))) (node (node (node (lf 11074084997) (lf 108863463653446) (lf 11074084997) (lf 11074084997)) (lf 4362592287) (lf 13503521126143398363182) (lf 125359358771296)) (node (lf 14429642899) (lf 1695883) (lf 16980598971) (lf 98418102960136)) (node (lf 8191210140627843104918) (lf 5839167513) (lf 9482770506746634698944) (lf 846761401468010504)) (node (lf 131403519221903) (lf 8657838173) (lf 3277151) (lf 120958091362396))) (node (node (node (lf 11208351879) (lf 1071977669405294684) (lf 11208351879) (lf 11208351879)) (lf 141300197744817) (lf 16175194321) (lf 9150548914451132366872)) (node (lf 6862900449933387776138) (lf 5302181903) (lf 1139548161054572732) (lf 108861046964275)) (node (lf 123705863938201) (lf 16846135515) (lf 3178773) (lf 891816089439748104)) (node (lf 1466515) (lf 141302345375905) (lf 3416479) (lf 999913475881549904))) (node (node (lf 1155211) (lf 15369674953) (lf 2023635) (lf 8855446067257749012544)) (node (lf 103914654638221) (lf 184724396580942) (lf 9408965512754617893054) (lf 103366106759194)) (node (lf 1026919682362613892) (lf 8265136760400524181660) (lf 3195179) (lf 999877191997833230)) (node (lf 1564839) (lf 2007269) (lf 16912572540) (lf 990888684574965774)))) (node (node (node (node (lf 1106053) (lf 990888685782925344) (lf 1106053) (lf 1106053)) (lf 1531963) (lf 1117024664420122792) (lf 116558433779736)) (node (lf 945853788618670227) (lf 1712329) (lf 2089207) (lf 9372026971011221946454)) (node (lf 88521357582479) (lf 134155184283858) (lf 141304359002353) (lf 693631317556019208)) (node (lf 12416589993) (lf 9371954918370892693662) (lf 3260753) (lf 1153009474933358624))) (node (node (node (lf 1351813) (lf 140749300859008) (lf 1351813) (lf 1351813)) (lf 12953575583) (lf 131407143362735) (lf 8264843990133075312664)) (node (lf 204809) (lf 1712333) (lf 16846250171) (lf 98415821291534)) (node (lf 1318945) (lf 8120967253) (lf 3326211) (lf 7305631303900850290696)) (node (lf 132504104607919) (lf 8657838161) (lf 3408231) (lf 108864268763206))) (node (node (node (lf 7305658333200028598407) (lf 1071965575582695494) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 141300197728433) (lf 132507191877809) (lf 9371954879332323426328)) (node (lf 8043618172539877081226) (lf 14027448519) (lf 115457138711704186634616894) (lf 114361222922320)) (node (lf 1008894837821505688) (lf 14967070875) (lf 3326229) (lf 8117459179931387346952)) (node (lf 134702859460773) (lf 1153045214564843680) (lf 10201686040) (lf 1071977666989375580))) (node (node (lf 918820095354028164) (lf 125358554284164) (lf 1728691) (lf 9150666030031676768320)) (node (lf 990879889489084556) (lf 184725470445649) (lf 70927023808625) (lf 98418103156768)) (node (lf 15503515811) (lf 69825498701911) (lf 3350935) (lf 90170289389594)) (node (lf 9076653869361316282518) (lf 13208400242012121219110) (lf 1134990678310223896) (lf 891809493577941018)))) (node (node (node (node (lf 1138823) (lf 990895282852692000) (lf 1138823) (lf 1138823)) (lf 1126004373065261234) (lf 1117024664285675688) (lf 13423149096)) (node (lf 10182981059645284696068) (lf 745551) (lf 13872528070710259515448) (lf 9372063014101892137072)) (node (lf 122608365609119) (lf 122609976631495) (lf 141304358969537) (lf 103363489366024)) (node (lf 1433647) (lf 53332690051153) (lf 3277145) (lf 114360216289360))) (node (node (node (lf 2617319431) (lf 936857585956028486) (lf 2617319431) (lf 2617319431)) (lf 17114325179) (lf 9372026984762365821102) (lf 1080973871933161496)) (node (lf 828750302635278472) (lf 1679501) (lf 8389566557) (lf 98417029251104)) (node (lf 35736342749209) (lf 1549291054145634328) (lf 3227913) (lf 936838891574001672)) (node (lf 131954281685166) (lf 141302345490653) (lf 3285391) (lf 130854501318766))) (node (node (node (lf 1188972292462395396) (lf 8117504250012521594950) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 141300197630113) (lf 141303419117745) (lf 9371657643955939688476)) (node (lf 6241361947) (lf 14966972615) (lf 141304358887615) (lf 122057804316766)) (node (lf 11208532131) (lf 12839366271999406669852) (lf 3326235) (lf 8781650052977196253192)) (node (lf 93696104730989123072213014) (lf 15369789603) (lf 12080734260) (lf 1153052355886841966))) (node (node (lf 1216014782356905990) (lf 12027736546106338197510) (lf 16980582645) (lf 1008923977697722454)) (node (lf 1302559) (lf 1080978823360118984) (lf 70927023743041) (lf 12617932964)) (node (lf 162730472685576) (lf 105784551419033653416149022) (lf 3211591) (lf 936833394284298266)) (node (lf 4362543129) (lf 16040911015) (lf 1008893187278503966) (lf 891816090647707674))))) (node (node (node (node (node (lf 286725) (lf 8781650062872800903194) (lf 286725) (lf 286725)) (lf 12416622745) (lf 16175128745) (lf 1135012668542779456)) (node (lf 927837190347636870) (lf 1035945575865442438) (lf 16443547861) (lf 1135030264822464608)) (node (lf 52228882915343) (lf 14698602707) (lf 70926621089889) (lf 122057804611678)) (node (lf 11879653543) (lf 140202833862815) (lf 3195211) (lf 96767761809440))) (node (node (node (lf 729663413244969092) (lf 8191291205416773091360) (lf 729663413244969092) (lf 729663413244969092)) (lf 139100905971869) (lf 200119438671972) (lf 13423345728)) (node (lf 10671562903) (lf 1679499) (lf 17114833147) (lf 806229004821676040)) (node (lf 122608365592719) (lf 1108007568553853078) (lf 141303956119745) (lf 1071933686255829000)) (node (lf 131403519221927) (lf 6510338081) (lf 3342685) (lf 12617908364))) (node (node (node (lf 11208302727) (lf 999913478297469008) (lf 11208302727) (lf 11208302727)) (lf 1441222253865320504) (lf 7584211025) (lf 8265096191712208519192)) (node (lf 1269787) (lf 5436465167) (lf 1153060609606975708) (lf 16577233036)) (node (lf 10625756967207516209176) (lf 6376087579) (lf 3244303) (lf 990888684172312584)) (node (lf 1482931) (lf 141302345474257) (lf 3449251) (lf 1071965572361470022))) (node (node (lf 7379454317793297612932) (lf 581699) (lf 2007251) (lf 1008916278297755678)) (node (lf 103914386186381) (lf 16040714383) (lf 9445881521099734106302) (lf 98417297702926)) (node (lf 1026913085091496068) (lf 139103322218653) (lf 3326241) (lf 891790800940744718)) (node (lf 1564851) (lf 1876195) (lf 15033524320) (lf 7674566188674247294990)))) (node (node (node (node (lf 286739) (lf 1071946882005975072) (lf 286739) (lf 286739)) (lf 12416524441) (lf 16175112361) (lf 86871619387416)) (node (lf 221203) (lf 14027399367) (lf 974951) (lf 9150548947436481200212)) (node (lf 88521357615247) (lf 761941) (lf 116061638510497148659695712) (lf 999920075568562268)) (node (lf 11879653541) (lf 8265145767599913156766) (lf 3178833) (lf 990879888347725856))) (node (node (node (lf 1122437) (lf 114361021792336) (lf 1122437) (lf 1122437)) (lf 8523358271) (lf 13503584177088541343790) (lf 131956428636256)) (node (lf 14429708439) (lf 1925339) (lf 17114816747) (lf 891811141637423112)) (node (lf 8191210140627843104910) (lf 8120967255) (lf 9482770504547611443392) (lf 7674539163777948139528)) (node (lf 131403384938639) (lf 6510321697) (lf 3318163) (lf 122057602990174))) (node (node (node (lf 13355835527) (lf 1071978768916922462) (lf 13355835527) (lf 13355835527)) (lf 141300197744801) (lf 16175194289) (lf 8855446045267516456984)) (node (lf 8043492070650799079562) (lf 7449862223) (lf 1153060609204125884) (lf 108863664783430)) (node (lf 123708011454621) (lf 14832853147) (lf 3195157) (lf 990895281242079240)) (node (lf 1482805) (lf 1153045214564942032) (lf 3359103) (lf 1071971069919608912))) (node (node (lf 1171595) (lf 125358554317000) (lf 2056403) (lf 9150593972437638709312)) (node (lf 121506840682637) (lf 184725470322766) (lf 2105473) (lf 891811142845382682)) (node (lf 3154452519) (lf 9298167940976811278492) (lf 3391797) (lf 1071934786035892238)) (node (lf 1564823) (lf 1876133) (lf 17046790270) (lf 999895883829723150)))) (node (node (node (node (lf 1138821) (lf 999895885037682720) (lf 1138821) (lf 1138821)) (lf 105016045559963) (lf 1080990369708572840) (lf 123155503644696)) (node (lf 5704687641) (lf 14027399305) (lf 2023655) (lf 9150666047623862812768)) (node (lf 122606352326807) (lf 1761367) (lf 141304359002337) (lf 720652915320291336)) (node (lf 11879653513) (lf 9371950412022486253726) (lf 3293521) (lf 11812503692))) (node (node (node (lf 1105927) (lf 1071971071530221648) (lf 1105927) (lf 1105927)) (lf 17114341567) (lf 9372026984762366017742) (lf 900806797093486616)) (node (lf 2214797321) (lf 14832771277) (lf 16846119099) (lf 135799216635918)) (node (lf 18144022470681) (lf 6510256153) (lf 3383707) (lf 7674566185375712411656)) (node (lf 105564995961000) (lf 6510223393) (lf 3195245) (lf 114361826902096))) (node (node (node (lf 1122313) (lf 999920076172542044) (lf 1122313) (lf 1122313)) (lf 141300197728417) (lf 17248952529) (lf 9372026936926361485336)) (node (lf 1286173) (lf 14966989007) (lf 141304358985967) (lf 135803645821008)) (node (lf 1008911880453079196) (lf 14698569883) (lf 3162395) (lf 8117504215927661133832)) (node (lf 1098981675520925874) (lf 1153045214430625952) (lf 10470121500) (lf 1153042460282191964))) (node (node (lf 112159649513604) (lf 125358554316932) (lf 9224480056518695862450) (lf 9372026958916594040896)) (node (lf 8117414157133615939724) (lf 132506252353737) (lf 70927023808609) (lf 936847139521822752)) (node (lf 15503581351) (lf 53332690001951) (lf 3375425) (lf 96767359156250)) (node (lf 4362543157) (lf 16040911075) (lf 864776899690758172) (lf 936845489851727898)))) (node (node (node (node (lf 1204359) (lf 999902482107449376) (lf 1204359) (lf 1204359)) (lf 106115557187741) (lf 16040943843) (lf 123156577386536)) (node (lf 10182981059645553180676) (lf 181425459019842) (lf 17249018101) (lf 76974941167624)) (node (lf 87421577519247) (lf 122609976533143) (lf 141304358904033) (lf 891789701160681480)) (node (lf 3154436111) (lf 70925010329693) (lf 3178845) (lf 120957286056028))) (node (node (node (lf 4764803079) (lf 990900781484572742) (lf 4764803079) (lf 4764803079)) (lf 12819226783) (lf 9372026984762097385646) (lf 1117002668952191000)) (node (lf 87971199107208) (lf 14832738445) (lf 141304224768189) (lf 87970326437920)) (node (lf 53328528793625) (lf 1549304248956256280) (lf 3260681) (lf 990882087102545928)) (node (lf 1080969475564880040) (lf 123710025212065) (lf 3309935) (lf 140750105968768))) (node (node (node (lf 1188972293469052932) (lf 8191291226307494019142) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 9445602264933595545760) (lf 1153054011731607728) (lf 8265105201110486532124)) (node (lf 6241394717) (lf 16040714439) (lf 141304358756543) (lf 135804585345118)) (node (lf 15235063971) (lf 12839492374438441811996) (lf 3440927) (lf 693632417336082446)) (node (lf 1515699) (lf 15504007331) (lf 12886040640) (lf 792718206342217742))) (node (node (lf 1216014783430647814) (lf 1035945575865450695) (lf 16712114405) (lf 1080981571735781462)) (node (lf 18144022454287) (lf 1080987069898670284) (lf 70927023611969) (lf 12617932976)) (node (lf 1333096278779019272) (lf 105785658228184424664121374) (lf 3227975) (lf 990876589812842522)) (node (lf 8120705081) (lf 15503777959) (lf 1116979578335592478) (lf 7674737332057157451802))))) (node (node (node (node (node (lf 155655) (lf 96768030408736) (lf 155655) (lf 155655)) (lf 16711622837) (lf 16711999657) (lf 131954818244720)) (node (lf 927837191354310794) (lf 14027399367) (lf 16443416757) (lf 1144037464077221984)) (node (lf 86441664369572614550798358) (lf 14430134419) (lf 70926621089857) (lf 120958896988252)) (node (lf 11342766217) (lf 122610245099679) (lf 3244363) (lf 103364831576096))) (node (node (node (lf 73733) (lf 8781587015776552484896) (lf 73733) (lf 73733)) (lf 9298023808194401697948) (lf 1957999) (lf 15034024032)) (node (lf 10268893319) (lf 1794255) (lf 16980599019) (lf 806232303356608520)) (node (lf 7010483411371519295630) (lf 6510272597) (lf 141303419248833) (lf 1152998479548645384)) (node (lf 105015240155279) (lf 53332689952801) (lf 3162463) (lf 108863463456838))) (node (node (node (lf 13355786375) (lf 1071971072335528016) (lf 13355786375) (lf 13355786375)) (lf 106115691421873) (lf 8657969233) (lf 9150539907251877609496)) (node (lf 10404368998033204142098) (lf 6375989319) (lf 1153060609606975676) (lf 12013928588)) (node (lf 123705863954589) (lf 14967087323) (lf 3260687) (lf 999895883427069960)) (node (lf 1532083) (lf 123709890896033) (lf 3187075) (lf 1153030365654286406))) (node (node (lf 900812294652502150) (lf 15369609417) (lf 2007219) (lf 1117002669354844190)) (node (lf 121506572230797) (lf 1712209) (lf 9445881521099733975230) (lf 98418103009294)) (node (lf 8412526037914533249156) (lf 139103053717661) (lf 3375401) (lf 936826797214531598)) (node (lf 1466535) (lf 15369789605) (lf 16107266160) (lf 891809492772634638)))) (node (node (node (node (lf 548883) (lf 1153011675298791456) (lf 548883) (lf 548883)) (lf 16711622809) (lf 16712081609) (lf 98966247473176)) (node (lf 10403111059) (lf 114912455614601) (lf 974935) (lf 9150593983432754987092)) (node (lf 105014166282395) (lf 14832804051) (lf 116061638510497148122693696) (lf 1071978769118249054)) (node (lf 101716168319113) (lf 9371954918371161194654) (lf 3211601) (lf 999887087602483232))) (node (node (node (lf 11074117765) (lf 120958091559004) (lf 11074117765) (lf 11074117765)) (lf 4228243487) (lf 140203907735727) (lf 136354475212896)) (node (lf 2214797321) (lf 1794187) (lf 17114816731) (lf 990890333439754248)) (node (lf 8191210140627843072142) (lf 6510272537) (lf 9482761497348356702400) (lf 8781343808202534502408)) (node (lf 1071961176731410598) (lf 53332555735073) (lf 3342687) (lf 130853696012398))) (node (node (node (lf 13355901063) (lf 990900782289879110) (lf 13355901063) (lf 13355901063)) (lf 106115557171377) (lf 141303419363537) (lf 9150593950447406153752)) (node (lf 8043618172539944263818) (lf 6375989263) (lf 2089087) (lf 108861047365702)) (node (lf 123708011454617) (lf 14967070931) (lf 3227925) (lf 1071960074534895624)) (node (lf 1387172460663054386) (lf 1013431976714698912) (lf 3383707) (lf 1153035863212425296))) (node (node (lf 1269899) (lf 116561924391044) (lf 2056371) (lf 9298167925027583557696)) (node (lf 121508719763613) (lf 1513271053890756686) (lf 70927023841401) (lf 990890334647713818)) (node (lf 6912548903) (lf 9298154428528259072156) (lf 3359031) (lf 1152999579328708622)) (node (lf 1368215) (lf 16443547813) (lf 1008889885857701912) (lf 891816089842401294)))) (node (node (node (node (lf 1204357) (lf 1071953479075741728) (lf 1204357) (lf 1204357)) (lf 138001394393243) (lf 1117019166727536808) (lf 131951596797976)) (node (lf 10182981046451145162756) (lf 1646729) (lf 2023639) (lf 9372026976508780085344)) (node (lf 105014166282383) (lf 6376054855) (lf 141304359002305) (lf 90169349832712)) (node (lf 12416524425) (lf 1843297) (lf 3342673) (lf 12617810060))) (node (node (node (lf 1006706695) (lf 108864269058118) (lf 1006706695) (lf 1006706695)) (lf 12819325103) (lf 9372026984762366017710) (lf 963880281621315608)) (node (lf 88520954929289) (lf 14027432077) (lf 2072701) (lf 98416626597914)) (node (lf 35736342749213) (lf 8120868889) (lf 3178761) (lf 8781370829800298774536)) (node (lf 1080969475564880040) (lf 8657838113) (lf 3211631) (lf 120958896668764))) (node (node (node (lf 22541666164741) (lf 1071977670210601052) (lf 22541666164741) (lf 22541666164741)) (lf 106115288670369) (lf 17248952497) (lf 7895918118056491204636)) (node (lf 2214830107) (lf 16040730831) (lf 141304358985951) (lf 120958292688988)) (node (lf 1008911880453062808) (lf 1810525) (lf 3195163) (lf 8191291192222633558024)) (node (lf 1098981675319574692) (lf 6913040483) (lf 10469531676) (lf 1071978766501003358))) (node (node (lf 112160656171146) (lf 1630279) (lf 8121131109) (lf 9372062987713613070400)) (node (lf 990895282651873420) (lf 8855446076609906966728) (lf 70927023808577) (lf 1112503467907874848)) (node (lf 8486285992611741450374) (lf 69825498701855) (lf 3440961) (lf 103364428922906)) (node (lf 8120639541) (lf 15504007367) (lf 1134992877333479452) (lf 999895884635029530)))) (node (node (node (node (lf 1335431) (lf 1071960076145508384) (lf 1335431) (lf 1335431)) (lf 139101174472891) (lf 16846282987) (lf 131952670539816)) (node (lf 2080579607) (lf 1695949) (lf 17249018041) (lf 98415687041032)) (node (lf 105014032031887) (lf 1108007568553951430) (lf 141304224751841) (lf 936825697434468360)) (node (lf 4228243471) (lf 53332690051105) (lf 3195229) (lf 122056797683806))) (node (node (node (lf 4764852231) (lf 999907980739330118) (lf 4764852231) (lf 4764852231)) (lf 17114325167) (lf 9372022478413690945710) (lf 1135017067461705752)) (node (lf 101165808427158) (lf 5436465223) (lf 141304224719069) (lf 11007000627)) (node (lf 53330676293663) (lf 1794139) (lf 3326217) (lf 1071946880395362312)) (node (lf 131954281685160) (lf 141302345490641) (lf 3252619) (lf 936857583540109382))) (node (node (node (lf 756688309476966532) (lf 8191345275000580702288) (lf 756688309476966532) (lf 756688309476966532)) (lf 9445602264933595480224) (lf 2023669) (lf 9371909845535072895004)) (node (lf 88521223397517) (lf 13893165199) (lf 140204578824415) (lf 130853897338990)) (node (lf 1017911383462019235) (lf 139103322218709) (lf 3178785) (lf 720654015100354574)) (node (lf 1564857) (lf 1053968771944571042) (lf 1638539) (lf 7305604285601620901902))) (node (node (lf 1216014783430770703) (lf 963883583378350214) (lf 16712114389) (lf 1117010368754810966)) (node (lf 52229017165851) (lf 1080987069898670280) (lf 70926889590897) (lf 108863665078342)) (node (lf 162731479343112) (lf 105785658228184424395685918) (lf 3260743) (lf 999883789067599898)) (node (lf 3825541145) (lf 9076870067985174806694) (lf 1134993976845107230) (lf 8117504225823265783834))))))
set_option maxRecDepth 524288 in
private def p15577 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13841c84525852a0be2265c47b099512ae255821a8a4700a4039429b8536226a28fc5bb0ac514762e4859e8a2f0d3c191c497064514561a383908a270d1c26c83bb0721140e24184c68a030aec01883ed04e113c603680410105139e24b84930729134e24b8493071513062268438897b07340b344a38b761562250c4510875108e26c839087e712f426084748727011c1458280871f072c0e48024870b0ea41da8828855f0ea43e842ab87f20a2414042a582320e32121c5970b4a0bac14d835a845b018c030820d017d088e089811703e50886016827082df05bc1f94149806609ca0a0c393054e0e3a09fc2a9055a0e3209ec0ab064104e6249823b0add04de24984e6826b15042e385368263078c0ef813081eb162c14e40f389221282010c5bf0a75005600a85eb004203cc0998223026e097a010c0f501e604cc0108135026f04e407981330a2e04dc21140218272005415782a5004217da09cc0150bd603d407981330a4604d611685d881eb03cc09987f701ea175409c8135094617942e983bb0412140207ac7f701e6005407a8133026e17ac111851704bd03d6079801501ea17aa09bc2af05560e440a4838a825b17242da40f3825a03cc09b813300de01b4157812905560e2c05682430bca17740a080bf0ba504de00a85eb026e03cc037813300da04a41c18243025a04f4449851f0bd2134c2e9413d89da222409dc49110f904de2ef80f3825a0054099806f00d603cc09b813b0c0a04fc2fc413b9126005415782ab027a1fdc1ca85ed09ee125c09d85e9091617aa09ec6010bfe13dc2fe8491091604ea09bc0f3112604b415782ab07221fdc2fd85f909fa1802079c12d055e0aac110813300de01ac2118137077603ca096c503002a04cc09e8385025a17ac28a8524825b04cc09e8385002a04b428a83bf0fee17fa096c0150bd6224c249848b025a170c2f4413f8fee14941dc84a301e617d2096c015026601bc03684f10a2614743028609027e17cc09685fe8a0704f4099838502761772278c13309e20e1400a85eb0a061496099888b07a913c644983b7111e180a245c20f10f908861c88422829301bc0368233015a049a09ec88f0bb900560a485e50442005409e85d2802b108c110814902660052211c13300de01b409488a0827b01b4099806f027a17641198127015a0cbc2f140158412005405f402186da128a00ac021002a006c15580a90c8508860a481330bca177444681410486174c0fdc0a5017d05260a481fb0bb90526245842303f604cc2788525029215442ea414984be05242ea822106c2176c04a85e08a4b04d42e944f1884604cc278850184c207b405f414982921752278c4231126082c104848b0fee17a42e984ef0bda0e04269c3310bc5122e24585d8884707ec21185dc894701bc03585010ee9108e29384230bcd122e0fd813300de01b409483830916178c2ee82330a4a049c2f480a50662174a245c13303f608b42ee424380de01b40f181df024d08b6037806d113107ee09981fb112613c411683850bd908b612185d883f713b4121813300de01b42ec838502520dc42f6848b0946177c11684d30ba617340fd85cf0aea09122efc06f026601b4052812703be02fa280c0d90f55090e2808243026601bc03580fb01e604da281c2f50bbd140644f83bb1126140c28085e70bd2103c2ef489f913e22862ec87f780de01b445087f701fa1fb2450c06f00da03fc08187dc913f04cc037806d070a04a41dd889309e217b244ec345020a031a0a4c0ef0bba174c104814903da098244dc08d018d2266119826103c6049a44bc0ad112b0c0c191489380d61ec2448c57d0b7e1512447c13300de008400a801b055601b444681290712090409386430bca05042e9488d8bb204fc2f2413b8bb204ec2e945f38c1205042f9488b86ca04de2ea81370bb122262ee85e909ee17b243bc23f087105e60bc81db10ee159a2e1c5dd0a0e179a0a6c493094a138a09bc1370bb903d61b2814d00de01ac07a438580de01b41c281288aef15dc2e0c5c50b85075e0e281d68403071410081d48adb15b42e0412d814a09040934129825207b409648878b9215822b6c5cb0ad915be25884e68a6b14d42b781da8ad317142b440f5844603d22a8c06f00d603ca237c493047e139c274846f034a07ca0bbc15b02ed13362dd855089930d340664461899a11842644697892e02a418183208433071c10c42638906132a061c46108da0c4a05ec0c303c602f212fc26303be097a327c6710d2e141c34c464b81da00c4039424b84b2092c0f94431806210c2324c06b00620aec03a46478c8e07b4274464789260c8423684e28c870294051838d055e0092194c3290c8e192c193864e86530ccc32483290c890cce19683330c8522160368084910702b41c48241064211b4273417180da020c042806300c202b411e820d02e10c0603583008b4716ec2d1456b8b9215aa440c353056121fe16b844b05f521f623d84a090f7007c00c8879832a018a2bcc5c70af121de2e7856e90eb02bc0a14873807e01f2438c19100c521be16b82fa90db171c2a0486b816e07ca434c5c70aa90c0615b807485ff0bfc14f830090cf0b8421e4171892a05c40f9486585ca0222218c2bb04e105261048149017d064e249843102ea0ffa0c2c193030a07ca1f9c3d707e5) (q (ReplayFast.packedGroup 6 0x14fc2cb491f89b2050241bc2c5106d24762be859090a7214c44f491985c60e32429c04b123121461a18570906f0afc16082c31032214c41b87ef10a2246e08c85ca9233172c0d5822304ae06240da48cb804e232a1ecc3db07b20094141828105b604f248bc01d00c924561a9812e9227152407a491184de09fc1878320921f0b242b841238246020a486c03f059601ea2c1c57d0b05242e2a488ce91d702d4475423981a208e4066417185be011c0b848fb805223ea484c2bd11f50ec625c83b106b9241e4368902920b07dc13d4903834221ca480c1ef035d23fe47f809686d70db41b58483094e11d247fc00700b123f604688d891f7039c03948f986060c4a47bc0c3084123d6081839f11a923ce2d1829c8537009c01b85eb0a7214dc2ab886d0535140614b850091e30c9c13c48ef852e09ba476c0fd0c8d23ae01b88d691d3039c45543dd857601d20b9c17307ba057a0b8c27f02e20a02473c0ad0649178e0c385e2915b0d0c46c839f10d222b2472c34511c70b3429841a38106068c44248e186b6025c46fc5530b492376091812503e5068e11e81a282930fb40a448db81f6169a458c16b007a0b1c18b88b091b303fc1a280c6916f012402581f28c0b047c3024555868603f406385550285159e1a180fd116e031a29ac01f02cd05f629a856702f9235e08183a511ab233c2a3c1430a3e151a469c02b00c1233e16788ce853703f414d807a91a3023404b48cf820601ea11cc2390955182e057860a919b02d443e48cb804217aa2ddc2dd0b750e761ce8358890300a403942078902081a278c2e5010a088c278489f85ca227a21cc1cf03360fc421c48c9862e09e2463c15d07ee0f7a103c20701e5231601181649187073c4488872917b043404441178b9606ac04281170226088c0c2825703791fde3fb8580840700b445e41d58406121c0ea44eb894a13aa460c303064121ae05c886a87330d041cc45ab86f615fe2d5857e917f00c403a48bd8516011c030438b89b20e2a45dc08d01b6031a45cc86d00f522de251854700f522d61fc827c87330e641ad48b3808e0092265c4510846096c1e184d9099522c629b857904f122be29888ad8b3a0d6a455c2bb00ed1ed632487b487eb05741fa48a9808e0aaa453c46d064522960ca81bc91470b7c026819b01110fbe12d845103790fa61f483ef08e922861a98422912f00b4023889690fb00dc02c4249849221f244fc1ab110922760c281bc91330c5c2d64647806e01ea2f6c1ab010d174616e827e87eb0f9c1fa83de8b9706ac17280868b93068403e45c785be013404444b1851609fa11dc4b10476086a2e2c105113a16fe003807a8b770fe414045b1809a0aaa148c29100cd16b601f82788b4f0b7c02680828a4f0ae41104171808205c224dc2bf05d9108e1708422891b0b84293416f891a05ba244c4930c8d0cce19c833284f7122424d41cf84ca09ea0e0c1c1039d09e613282788957071c255457385c617b2155c2dd0555144e170851283b717140ed45338ae614ca2adc5730ab5154e2b985528a9315cc2a445718b9215c2008c5c90021166e2e585b08b3316b42e845898b76166a2c3c5bf0b3115f62df857c8a63171c29845858b8e169a14ec5890539160e2c3829c8ae3161414e45318b060a720edc57103b5004629880108a6714cc008488381be01cc15080cc90e70b2c439448b8922122a09ec3070279132603784c890cb124c44140cf80de033a065c06f0195034603780d081a701bc069408180da02022dcc06d10c90226036808889c7124c27144eb892613aa272c49309c9033603780cc80ef01ac03b407180d601c2274c49309d1024e0e5809283ab07140ea43ff892a0ffa0afc1c902bd020e036808280eb01ac03a407380d601ca18fc497063d0c8624b8320864b125c192408585ca02121bec42d06fa16e42d5c5bb0b55225e1458062912b00cc15c831107de09d2301c34b0c05224e14b8220911f0c5c14e82790b0a17242bd488d853e0a9c1b541a3834607ca2dec5ad0b79222e1f283eb08e92226268842c854b0b8c1a383bd0549221e17281ab087121f612b86438086190a43ac249035206f2321c04503e507fe0ff81788a47009c32140ed80d60af40768522905302cc2cb87f780b214fe2b9853e8c970ecc3da464381660162034c19500cf019c00980688c1302d41d6814482d700f42f5416382d600640b1408580da012c0d680848c0b04740f94603869211d2265c3510995178e0cb81f2899714ac265852c8aaf17242ab45638bc6158a2cfc8870b3d180620d841907b20ffa24ec49d0a5d17fe015819102d517f6159826e8bdb01b41a981210bd917ee05e86168bf300f42fbc0270bd517d601982708be70d1c1b54525856614922f6c0cd003a020a2f5c0b500b117a618184748bcf127c0f945e5803e05922f1c5bb0a791786186835a8bbf137c23a45dd81fe0e9443a4575857215d22edc29305f515362e4854c8bb3115415982fc8bab0c4418785588b9f00cc13a457586d20c4418785748b9b125c44b45c388960bda2a7c5bf0a9d0176013805c8437071c10d45b588aa0bda2aac5550b8e157a2c5c0410052018a2b2c5730ac915d62ac82b08adf125c44a4559883e107423a408780da021a2a8c06f0561150615a83c705f114ee03582bd0c95108e1e184228a4f) (ReplayFast.packedGroup 6 0x58a496c497015a07ca444c495125911a6166888887b311a41ec456781b2159a2aac0d90aa9242e165890a915b0afc492487981b222b20fbc29910f107060fb81c092ef0f0c4bb4899859622624bac2b31309215e165885680ef0af403b48a18222228249cc2bd12e924d601889388adf0aec49a441d815215ba1fac41d07e904f624b813c85f70b4c14782fa935b0ed434549ab8322019a4d4c34106f5269e259842090ef21dc21a49a585a60a3c2a045338a66165a4d1c28b0441206614a881893430f1417b41cf857e073a4cfc34d01d20dba4cec11106a60384066499b800e15842a6809693330e9418b82c706f511f61dc82fc87ff03cc231847d07fe10524cbc20f01e52656016829710f1264e08581f293230b14427498f876a25a24c6c2d304fd0ce6348833911f9262e06682a701052626160839b05d51a461608690930f00dc46745c385ae170a47ec0d711f923fe121853f0aa623fa468c0d711a11ef632487bc930b0b4c14382fa93070aec43f498185861114176443985260fb421c497f807a23224bec02d051609ba493c2c5124e24924b5c2c51249238e16a82fc863f0c0c18f48d58682238a2b6c453052a0acc437443d8206235221bc2d512d50aa621e82a9086d07060e0856d0665232616388c888f301bc035806d12f9070623c81c08a431484105813a92fb1d8407e877292f7030c1af497989860db20e9c2cb03a5080624382009107002c03e4073821a037c4418073003a0a7c041497789ba046c1c8497581e225ba4b9c3a905dd25c602680248ccf0b3c333496f805e01ca4b6c3af05dd25ae1e082f892d302c40a1496782be00924b2c3b505d1258e0d5881a92c3161c2c8435986b201624afc0370bed19a627e86688bcb004c2f2495d85a60a3c023828092b7126c465c8cb0b21256601483008b9314dc43685c891f70af447d410b811e042c066407181d601c21bec083110a03ec0cd837c92af0b8c041495587360cd2139c02d04e5254e10280c089830b940d584c092a30b0c22282ee8b5b0b2c2d645f5876a02d44974439856617d20e9c03f10da15e421c807c82bb05940b1815d03a611d2485c899007e242c2c0494f856e1c22433c34301b2031a1d9c3b305d516b62bc886d007e16b403d831510cd073e01e81ce896f12dc212494d87720be24a5c0ad0641252608685a6928f0acc143826e928b02a4116448389060c4a4a1c1190b4d084e04481998426066c0cc49418b4e0e0c313493f851217d249ec3830c7124ee15b848092730aec13749378242034a49ac03104e90bc6291892105e124ce02682df04fd22d616e88b49263082412e492f806e0b14265c4cb00b12416009853491c30ae413a48bf876a0baa45dc02302cd1a461d382ea8c2702c4309468f862a1a3616585ac8d170b141754667820a191a332c2b904d90d7e1af8483098918f615e80f100e512fe0e381c50c79127645d87a6865b12fc24e40a78cca199c19686628147029c05180248cff0b1403e463d81de095426182268b8b163417644a390d221b416785c48673128c2c9432f86720cbc31c832d0c790cbe198832f0d050ce633d8637067219fa03fc2c500fd0cde1d0833585820bc2199c47912090cae15682a7092a124c21a405b806e016a027c04f0501014e029838e86530ca41998335065e0cac34743358d1a0cd43484333866e0ccc198868a8c87190c03248bb862e1eb245cc2c30a61128626c84a0915f24a4177486781f60e3242cc341058215c242bc03f039d215611e81ae909f0ea4175429b81ae0a6a41cc2b705f520de18b833a80ef03c403b482181c613220b8c02d051605c240fc34311750e6618683988b4b156c2d24279807a09e2254c353019d129e25384a90561207615c82b09037013416f888490330acc11047fb858a0bb42a4807c894b129409b47f1868e0b84158474d89b2219a398c91d09351c260178074822f113408b4327864e1c22395c3bb07151c26324871a864f22fc19345eb876a009c26585ea864f1ed419387b30e0f009c15f83b502d6132e49082ea864f1ed441b832709961d2c39882650a761d3445583a9061a035406f872b068622ba09fc4d907aa04fa265c3270f6a132c40c853b004e213c45583a9061a035406f80b30e0e1fea265c3270f6a20dc26547078686023447044cb807a20a426545a3807a148a265c03d05d6126c1cb84cb004e02cc1d483a10766016440d881d104214dc1a3857904f20c541c58445103d0e2e170838a8997126c175803d07520e841d98441088a14ec41c87090e0e216442a8857004e02cc265811700b203ec3f88359917214da14ec29d0b460d62496c49108250c9e38d83270f6524ae171811901050c9e3d287b5106e0c9a478c11902a91fde23884208c9700cc1f68274864f1ed43fb83270f0e00f401387b50166016429b80210af2164413c82eb062e0e5c32587b90f7a096c0888154864f00f413280270eee023405980590a7214dc010854d002215e42c8815904f20bac3cb832700660fb40c684bd897a026a3fbc03d0fee1ddc41482eb0f0e038c1d487b68fef035401e87f71053009c41447f7807a009c175892b11e20cd43fb492b9256153404680b3012d24ae01e85390af6016419782788a9315242cb49298a621632493c58d10da191a492c3af05d5248e2c682e89243))) (q (ReplayFast.packedGroup 6 0xb7c22289fb051216d414083f1076a254412c858f0b2a035409685bd10aa066c2e380ad017a0c84182830306d20f3c31c436985720dbc25b866484b311144a885950b2e15942de814311462152108c3990bde16ba068c9fb0e3e0424213806d0daa1b4c3df828905be01342da828107ee084406a80dd01ae1f243bd82b9069a2074210846d094e12cc1b5836f01a2033c1c1808f1181084601380af13f604243df82df009a01b414485b511b60a041fb83fd0da61b5410887c904b20c7418d80bd061a0da4041824b08ae04941c4818507e50da63e487cf07aa12e432284830ca109663e489fb02121efc16f804d00da0a242da88db0f960b341a080bd079e17bc4798398842327ec08487bf05be013403682890b6a236c14083f707fa1b4c36a82b904220c7418d80bd04b21f3c22b83bb06d1096616f804d05120a042da84430b4e03ec090838302861dec3268561011a10042a684d7012d08464fd842702121efc16f804d00da0a242da88db05020fdc18a86d30daa1f2c16680bd027a122448c81430ac2157c2ab858511fa0dec1bf877b067e133c40e81d7134e034a0ebc4570572013416f828905020ff42da811f0c0a02b40c2849f04b20c8448882110a52119401984c303ad246616f806d01f603fc3bd834d01a6269c40e44898f96109c3e783d30912134432948db91b60eb43e448db872e0a2414083f707fa1b4c36a82b9074a1f2c18e831b076e1f3c22b836984960cb423a84a706d112ee46d814287e707cc24f841b0a5208441f683eb07e6075a115c3ed097505e646280cc828b05140a181f9045605e22e0c8591365133601e895a821319240848a230b820634369878b0daa00cc1f688e1061e133406a80d70f6a1dec0ae8217069a231406844cd8066238418589fb0e3e13343c545c182121f2451183ed0f1606344fd871f061a0374266c027015e058c0e6809d099a14f40b544bb80660ae4138427b86a6048448c4109944a288c51389fb088a0b241328079076a02c4174858f0b1a16442cb851d0b0e159413d81090e4109ee4fd82c904ca1114174858f0ae20cfc2c8858707da00cc34f86a3031a01b4470830b061e0cec18a83170e460b8c40e81650e36056c0e8815d11ba12b41ca410981620ed406e830d0732276c0a2814306ba0cec19e81fd0456028408484bb097209ec2e0855c944f289450ec03d143a17da512c9fb14421c52511c79b13f6288438b44b787c212da510c03d143d279e4f3897e943f148c50ec9211301135e185866486d3180c15c83bb06d214ac18784d708e9286e1a981210199286613283410b07160c4bf49ff897227fa2d7c8d50b390e3e016838e8ab7156c2d749e78afa279a503c0a9064927ee02089948cf71a1c244867a82470b8c09141bf8056284207cc1bf01f203324c6c4d10f45219e0868a06843b034c06680e1043506fe06980cd043a06fa0c0c18111891f862c4833c83130b441ac4181831206040f945bf81fa16fc433428f808e0a3c4c6452185aa0ee44fd448b891614840ab43ff81fe1f821e2c2ff14260ad41e2887f07fe180250bc2cf06b117ce1dc85f2942b040c4864a0f841e02fa4f1c3f113c506960d28a0e942712542488418942307140e481609407094c5014a0f835207ca09dc185037103ce09d80f308fe0dba23ec2b508f9283629f887c899303a446284c89413115c5044a0b82c606dc129820682ef012c0bb4a0984a606da452c25b08ae2292503c0e102a1281621082b09407063422b81be940309440da413787f222d4027843510ee0c8423681368507011c14149ff888610924fec3c7056a0db21acc03706b1124e24982a893f70d1c2d649f987820bfa4fbc251037d26ee24884930a5916ee0ab80a502a9136e22d83ca80a3115c16e83f900a2013c26d818480a3115c02843cb87960bfa028c2dd07f216ec20c804f00a2127c0f984db8352136c15445b5809a09fa278c34d01d20db225ec2b5078a16d2255c3a5139100360068159097908c6020817480bf010402f84f0843f08c410f84aa90e3038c1a689ba90ab0b0c2154175805621c2038c02f00e1037e02682df0502206c0ba885480e7037c03949f58166036c04b448d877a0d1c246498b85c6046404440df8026005c08680df131527ce191839493e30ea44ed8923888a0b0c49149ef923a23224f6c3a9068622ba4f5c5e310d6019a4f4c10d1041279e2c8833680bf00ac05c805e91b3155c46c49e5859214c24f1c19b055127861d482f293bf0fe414249dd88921d324edc343117124060f6890093b313641dd852c82cf07140e4816693af0ebc42449d583de078405f49c9862e27224e9c4cf0859259622282c312c9274611b81ae914703ec45149bd85be26f20c7c2e30242063c069489b81ae226a4e7c343139d167e0a2859f06b9273e06c835a939b0d0c4b688b90b19272e28987c682ef0fec0bb49c981fe0d141bd49c781ce0d3406748558b4e215440d4233834e021c11981ba918b005c46249c5838a07240b441238092048a4e1c5b9003a034a0d1c04b034527060d38086937f01342d38113034526f624a8497009a0a124ddc10d019d07460c481d09373072c0e380d0936f0b8c0908082936b038c08684c9031f0074041405f831e017a19ac3a7066926ce2c7895493630b8c08c8086935f0b8c04441d183a2) (q (ReplayFast.packedGroup 6 0x100c14144f98b1a1a42246c6910a92233a240c2bb090110a627b84f883070ae42144177830605da0f2c9bd03c911f6132890e871f0ad41c7417185aa11f204ac09502e1046e08d848c8beb004c484437d80b21bd20b3c2cd06f905760b3815c8bdf02c419e45e188b225d22edc30d0bb6237c4fa45db875217822eac8ab01aa120a2e6c485062516fe01383a9016624ba2dac5370a4516be01b85ab834219fa2c9c03f09b20b8421d843503360fc44614489858a12222bfc2c7007a12ee1d084ba83930f040e44531859e21b4298800b119d158622288548abf09944f244a185c2128221bc2b3086d119e2c784670b1908ce176892110f9014614480508277227c02481ab089a08cc09d453f8c921ee2265c2bf0995120e01383a90166120a29ac2b3052621fa294c2d908b20acc2ed446388e2118c189450b8526170a282c2d3050e15021bfc3611269013e02788c082a7054c1bf815487970a6422a83ca89f72244346442f885e08fc2724019803e006403144f989de13d433744f3874a25a2278c0dd11e9137601e897f09af160429f8522897727bc17544b7919215fc4cc448987420bac48e889889070c3447f44678aae21b42df446585b610f602382810806018a21bc295086d10a614a838e87e703942b9438f85aa25321c4c0bd0c190e0e0358935047b175411e437f841203021b7c2c3109d0dae072896e86d301044d74365859e0c5c2d5868c86b711fc47c4335866a0d6c33684fb0d310d6e27c850b0ced0cd6283850509e619c2183c7b701b61dda130c34707161734289423d85721fc2109c885047a020a0f9c02b0a6a01920f2c2df137d072615b88e281570c1c055809283830b6417e41bf8e62073a095c033037d034602682df0501031e2ab80c68197152448140bb80da07240e58970812b01b4109405980b2025409580bb0d661b9401781be8177032c05d802907b902ee0e0886d03ca02ec16280d10d5e00dc0f9864681a3032c45581c100d60b140e481cb04c2039419a803501a10cd643681c7039601ec46780fb01a60d4c385426181761a9401b88cb12d507060f285370b1a07044b5895f0d5d07060f280cb052e119c23981c083cb032c05d81e480eb00a403a41e584c201dc37540cb81760b1435b835b00de032c06a83350abe263a05dc2c50176192436b81dd86ca16344b5414d858a2142093c58d135902ee05d8077057a1c2437d40bb83ca07a4062812701fa07740a680bb0d3d05360a686c0866b21b419a436590da21a42df435b81f6071c0e586b30d6e040c06983530db50cd6323807b0d3e00d41c740cb83ca07a40e381cb019624544dc41f3919e03ec0e381cb0dde07cc38641c58b1a213a0dfc18d142105360c581be812b02540954145851224ca095c6490d75025602c80950c920514095828912660ed44a041458256013417382ab00121c3a095c6cd02560b9c084803d0db61b7c2fb81ab0a6e00842bc8591039e126c22383f108821d34370412b93f61a7a068c0310049025602c82e703ca07a41b880950256172c2d380d101fe1bc408486ec81a3169c06889fb03ba07a405dc0bb015f02bc30640d193f61ac408486ac812b016406880951312163c28e80dd073103464fd81c703960d3406880d301aa039c07d83a70d3e02bc0a1851f0b261a4204ac05913f61abc1d3837105ce07740f480af01760f3c30a40598d8e0254379801500b2084c35540958de6005402c86ab00520cd437f81c50e0a05340a2839703ca07a40e381cb0dce04bc081803f121a150c28e855706ca23f421e86e9012a034c4e3833f06b61c0a1b2c1c70396035406b80cb0dd10cd60e481cb116501660e287050de61b1c0578027002a07240e58031004a00d402c85390042155c2c888fd13121ba4484870284c3039c0684259857e00f44658924844f009c2fa41c5838a089a0c7c353031d089e38186f308ce077423981e9062602fc1868612842701041c741f386a6034a0e2c14503ca07741dd8261028a071c0e286fd03e6089c07886c683e70d9445586c683af03a406841c1862624d20a6c6f303ba07a40e280bf0162183a0a2c6c70dfa1bcc0ee81e9028a03c415e80d109021ba435580bb01ae182a0a2c6f30e060ebc0a286f3002a07240e588ab0062009407280350dd2023402086e7058a159a0a2c6f303ba07a435580bb015e1852068c34d137102b602682df00da16d4140813d07fa259a02ec98d0f3d00ee2af8142807314bc295849f09ba07ca004c10913f602b438e80ad01a20b0c08480af029a0ed450f82eb001200d4005803b0072163c2c685910b2e22e42b580210aca0cfc02e82e3028a035406b87790242084c0674145876a1b2c3678144829b042405680d1004e02bc22289fb0f860e9c19a858f0b2215342ab858711fa1de405e8a1f000e002c42c87c105721ecc0a684ed0986267c185809b03820cf20a6c7c3084e1f1c1e984d109e2053432940ad81a202b40eb80b104b20ed44a885970aca12ea12cc9fb01ae169c090871284230a2411541d7815a03444fd80bd076a1c8c05881d70e420f3c06e821083af27ec05680d1017a27ec39189650b1e155c47e87130b2a16f434f804d05be26f422282c305120a041f88429099e13442d381d70e4d02b606880ad13f602f405782df051216d41da893d0b4d02b606880af009a) (ReplayFast.packedGroup 6 0x136407d84d6829b00fc0a682e70ee6242c4c8879f0b1a0b841a9886d0af216b4439885707aa066c1f889dc89c303fc324809f0f41135e2bc868f072903fe324876101fe19244fd879481ff19243b080570996192426b87950e2e06ac22682bf04ca22b42c7858d0af2073c13c83f1062a0aa442882e70ee621643cf84d901fd135e173879502121e82265c6490f3912564fd87aa8927283c130449184ca0d044898a1484870ebc18680b10486154c001413f8b8a04fc0e9440385c60d4c061846314090e4605e80b10c2d0e2e26c8593055a0e2c1c8831501f609e4448890c86570b8419584d286ef00fc465425d802e245a115c03d119505d601f848d03a60b843e840578c921e240ba825d089a192402b871513f60a5c3af86a507da08ac449878d053e0a8c34c899086eb065401683ed02c909760ba805705ce0ddc32486aa837f1254248841682eb19243c24019805a0a5c1f6819102ea26ac00c801b120a08140514175852e05d204fc9030a92260202dc4950925015e26584030c921a941ba809f089a0fb401e86bd0d721d7c244878f00ae111c3c984d90cfd015e226818d007a126c0df861f0ff6163402d83f100ae066c2e284130c2e06f426c84e1141624c204fc40309960fb40c6803d057e016404f84470f2609741f884d7039d097617281ab00da1134444888708260aa4156851909b214443c7857504ba1e321bac64908060dd4355c7911302163443689030ebd0dd626582e706e91a9632487828cff16d42e2c03d10da15e433f89e3039d15be46e8088885f10bc2c944cb8f0a132c2018807013e111422388170c160fb42b781d909ba20522d2c3470e55027e04f84028997100c01382e70995146e01381ff875207fa265c1f903ff02cc265409f807a20a424d407b81f6048440f866080b700dc162858d0b2221b4010807d00f6016c43e819f033a027c0ff44038c921e221bbc9fb06ee1cda147c4850bd10a16147895d10320be420186970521027614480d107ee02b204cc5a51135000e04e8003013109761328341111d072e026881b05be066c0e58284846b0afc2d685c4841708d4105851b04b9180e22287ae8be703bc30140f584ca03d22edc0db0bb512ae16384aa877f0b541df43e787ce231a182c3ed127d06b615a85f282ef06b40bb42f9852a0be2166c305059900e64dd80388b270b2c2c9413785ba04da34fc445139918064a0893284c3284c30041d987760982004c133001105fe082866082f705fc0ec817a848b00844af41f583ea0912233c46712d91a660e9858c8d230b8c03685a986a216a2258c047096101fe0d0807e8cef00b4150834f0442173413746718ef6036c3e444a981c215ca250c0e1022212a20d4c1a9094116064bf8a0d0b010cee15f833b12c20baa114c289116907e640983a9102105f63c380dd0f6d02a605480a50729022645b808882db08a40b681f902f90be601685fc854f0a9c15082f88c070f244bc41318262030213ec497092a09f21efc45905260bfa1a5c30b06790d2615c83490696222c1368311054e0ab430183f707be007c140466f806622541f683f511c219b63018559861e156440e412f83c6077c097439d868212e41ce450381ca22aa1c3c4a70a050b361c3894a810327a4086801d01010a761a082cd0539199e22c81708a8711340ca887500c50a0e0168282818f199c0828345011a031c2a140bf8532260a051c0a3017d199614b822a8cc319243b8447f806e287a09dc2e5027509c6159829304e106060478180859311fc4cb406380c6011402189ea80c70184031818710d503d616480f48aab02342aa465f85a203d232ec18d02c5196e095807083970fc42b041c7838e072c1a989368c8b023432245b393120d0449440718df216cc38080590d8e01c437e4659888a279a2d9c4390df1166e14c89f885ef0ad417b402f82561be4363802f0b361034508412b8c9204ac360451585c60ef408c8514835f06bc4d8459b805e27121f1c5b30b360f8a1bfc93b0a4a0a541bf40eb81d622aa32bc2ab00260a2445a82a3083e09bc13883031115194e40a8653102511ae206840b00310dce25c87b0846711ac18941f1858a08ca0d1c1f10345012e025808286e30dc450383728ca70e7c1cd8810870b0e841c24651853e0a841c8464d857a1c220adc15b02c90dde084873286eb1e44084878886e70dcc1ba865d06f219821bac37706ea197a1b9c6590cae0dcc32d4645804e0c344fa44658b5a14da01dc0fd094600ea141c4650505184e143894706c20be21b2c103073e0d041b245d98c921e922d4c41f05610efe1df85d88acf00f441444f38206235c4cd84f28ac7040c50b44b785961a342c98315085f0ab41c5414d858a03f42b3807b001e05342a1427b895a138a07fc3d504f503ce10580f2800f0e941a280ff058e272425b85a9000e23621edc3db02bd0bf61638a18828703642aa80fd0006050c2b188cc83bb0b140ee414185aa0f0408c8123010e0bf40a0842f0645183e2ca884e8bbb03642ee460d9172248a2adc81f0ab626a22edc08d0686009c2ed460b8f620aec38488328bef0a4c1c7457781ba120a265c03d099513ae2d682ad03a50bde1dc82d505ed10be236834f085e0e420a0c38d02820d442174333847e13aa122c2450aee0cca141c047051600b410180630d2e)))) (q (q (ReplayFast.packedGroup 6 0xcfc3898873121a1a343938111033a067c18a80a1088e12e41ca8107099e1574286850f03fa076a02fc24303a6196c07f801104ee015c32482bf04ca022c19889fb0316017c1d482eb0b1e1474096857110a20cfc3ae8111114205ec186844709720d7421280d507c205e2198c71112361c8a12ec4470e4d090e07f801104ee015c32482bf04ca12242d9808a83a7074c0088649057e0974198848904860ecc3d682750c150cc60e980ff0c92199438c425d8c921d8c0e980ff057200cc008864900da01c4364820a83ff01b415c80330d46082a02fc76b0dba017a0e9c1d30c92146c3d541d381fe0fb4008864903fe01c436487ab0e320ea44c88191052e224c13984890b2a163414f82a30f5a1664436857903a621cc42b84410892066c1f8860b06e6105c164825c83ff004413b805701fe19240ff422f8c920d2a0ffc0710d921d8c02f871882f71dbc371805e81171b6436b876900be1c82008c27700ae03fc0ff8331031a05ec11782310c921c9401f80ff057e099401983ed11c20c2c29180b3004e14e41ac854d01f60014008808b011a20843c042318cca03fa117c64904ee1db418c857f0fae0ae4191417b81fe0cc40c6864903fe0afc13287d307520bac2c7858d10da15e4118848910e6243434680a1045e2144083855d0ad216fc0bd8725052e186a118c2bf075208c417543318c9207fc3d742318c92164401085a3063107fe13b805704620cc40ff80ff06d3199404fc9810b2200842d1809e83ff08c413b8057066203fc0ff809f003f265400f837483ff08c413b8057066207fc2df8368813f192404f871086630cc407f827707da0ae419189810b1a159c4fd80ff031a1924132872311ca1c4c46289e8866327ec4c085910042168c32482650e4227c419887130e4612a438d42318462192404f8762867b192438c423181fe08c4324833c842f038410b80ce84630a5c11841ff804e07fa20ec01711750f8e18685ee855b0b841ca82ad087d0f5e22883c308390c6639289fb0ed909d628985a501f60c5427d890c81ff0c64324846504ea119432483e3063200f413b80ff06120ef41eb87a1089a1172232c3e3063200f4184827701fe19243b0891b143e1e821f1c64907c61e7a22ec5b5083b0b842754411807a1f6c170840f88ca148a191c34700da246c1718123054a145419182b083ff19240ff876886470c8c25687f687c715fc18c41178cb61b7408b87d687af288418cc649061209dc07f871713f61d8401f81950d7e1b0c362865b052e26541bb861b04921e84312844513021fec2c6816d0af20c6434643698c920da211cc01704710666040819910e10d3e226834e86ef113432d8195005a284c2a1434f8356016c08b434b89121c8a19eca210e310cc615f83a905d6163413288d486230c441f2866c861319243ca425d8af2215c1f8868d062a0b8414b81d3087e133c26f850d064e0cc42d6825d06be18fa12ec29704e6222c206825d06110c9e150834f1116224a13cc5bf0f5509d62df879c84b3009c2b14243807e20a2105c2e5037322541fa83ed0cda09d20bac587067905be15f84ba827f0b842d4400d81fe0064006412790da15e42d6887310ae0f540cd83f1019711443a6400d81fe0034324816f0196049c4c8858d10da21cc0cd8719089a06340dc412781fe015c00680cb02de0fb4456858d10da15e443981cf03360fc4093844d031a171420981bd1416082a093c2bf00ae032c456858d0af209e40b7892701f603fc0068649075e127415f857904f20c540e782e705c2049c09f416f80ae032c15f892500ae19242c8802100ca03fc006864901960fb42c685790b1e0afc13282e702de06340d5817507e2073c42c88510e461c4c09085e50b7105d60d5818d089a0fb426084130546282c193416f8c921c642c880210bf2015a093c3ed084e0b9c22483d50c4e18ac207841107ae18bc30e847707c605ba065c0ff001a192402b80cb0ed2090c39081270ed21eac22683ed11260a8c0ba42438c92032c3b48057135a1da41bb80568197192424a80ff001a192415f80570e421eac45f83ed031a11342c685910af2161c0e783f1110e104c15184990b9e0ed405a834a801b03fc02b800d08ba107423c83af0196015c07f825907da1c940c880dd02c60734121447986d210763b68a1d00321c421b4c09f0fa5032e065895080cb17e4388400d84ca015c17380650c9200341d7825908f204244a8858d11aa1eb2032c057001a0ebc07f845d05c60afc13282e700660fb4255844500121a7c4a885950b7a287438c8775052e01040c8812106a609cc0328369083a0e540cd89d28957096423cc72513f61eba006c0ff08ba015c17387d300121eaa002c0050019117615d870884570ed411582ea81ff015c07f864908ba12ac23c851086770ed419d876a88f3015c02c83b5057e0bac2c6886d0ec2243423c84ca8957015c1da82bf01fe192422e82eb0b1a16142bc805900da0b9428c82b90d8a1e7c4bf84ab0e2e1dcc016829711260d3413783eb0ab11466036805700b2132e15c86c5047a1c1c26587168a231d84270c90b0f3d117602b864909c21e821ddc2b9112602f405886150c2e0eec22e44e189c2027c3b044e185ce00243ca44cb805a23ba19dc31701620cea0a6c5f5113d03fe02b864901fe132c0a684e089af) (q (ReplayFast.packedGroup 6 0x1a01dc01102ae07740fe803b019607fc00682c1057620f40208741109e165c2b285dd0bb21fcc1b5882a819707fc02b403b8022055c0ee81fd1022210c1cf83cf008220440c387428023055c01881dd03fa032c008803b0fc6242419c87dc80770044018803b020604bc484812903d104be105800d00620ce448487f280770e84160803105d622ac484858d01aa128c330401190221fa41d280111076082c3a180b511560354073803b0fe9032e0ee81fd025e003408d822710261fac1e7825501961d1212ac83d051609742228680844f07740fe812f044e046c1e782890c4d089e1a0800d0fce015c29884f8825f07740ab81fd1022210c1cf87b5079e140c09741dd83ba055a10cc4dd1075077607585d882af07f43d482c102ae1e141d381dd0e3200343d380b505d6163443689870ec609ac2fd41dd801a1e9c12a81dc82af1ea40fe82c10bb2182c11382750742055c10c826b0f560ba41a0858f04f21c6413582f084f30b04005857082af1c643b1815704f108661e4821884eb09cc3d442278f5209cc101c203008e0a2c01681ef053e089c13f4273801a1e9a135c5b10c050976454884a84ab22a4301424387e20342120c00d0ec907a6058838883cf0b1c2c1405383d2079c0294235808a09820e5c37b062a072a119c2dd13bd08c622f8232844f10f4113421587221c52087c657026d033e0878215019d0676145819c815b0c1414480ac832f0d844554187816a02f430a416f8c8a237c1cc4157879203bc12a84c30b76055c297820f018104be094816f0c31018609781fa80830a5c218850100d600b4020858b00c2061c0cb83db014508be503867c83bb0a2c0ee819d85720674293422b805a011c1458203128a1742113c69704e507f6422800d107e1eb40fe87ed001a20fc14480310576082c3a3826f009e11fc4264219857212fc2f982551376067a105c2bb03dd013e14483f905ba013c11440bb80620a2405d8431126a24cc1f280c3034507fe15d82df0512013414083f7060a00c405641fd809a0aac06f41ef912606760ce897c81bf0a2406f41dd879e0e1431641db84f6138c25782b0822b0cd408a81db0a1213f434d41db822a0cd433a84f50ce5033e07080ce820f041c2a8821883b30eb41f141d386a20c9a03dc11900f5070e1a3867683730a5c1bb41a3892e0a3a0bfc1e702fd067e1448348833b09ac141417f83de068a0a0c943028105ee08c89f282f318a40bc84290cd105e6343868509de1a0a0b7c02107fe1f920b6c10d0199046e32983a713ad045e2368320822b0cd4327869509ee19aa083c4b5043503fe41f83390fe5032e01b848c81430904252409f8bb61de2032c2c10736156a02fc0b10aa90166162883d08ce1fca01fc83d03ba1fca003c0070fe90086081817e8023242c408400d807e01e4006809f0c92004401f800d0042089c392400d8462003201fc021001a03fc324803f06d21db201fc03f004200440998649057e0b9c115805e807f1924010860301fe00cc006801105ce00fc33283ed11c20c2c4c085910b0e0ed402c84cd016220dc391405982660eea01fc6490042180c006801101fe199426687248043003400880ff057e008401f80590cca17ac1174059804200fc00680ff112a00cc008813300b2192415f8277068e0fd433283ed11c20c3c0ec8065088e17ac393406585c200fc15f82ed0ff616340cd886d0af22434346885701f60c541f884e70bbe0ab2010c00d057203fc019801102660164324866507da2384185802100ca01b417281ff037200f40b786dc80cb0044324833a8043003407f803307da238418783f50c92004409980590572225413b81d90042111c3b786e30d2211d2010c00d01fe19943248011057e0bb42c8802100ca003407f82bf0c920044099805905da164401086650bf207fa045c06d057200cc105400d84ee0044099800c80bf042418c40118c920afc008842700be0284065816d09360bac223839701160d1c13a84108117017c01e85b500be0afc0b682eb072e032c04586490936110422387d904ee015c0e9825b065a004407f83f50dba028432d85c509aa11d4187803307da2382065c0a10116017c0088649057e05b424d82eb020e11042238397019626443ea40cb85c20e2a050c08b00be00f40e9865b0022109c13b80570c920afc050816d09360bac2208447072e045c48d876f0236096c4dd85a50a26276408a849f034a24b41fd80ca822f045c3b5416d8ace017a050c82905d60abc48d884f0ed1022e2bf805f81fe017c332864904ee015c02f808b0e460ef4324827700ae00440e9805f01161c8c19882e1068e09d412e82348117122400881d30c9205bc01a889f132a1c4202fc24301fe074c13b80570c92017c01f808b031605e405087d5088e1fec0cd8a010f6d028632480ff04ee015c0e9801100be00fc045818b048605e40bd8991075216542c6859910da15e4439890d0d1a215c0cd80fb01420c5424783f114020ab423084cf04761ef422384b90c42188c28781c302d905ee3ec84470ff6066c500853e82f3074c008827700ae0afc22883ef033621cc2a2886d0afa163434682eb062a0e5c21781078c9226443e8408b80be090c00881d304ee015c32482bf04ca1a8434e8721045e0b841d489910b1e16542c6857110a21664436857907ae) (ReplayFast.packedGroup 6 0x9bc11e804e80cb001400387aa800b0014003809b01560194018863d001a1d2a032c00501360192055c00d0ea5026e3248005000e1c841088716800b1924002407b81fa151c476402180420d62002c005000e01ec04d89630cb60034368808b0f31026e00685b10f8101ee32d807b0132026c1208037001a1f0c1d088290d15026e12082c5001a009c05981f106b2111c07d89ca8133196c028407b80a200ea01ec0ef04a20ef44784005800e024403d82e7000a015c00680090f89001632d8099057200143e282650f420fb40c685cf0646026c3eb8781068a079a002c2b9015600cc1f6818d0b9e0c8c185809b007a1114002409b869a038c4f4810d0216132420e89530402054201ec03d04ca11140c682c313ce1dfc013808d0a7e280c0b287d902b214cc1d940058f860cdc01380b30b1e15342b58005013606643bc409b811a026c0e681628157111415c83230f32279c3cf409981321f043e986590fa1026617387c10fa61b640848123125626c40d381850f3a0fb42f2407b8122001c32d807b051202ac14480d107ee0b7c03689bd033e2074499894303ca078c08b842080f70b9c3e980090f1a250c4a487d10efa0d142d380fb0fa21114161807b066e16542c685bd0b0a072a048c099000e0242055c0bd01661842048c0910ed208443b040918122084423f87a081330904006847f0f89024623f87d280f70e84157400b846e041a003c64900161c64005800700f609cc00680910bb61fca048c0730301001e005807b0b620d5c05d80070512032c0488600800f0a24499831501a20fc402683570176026405582c3000e262c0cd80cd109d001e07b819b019a001a07bc5c701f6001c2c6858502ae1eb2066c5950b7a15843d74099851203441fe893305be013408688bd0bb2038404c89d10941001e00389e08133240404c409186ae0b9c04840cb85ce0d5c08d83cf017a185405a87848157176c3fc4099827a0c841aa80cc81230ebc0fc407b8016192403d400785ce1104223800680f716fc3b1400b80f6002c3248065801a1c72005c64900f6002c4b1807b0016196c392806505ce002438a4065928625242d380fb028a0c54048875b00ca1cba048c9431292169c0f2871b1036078c0a280ab03360b7c026806d06420b341b7846d08e2165421085bd056215840af82428017196c005809100a21ca414489350616032c39b83af0e9e140c397834301fa02644e740cb81d61d3a048c65b00160144392400b8c921c44048871306860ea44a8860d0b1a002c43685aa8123196c38d8711088a0b0c048871512da163c28e871501ba0854186845707621c9a048c44501221c8c16d810f0e2d024616189550b1a21b40d0888311a901ee32480cb026e024407b8091026e05b42bb85a706de163c2ab807a82db0b9c32d8091026e05b41ab83cf070a02f4059861482db250c0f281e3084e206c0268145064211c423685a7059a04f40cd82df00da0b0c21082b102be03441f885610b7a183a0afc1e104d2099c01281d102bd03de07b835702fa120a083c21b0966041a07bc94912860b0c1ab830701ee175c29f88d5038904de32480910cb60d5c097847f0ec1027e428857a8123192404f813701220b9c0848265088a0b0c2e0853f1362069c08c895702f605b2048c09f026e196c173810904ca111416180910232255c00e899d02db05b41f6818d0bc905b64f68772812309942e0825106ae0b9c15786dd05e622bc2c6833f068615e43bf81cf021a0384433821707e205540b6810b0182083410783cd0122115c4458412813f04dc32487b30586111417389730b1e14740048057013e061c3e1409f8232255c00e899d013d061e0c38a030f8e0c341ce417b8232255c00e812305c60d4c0c7821d047611b40bd4137801a04dc3b287ef0a06176c3ef4137888a0b0c0d18057026e25b20d1c00d08fe1d9407587ee830f19243cc41378a9216ba065c0cb026e061c2bb81918c921e420c3c0cb12c6032c09b81818aee015a09bc137030219240c34181832219243eb892b003a1eec4ce81808323192417e87c4830f25240c0c5db0f01055e160839b135104de32d834e819716fc065412f860a0a8c1f383ed031a0a240df8149053e19742f280c304fe121c2f44051825e0b74144827d00a104be22682e1051208a41fc827d063a0c6c32b843510ee137c0c2888b0829043e0888353133a139c07fc21701220fa406dc353019e06044ce40cb8baa1db432d80ca80a311341448051021d032e00687650d6a0b741d480cb089a0a2411483f900a2195c2238681086a0e0409b40cb8d6a01443b740c7939e237c46840ad851210c41f28935057601ac114804f027e068a04ac3410a61018e06d80c6802300442ec80eb04e900ee00687c08023004444b8405081a0e4c14f89a280730a5c01c4011852e00442768309007306441f681490836081c16481f28023182c00380110072001c3058071001a1b243d3804705b60a2c1c981c304fe25dc18e83fd0bc621ac14840398f5203ac3da401181d60aec1e180ed00520a5c4498935090a08c4061831304c611cc03181ed03d6093401c400782ae00c415d81dd00d607f4008803b000e02b4065800d0062242407f400780620aec0358007012a02b6026828908620f64056409584321d0a003c811012a120447d883b01aa))) (q (q (ReplayFast.packedGroup 6 0x61c01f8357032604bc06d809d02da09941a186450aa6197a007c3990b3a168400788d4812f0d4c07f899c801f153c0078096802300443c140698d12181c25384c506be0fac136401180221e5200dc52d066614ba008c01100ae00a400d82b308b20a4c4c282ff13f2136c186839700d204143e382fd0fb1041622184b90cf225ec34440698e3a1c8c393830d04ca041200dc42700360a5417c802d09b601a40fb8459032a0b2411a410589720a7207dc2b50209028e324802880330a4c49a803104e200641c780a2816f01fc14d80ba805300a40aa84390f3a00a605b8439005101160818130805302dc014804501f61e52098c0fd0efd042e14382f681f71d8415a866701f60b4c22c828d097a042c09980bd016a0a34308410b884e1c8c393844309a204cc05e80b10be2076c32a410588b6268207dc6670171031631b88e70c6902e62708798808b01143ca406792161e9a022c0b7056a00a409984270532011422c819500ce2754130820f078902de014803b014e05ec02b802704220274481813502d5029e3328056808709142a24029802200a402180a7129e202a053c0110052010c0538439105d029e0088029008611640e4894f014e109c1498031115617f426d82ff01860c7c0a5814709c601a439e80b30c7618dc31a864108860de44314043821e03ac0c94029802200a43d585e102a900a6008878d00521c840aa87c10f561164059829309b627e43ea87d108860c5c117863a805300443c6815507961f5422187ab02aa0f2c3ea82990f8201a422c8195016e02e42cd82ff064a1f440a7831709a206f423786928023004402180290032031408b40f18a020162062c0a5014f0b4c1468459107100a602180fb014e00a405e8293071e24d421880a3818a0c7c17f8409065d00a60538293071e24ec078802900d6109c21c8935086203141b382ff08aa1024235840d04be019c05181df09d205e440740fb8086029c077c45905260bfc062c1971269029e3268058814b00c431e8192808b116417d404382e610e43c140358526065422c899500ce01140218492802314ec01a801103321d8c2fb87190f5a02cc01383c7052614142a082a705fe11542ec80ef13fa2234245831f014a1dd4085815301f60622052c32f018a041405380a5026106661e383de800b00143384193800a1ed20c3c0050da5060600287cc82fb0014413417b800a1c7a0b9c0050f1505b6002877a82c700143e7415f800a1bda0acc005108d055e002884282ab00143e44145800a217a09ec0050f9504de0028824825b00143ab412b800a1d6208dc00510c1045e0028810821f001441140f7800a200a076c0051001037e00287fe819b001439640cb800a1ff205dc0050fe902ae002885c815300143a8409d800a1efa04dc00510b50256002883a812700143aa4091800a1cd203fc0050e8501f6002882c80bb001439d4059800a202202bc0050f35011e0028834808300143d4403f800a1b5201dc0050ecd00d600287670022009438f401180220a641e382ff08b2269407687a705320f1c1c783cb087203b4213879f00ba1e8c18b83a30cf50046002801101da007c3cd4025806e0b442e48522803710dc1424019856a0b4c0188613115500361e48154800b011c17380050032004400d8025001a01043f3401b808e006c00c8035007e009415d836b127200ea01fc00d003220aa01dc00d007d00d600c85d8804b003400c87a680370b9c00280190022015c11580348033001400c864900360b9c09580350372014414b8195089a015c01d8a13004a0fd41f68039009e2824449841503a21794129829f0542064c0d288d3001a02a405283cf0f860374295822506e1009601a8649025601440484019800a0164012801880b319243cb4025800a06e401a401b800a04ac01a8297032a113450982b911260fac016826f07ca06e44ca887b00ce006c02180a30cda077c1078209083210cc0124035801a016401a8649000a19943cc4059800a067401ac00d0069013e1f685fe806b00d4023800513f6013c15d87091055013e00289fb0f4d00d601a8047001a19243e04035808e003403f8649001a011c3b283a9008e013c02b800505ce00444a8858d10da163c09682c3000a04ac4ca8297032a00d403e819b114a01644ff83e1036a06fc1244059801a1f1a027c04f008e0034420800d009e011c04a87e7088a0aec00680930bb20dac02c4095809e011c139404f809e011c006807f8c921f12027c047009e192412083af12a2163400680950f85013e2228649008e00340488765000a0a5c1f6822105420a7c0a4819505860ebc177858d10da16542de81a100fe10ac21680fb07e2133c0278394812300343cc40478122001402382e7132a0042048c09104060012048c0050516011c16d827f063a00b411640658516011c16d827f063610c42e68934809f0d6c20b4025889a2272003c2bd069a039c484823906d900160028025000e1d1415c800d0e820c140028739004b019402780050122009449c85d8804b0094049c00d10550096018809d006201340368289126a0344499830f02e60c7401288e9012502460328005000e003441e82bb060a20ba032c065000a013c2d8827280cb013c002800d01be1e9a027c649000a019404882730cb6004e15c82ab04520a24009801b092e) (ReplayFast.packedGroup 6 0x6dc1278247003d0006000801480270004009402b80021d82010c001007500662218468802b1924009c0030075001623e85b6800700e43248003000a00260b980090301003e0c08109013900164fd8193000a2524070857302f604f417e809c800b27ec0028943030205ec0b6809d0686003c322400593f605ec0b6800502de04f2007c55301e9000e0ab800300da064c08b83ad061a037405880410576004c05d80e5090202f40078632802705641a1808d139e031c43c859d004e07f42af807f00ca0252007c63108060f3a001c19301d60102000c649000600040274003801e0604000c6490026000c00083c10566142a009c0410006006404c844d0002027401081550056058c25c83ab0026064c01f801500ad00ae16582650786228425b809f02d9008600c8099013a00dc1708001068e0ef42074019800206e40bd40158222196c04b401382da05540028032800714d402085350006000432d813d00a206e404e82fd02f5000e29a865b027a0554001817b0026137404e4003837200060078001032214d4000801501e200040488037002a000c048810f0a4614e42a6864500c6198200ac00102e5000e0008003001e05f4015894f1019000e015806b002a0b84000807900060df40af866f00b1005600a8055005602f400c8015000202cc0138137059e00ac018890900410056015803100d6000401682d7002a0a4c13886a70d520c4449a402d800202443328058805700ac000800f0f2100ae01580010e2a05cc35d844b0526004c17b80270f121e3c0598580805700043328782800700c403582d7068e0dfc1dc84d30005005616b837f0069000e001802f0216014a001c293070500060018015000201dc2ec40158006000400780410f5e005438c802d0f5a112c0b8401580061b2400787af008200540388001005608f417c402b80061eb400787af1152019a001c001000600ac0218667008a003c09582bd053603dc073896f008d011615e8074808700ac0018001001e01e402180a5129e02f44748129001e22ac06a804511d602bc07e8804808b003c39f40438c9a2564023402b80060004015800f0302060c39280bd004e003c0c081830e4a02d41dc82d5119a14dc29087c5050e18e407d83b70fb500ae00787d7020601e4058802b04b21c92015c7d703020be414a8285063e1f1418b80c500c2198a001c02b00060294000402b800203bc001c0030ada029c0004003816202f400080030cb605ec0138563027a0b842e9803f0cde015a001c0b1017a000403c8453000600ac14382f70252011431a402b800200ac38e829b0ef100ae22982cb056a05c414985c3072e242c391877f016a035c03d4003800600ac04c87b28057114c13b81710055000e229804301321c7400180b504b21f0a021c453000609dc015c4390171000e0eb806e8003003c001800102ae212c3d580bf000600043a2802b109200b602189868057000400187450f56003c42580bd004e00540ab82b7027e02d40388293015a0efc2e18935107a182c1af8397061605ac31f802b0a7a13fc3f0400180060004020807d00c602da000c02d12b2000201ac295056e0b5c43780c30a490006001802d001e00d402e8001109901760388439015a0174000883e80bb0b2c2488830806b02c405e82b7002a003c01a87490536037418687f901461764072805f0c6100d615b82d50526112c1df85c30c1612e40498068805b000c00785350f5d000e001802d006a00e63248154806b003c4ac856d0fa500b63248003006a00fc00781810cb6000409e805703160b840168297089a05240e983ed0072224c20d84d905460d6c24f81a9072a07ec3214003800614d402e4093861a037405883ad09720ec42cf85a10a0e05d202ec025009f003c21c87a0804b00c418040038196000c049817b075a02c4066819280070264054800301360b8414d895f01be14dc1a9812680070eb405a80990152013c0318025059622ac06a830d12be017429c853d020214742a6851f0b120ec4001860903ea0762027c3ad016a0b8404e82cb009e05b41a980bd0c2a03744af83d500ba135c29b40a9813202ac067809306ca02a2067c8eb130e03542a2857d12fe22ac04e40ab827a02ac0a2812d05960eb405a804f00c603b2065c00f0256060408d83ad016a003c031814301ed00d62b680348187113c1e8406f80de03a41dc81ad065608f202fc46311ed00961d6805f0195000618680dd016213c400080ce801f03640618959004a003c21c873881b3030c012800f00fe01f6280807c819f02c427940c3818610e400787948187003c02040a385aa2202031c5030325003e012800e80bb151c323404f81b201ea015c6170c220bd430a400f80ba10e402e8063001e19240bd400f831600ac1ab800f0c9205cc01f830d0162037414b83ed0292224c061829f032605740278303039a12c4001809d120e152a02ec05d0146192438b40a3801e109c01ac2b303de00d202ec0a300b9033604885030aaa0332051c02d07ba015a031c079014500ce186864511be0d72007c649026601e4007402983c205fa00fc2e30add00460b281d502d1003e008843900220104014801f02f606341f68187007e00cc18680b3004e036c09e82fd00c6003c04e816d01aa064c18281d10542056c067899281b7007c0bd802907da)) (q (ReplayFast.packedGroup 5 0x7940e8840108160342002c853003d000e00086490302001c001816d004204f41a2818d1402066c22b8163000a0062003c01f0002192422680088003192400f89fb0066009c00f80570002002c0038173013a00fc32d89fb006622c409e80150325002e00f8001013a27ec0198021027a25fc2bd82c7000605b41a282650ae1000600f804d05be000c0b6803f0cb6258c2d3881b0052084c0c080090226088c0108257027a0d14000800b001a006c0b1400d803e013416f84d1088600b2005c01f004204f402682df072e0f240b184d10886059a003c00f003d000e00f80310cb6000c039834f0026007c00189b513d20a7c00b80230016001c0c689f70c960fb40084007803e001c001400b803e000c04081b113d2008c00b810d01c606cc0a8808f13f603041028161000f00c403980568007007c00e80310006003400583d3000e002200ec01f001a06ac226801d009a0fe42e3823310ca0aa200ec01f006a00c432d81ab089a016c172802b000605341a6800d13f6002c0178037055210ec1fd82a3007200f400e8605064a0f4c01d80bd049e0e1c194403d803e00e422681ab001a000c1a6800b005e00dc0a68031043e00ee1e9811502c500e600f844d03560b940068003069a002c01780370876107c15182a908f6101c26380e901e606da01bc13901420072017c01f089a06ac006800b000600c402d83d3003e00d4172834d0cb615d200ec9c3003d000e00f80310006196c00f81ab089a016c09d400d803e00c432d800d003a0002006c01f11d200c40068009003e00c432d84510356016c0a6801f0116015a00ec2e503561144042801d00b6092c0dd400d803e00c4086825b0b96000c071800c800f01dc003402b803e078c0f6811d0111006e00d89bb0bcd007600f8049023a020a005c01f005e002c00182e3024217b2005c01f005e00dc024801d05c60d4c09084e7038e0084015800b08b2061407c402f803e063c2b980c9003e286c074812106a6034c171802f04760d8c3284037936e007a01ac06d003d00ce19e864902f600c6294801e805f041c08f8237010d0086010801f8c92007a010c03302460f044a18031005e0464171814105421944010838c8067250c017800100660a94018802f05c6048c010c8a7004100ce0178515000100c6018803305c600bc000834712ee00bc08c82e3009606ba019c02f0062000401e819280630f0c22a82b3038100be324891b005e01041598140805f24ac024804d0232108c28b83c3123d00b61d18166805704944e0400b856e0b64090818f07e6002c043402189ca049411f8086803f008421c802a802b11340d58177031a) (ReplayFast.packedGroup 1 0x324800300020102001c001004a10e43ca40018062192402b8193003e0004324803f0cb6001c0028003013a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15577 : (runProg 6 (evenMask 217) (s15577,get4 s15577 0) p15577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h54 h72 h74 h85 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u24 := (R u54 (R u22 (R u21 Z1099 21) 22) 54)
  have u18 := (R u54 (R u22 (R u21 Z1102 21) 22) 54)
  have u30 := (R u54 (R u22 (R u21 Z1104 21) 22) 54)
  have u6 := (R u54 (R u22 (R u21 Z1105 21) 22) 54)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s15577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7372,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1421 91),(R u116 Z2674 116),Z4250⟩,⟨(R Z347 u72 72),(R Z1814 u97 97),(R u121 Z2976 121),(R Z5770 u36 36)⟩,⟨Z732,(R Z2063 u72 72),Z3277,(R Z6462 u24 24)⟩,⟨Z1016,Z2414,Z3651,(R Z6930 u6 6)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z7443 u30 30),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1538,(R (R Z2748 u85 85) u118 118),(R (R Z4797 u8 8) u72 72)⟩,⟨(R u27 Z531 27),(R u101 Z1891 101),(R Z3101 u108 108),(R Z5955 u6 6)⟩,⟨Z765,(R Z2219 u108 108),Z3303,(R Z6725 u6 6)⟩,⟨(R u21 Z1164 21),(R u44 Z2440 44),Z3745,(R (R Z6957 u6 6) u18 18)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7658 u24 24),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1598 91),Z2859,(R Z5020 u36 36)⟩,⟨(R (R Z615 u74 74) u108 108),(R u37 Z1960 37),Z3197,(R (R Z6046 u6 6) u18 18)⟩,⟨Z796,(R u37 Z2278 37),Z3382,(R Z6820 u24 24)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2470,Z3859,(R Z7003 u6 6)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z7806,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1657,(R u121 Z2931 121),Z5177⟩,⟨Z700,(R u101 Z1998 101),Z3257,(R Z6098 u6 6)⟩,⟨(R Z930 u86 86),Z2368,Z3470,(R (R Z6887 u6 6) u18 18)⟩,⟨(R u91 Z1380 91),Z2541,(R (R Z4014 u8 8) u72 72),Z7060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7403 u18 18),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1426 91),(R u116 Z2684 116),Z4666⟩,⟨Z352,(R u116 (R u98 Z1847 98) 116),(R u57 (R u27 Z3003 27) 57),(R Z5784 u36 36)⟩,⟨Z750,(R Z2112 u97 97),Z3283,(R Z6512 u30 30)⟩,⟨Z1026,Z2427,Z3666,(R Z6937 u6 6)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7474,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1558 27),(R Z2827 u53 53),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨(R u91 Z548 91),(R u101 Z1896 101),(R u121 Z3137 121),Z5972⟩,⟨Z772,(R u44 Z2226 44),Z3312,Z6746⟩,⟨Z1183,(R u44 Z2446 44),Z3752,(R (R Z6974 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7673 u24 24),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1640,(R u116 Z2890 116),Z5029⟩,⟨Z650,(R u37 Z1970 37),(R Z3208 u118 118),(R (R Z6056 u6 6) u24 24)⟩,⟨Z815,(R u101 Z2307 101),Z3390,(R Z6827 u24 24)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2477,Z3868,(R Z7010 u6 6)⟩⟩,⟨⟨(R Z193 u72 72),(R u98 Z1751 98),(R u121 Z2936 121),(R Z5714 u36 36)⟩,⟨Z707,(R (R Z2032 u36 36) u38 38),Z3262,(R Z6246 u24 24)⟩,⟨(R Z934 u86 86),Z2376,Z3510,(R Z6895 u6 6)⟩,⟨(R u91 Z1385 91),(R u98 Z2577 98),(R (R Z4038 u8 8) u72 72),(R Z7110 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z7426 u24 24),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1446,(R u116 Z2692 116),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨(R u65 Z450 65),(R u116 Z1854 116),(R u121 (R u91 Z3029 91) 121),Z5820⟩,⟨Z754,(R u98 Z2160 98),Z3291,(R Z6713 u6 6)⟩,⟨(R u116 Z1031 116),Z2432,Z3691,(R Z6944 u6 6)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z7507 u18 18) u24 24),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u91 Z1580 91),Z2850,Z4912⟩,⟨(R u44 (R u10 Z578 10) 44),(R u101 (R Z1904 u97 97) 101),(R u121 Z3144 121),Z6022⟩,⟨Z776,(R u44 Z2233 44),Z3319,(R Z6782 u30 30)⟩,⟨Z1234,Z2451,Z3776,(R (R Z6981 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7700 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1646,Z2894,Z5040⟩,⟨Z669,(R u37 Z1974 37),Z3219,(R Z6068 u6 6)⟩,⟨(R Z824 u72 72),(R u101 Z2316 101),Z3417,Z6848⟩,⟨Z1344,(R Z2484 u108 108),Z3891,(R Z7022 u6 6)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R u98 (R Z1761 u97 97) 98),(R u121 Z2942 121),Z5737⟩,⟨Z717,(R (R Z2036 u8 8) u36 36),Z3268,Z6286⟩,⟨(R u91 Z971 91),Z2382,Z3575,(R Z6917 u6 6)⟩,⟨(R u91 Z1391 91),Z2594,Z4106,(R Z7122 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7435 u30 30),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1494 u85 85),(R u116 Z2698 116),(R (R Z4777 u8 8) u72 72)⟩,⟨(R u10 Z482 10),(R u116 Z1863 116),Z3052,Z5851⟩,⟨Z759,(R u44 Z2179 44),Z3296,(R (R Z6719 u6 6) u24 24)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R u44 Z2436 44),Z3727,(R (R Z6950 u6 6) u18 18)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7637 u24 24) u30 30),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z1591 91),Z2855,(R Z5014 u36 36)⟩,⟨Z608,(R u101 (R u98 Z1936 98) 101),(R u54 Z3172 54),(R Z6041 u6 6)⟩,⟨Z781,(R u44 Z2242 44),Z3352,(R (R Z6794 u18 18) u24 24)⟩,⟨(R (R Z1250 u72 72) u86 86),Z2463,Z3822,(R (R Z6987 u6 6) u30 30)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z7722 u30 30),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1650,(R u116 Z2904 116),Z5066⟩,⟨Z675,(R u101 Z1988 101),Z3245,(R Z6080 u6 6)⟩,⟨Z830,(R Z2350 u38 38),Z3446,Z6861⟩,⟨(R u27 Z1364 27),(R u121 Z2516 121),(R (R Z3982 u8 8) u72 72),(R Z7030 u6 6)⟩⟩,⟨⟨Z300,(R Z1787 u36 36),(R u57 Z2950 57),(R Z5757 u36 36)⟩,⟨(R Z723 u74 74),(R Z2059 u72 72),Z3272,(R (R Z6354 u18 18) u24 24)⟩,⟨(R (R (R Z1011 u18 18) u24 24) u52 52),Z2401,Z3642,(R Z6923 u6 6)⟩,⟨(R u27 Z1399 27),(R u116 Z2626 116),Z4210,(R Z7341 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7375,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1422 91),(R u116 Z2677 116),Z4526⟩,⟨(R Z348 u72 72),(R Z1815 u97 97),(R u121 Z2978 121),(R Z5771 u36 36)⟩,⟨Z733,(R u121 Z2093 121),Z3279,(R Z6470 u24 24)⟩,⟨(R u116 Z1019 116),Z2415,Z3661,(R (R Z6932 u6 6) u18 18)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7462,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1542,(R u54 (R u22 Z2768 22) 54),(R (R Z4847 u8 8) u72 72)⟩,⟨(R u91 Z541 91),(R u101 Z1892 101),(R u57 Z3106 57),(R Z5956 u6 6)⟩,⟨Z768,(R Z2220 u108 108),Z3306,(R Z6726 u6 6)⟩,⟨Z1180,(R u44 Z2441 44),Z3746,(R (R Z6958 u6 6) u18 18)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7661 u24 24),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1606,(R u54 Z2861 54),Z5021⟩,⟨(R (R Z617 u74 74) u108 108),(R u37 Z1961 37),Z3200,(R (R Z6047 u6 6) u18 18)⟩,⟨(R Z799 u8 8),(R u37 Z2285 37),Z3384,(R Z6821 u24 24)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2471,Z3860,(R Z7004 u6 6)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z7836,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1658,(R u121 Z2932 121),(R Z5269 u36 36)⟩,⟨Z701,(R u101 Z1999 101),Z3258,(R Z6100 u6 6)⟩,⟨(R Z931 u86 86),Z2370,Z3472,(R (R Z6889 u6 6) u24 24)⟩,⟨(R u91 Z1381 91),(R (R (R Z2565 u18 18) u34 34) u52 52),(R (R Z4018 u8 8) u72 72),(R Z7070 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z7405 u18 18),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1427 91),(R u116 Z2685 116),(R (R Z4733 u8 8) u72 72)⟩,⟨Z406,(R u98 Z1848 98),(R u57 (R u27 Z3012 27) 57),Z5789⟩,⟨Z751,Z2117,Z3284,(R Z6514 u30 30)⟩,⟨Z1027,Z2429,Z3670,(R Z6938 u6 6)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7503 u18 18) u24 24),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z1559 27),(R Z2829 u53 53),(R (R Z4883 u8 8) u72 72)⟩,⟨(R u91 Z554 91),(R u101 Z1897 101),(R u121 Z3138 121),(R Z5982 u24 24)⟩,⟨Z773,(R u44 Z2227 44),Z3314,(R Z6768 u30 30)⟩,⟨Z1184,(R u44 Z2447 44),Z3754,(R (R Z6976 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7676 u24 24),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1641,(R u116 Z2891 116),Z5033⟩,⟨Z665,(R u37 Z1971 37),(R Z3209 u118 118),(R Z6065 u6 6)⟩,⟨Z816,(R u101 Z2310 101),Z3412,(R Z6830 u30 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2481,Z3875,(R Z7011 u6 6)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u98 Z1752 98),(R u121 Z2937 121),Z5734⟩,⟨Z711,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3263,(R Z6250 u30 30)⟩,⟨(R Z935 u86 86),Z2377,Z3519,(R Z6896 u6 6)⟩,⟨(R u91 Z1387 91),(R u116 (R u98 Z2581 98) 116),(R (R Z4042 u8 8) u72 72),(R Z7112 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7428 u24 24),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1447,(R u116 Z2695 116),(R (R Z4742 u8 8) u72 72)⟩,⟨(R Z455 u74 74),(R u116 (R u98 Z1856 98) 116),(R u121 (R u91 Z3038 91) 121),Z5834⟩,⟨Z755,(R (R Z2166 u74 74) u108 108),Z3292,(R Z6715 u6 6)⟩,⟨(R u116 Z1033 116),Z2433,Z3692,(R Z6945 u6 6)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z7511 u18 18) u24 24),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u91 Z1585 91),Z2851,Z4914⟩,⟨(R u44 (R u10 Z580 10) 44),(R u101 (R u98 Z1932 98) 101),(R u121 Z3149 121),(R Z6030 u6 6)⟩,⟨Z777,(R u44 Z2235 44),Z3327,Z6784⟩,⟨Z1236,(R u44 Z2452 44),Z3786,(R (R Z6983 u6 6) u30 30)⟩⟩,⟨⟨⟨Z139,(R Z7703 u30 30),Z139,Z139⟩,Z1647,Z2895,Z5041⟩,⟨Z670,(R u101 Z1985 101),Z3234,(R Z6070 u6 6)⟩,⟨(R Z825 u72 72),(R u101 Z2317 101),Z3420,Z6850⟩,⟨Z1351,(R Z2486 u108 108),(R (R Z3974 u8 8) u72 72),(R Z7025 u6 6)⟩⟩,⟨⟨(R Z295 u72 72),(R u98 (R Z1762 u97 97) 98),(R u121 Z2944 121),Z5747⟩,⟨(R Z719 u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),Z3269,(R Z6302 u24 24)⟩,⟨(R u91 Z977 91),Z2388,Z3613,(R (R Z6918 u6 6) u18 18)⟩,⟨(R u91 Z1393 91),(R Z2616 u52 52),Z4114,(R Z7334 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7438 u30 30),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1495 u85 85),(R u116 Z2699 116),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨(R u10 Z483 10),(R u37 Z1879 37),(R Z3074 u52 52),Z5870⟩,⟨Z760,Z2207,Z3297,(R (R Z6720 u6 6) u30 30)⟩,⟨Z1148,Z2437,Z3729,(R (R Z6951 u6 6) u18 18)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7652 u24 24),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z1592 91),Z2856,(R Z5017 u36 36)⟩,⟨(R Z612 u74 74),(R u101 (R u98 Z1938 98) 101),(R u54 Z3175 54),(R Z6042 u6 6)⟩,⟨Z783,(R u44 (R Z2245 u36 36) 44),Z3353,(R Z6798 u18 18)⟩,⟨(R (R Z1251 u72 72) u86 86),Z2464,Z3823,(R (R Z6990 u6 6) u30 30)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z7770,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1652,Z2905,Z5072⟩,⟨(R u10 Z678 10),(R u101 Z1995 101),Z3246,(R Z6082 u6 6)⟩,⟨(R u65 Z859 65),(R Z2351 u38 38),Z3449,Z6876⟩,⟨(R u27 Z1377 27),(R u121 Z2523 121),(R (R Z3998 u8 8) u72 72),(R Z7036 u6 6)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z1788 u36 36),(R u121 Z2973 121),(R Z5761 u36 36)⟩,⟨Z724,(R Z2060 u72 72),Z3273,(R (R Z6358 u18 18) u30 30)⟩,⟨(R (R (R Z1012 u18 18) u24 24) u52 52),Z2404,Z3644,(R Z6924 u6 6)⟩,⟨(R u27 Z1400 27),(R u116 Z2627 116),Z4226,(R Z7344 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7390,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z1423 91),(R u116 Z2680 116),Z4546⟩,⟨(R Z349 u72 72),(R Z1817 u97 97),(R u121 Z2980 121),(R Z5772 u36 36)⟩,⟨Z739,(R u121 Z2102 121),Z3281,(R Z6474 u24 24)⟩,⟨(R u116 Z1022 116),Z2418,Z3663,(R (R Z6934 u6 6) u24 24)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z7463,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,Z1545,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨(R u91 Z544 91),(R u101 Z1893 101),(R u121 Z3132 121),Z5966⟩,⟨Z770,(R Z2221 u108 108),Z3309,(R Z6729 u6 6)⟩,⟨Z1181,(R u44 Z2442 44),Z3749,(R (R (R Z6971 u6 6) u24 24) u30 30)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7662 u24 24),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1628 u24 24) u30 30),(R u54 Z2862 54),Z5022⟩,⟨Z618,(R u37 Z1962 37),(R Z3205 u118 118),(R (R Z6048 u6 6) u18 18)⟩,⟨(R Z803 u8 8),(R u37 Z2291 37),Z3385,(R Z6823 u24 24)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2475,Z3861,(R Z7007 u6 6)⟩⟩,⟨⟨Z191,(R u37 (R u1 Z1672 1) 37),(R u121 Z2933 121),(R Z5270 u36 36)⟩,⟨Z705,(R u101 Z2000 101),Z3259,(R Z6114 u18 18)⟩,⟨(R Z932 u86 86),Z2371,Z3475,(R Z6892 u6 6)⟩,⟨(R u91 Z1383 91),(R u116 (R u98 Z2570 98) 116),(R (R Z4022 u8 8) u72 72),Z7074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7409 u18 18),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1428 91),(R u116 Z2686 116),(R (R Z4734 u8 8) u72 72)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u116 Z1850 116),(R u57 (R u27 Z3014 27) 57),Z5793⟩,⟨Z752,(R u44 (R u10 Z2130 10) 44),Z3285,Z6654⟩,⟨(R u116 Z1028 116),Z2430,Z3689,(R Z6940 u6 6)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z7504 u18 18) u24 24),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u27 Z1560 27),(R Z2830 u53 53),(R (R Z4885 u8 8) u72 72)⟩,⟨(R u91 Z557 91),(R u101 Z1901 101),(R u121 Z3142 121),Z5994⟩,⟨Z774,(R u44 Z2229 44),Z3315,Z6771⟩,⟨Z1193,(R u44 Z2448 44),Z3756,(R (R Z6977 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7680 u24 24),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1642,(R u116 Z2892 116),Z5038⟩,⟨Z666,(R u37 Z1972 37),(R Z3210 u118 118),(R Z6066 u6 6)⟩,⟨Z819,(R u101 Z2311 101),Z3413,(R Z6833 u30 30)⟩,⟨Z1307,(R Z2482 u108 108),Z3880,(R Z7014 u6 6)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u98 (R Z1759 u97 97) 98),(R u121 Z2940 121),Z5735⟩,⟨Z712,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3264,Z6258⟩,⟨(R u27 Z941 27),Z2379,Z3564,(R Z6899 u6 6)⟩,⟨(R u91 Z1388 91),(R u116 (R u98 Z2583 98) 116),(R (R Z4046 u8 8) u72 72),(R Z7113 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7429 u24 24),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1476,(R u116 Z2696 116),(R (R Z4744 u8 8) u72 72)⟩,⟨(R u10 Z475 10),(R u98 Z1857 98),(R u121 (R u91 Z3040 91) 121),Z5847⟩,⟨Z757,Z2170,Z3293,(R Z6716 u6 6)⟩,⟨(R u116 Z1034 116),Z2434,Z3694,(R (R (R Z6947 u6 6) u18 18) u24 24)⟩⟩,⟨⟨⟨Z88,(R Z7544 u18 18),Z88,Z88⟩,(R u91 Z1586 91),Z2853,(R Z4927 u36 36)⟩,⟨(R u44 Z583 44),(R u101 Z1933 101),(R u121 Z3150 121),(R Z6032 u6 6)⟩,⟨Z778,(R u44 Z2236 44),Z3341,Z6785⟩,⟨(R (R Z1248 u72 72) u86 86),(R u44 Z2453 44),Z3811,(R (R Z6984 u6 6) u30 30)⟩⟩,⟨⟨⟨Z141,(R Z7718 u30 30),Z141,Z141⟩,Z1648,(R u116 Z2902 116),Z5053⟩,⟨Z671,(R u101 Z1986 101),Z3239,(R Z6072 u6 6)⟩,⟨(R Z827 u72 72),(R u101 Z2320 101),Z3441,Z6857⟩,⟨(R Z1356 u74 74),(R Z2487 u108 108),(R (R Z3978 u8 8) u72 72),(R Z7026 u6 6)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u98 (R Z1763 u97 97) 98),(R u121 Z2945 121),Z5749⟩,⟨Z721,Z2054,Z3270,Z6318⟩,⟨(R u91 Z980 91),Z2389,Z3614,(R (R Z6920 u6 6) u24 24)⟩,⟨(R u27 Z1395 27),(R u116 Z2621 116),Z4146,(R Z7335 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7439 u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1529,(R u101 Z2738 101),(R (R Z4792 u8 8) u72 72)⟩,⟨(R u10 Z485 10),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R u116 Z3089 116),(R Z5953 u6 6)⟩,⟨Z761,Z2214,Z3298,(R Z6722 u6 6)⟩,⟨(R u21 Z1160 21),Z2438,Z3742,(R (R Z6953 u6 6) u18 18)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7654 u24 24),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1596 91),Z2857,(R Z5018 u36 36)⟩,⟨(R (R Z613 u74 74) u108 108),(R u101 Z1940 101),Z3188,(R Z6043 u6 6)⟩,⟨Z784,(R u44 (R Z2249 u36 36) 44),Z3355,(R Z6800 u18 18)⟩,⟨(R Z1252 u72 72),Z2465,Z3824,(R (R Z6991 u6 6) u30 30)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z7771,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1655,(R Z2909 u118 118),Z5165⟩,⟨(R u10 Z684 10),(R u101 Z1996 101),Z3247,(R Z6084 u6 6)⟩,⟨(R u65 Z866 65),(R Z2355 u38 38),Z3463,(R Z6885 u6 6)⟩,⟨(R u91 Z1378 91),(R u121 Z2529 121),(R (R Z4006 u8 8) u72 72),(R Z7056 u24 24)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z1812 u97 97),(R u121 Z2974 121),(R Z5764 u36 36)⟩,⟨Z726,(R Z2061 u72 72),Z3274,(R (R Z6450 u24 24) u30 30)⟩,⟨(R (R Z1014 u24 24) u52 52),Z2406,Z3645,(R Z6926 u6 6)⟩,⟨(R u27 Z1401 27),(R u116 Z2630 116),Z4242,Z7362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7399 u18 18) u24 24),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1424 91),(R u116 Z2682 116),(R Z4574 u36 36)⟩,⟨(R Z350 u72 72),(R u98 Z1845 98),(R u121 Z2982 121),(R Z5773 u36 36)⟩,⟨Z747,(R u121 Z2106 121),Z3282,(R Z6510 u30 30)⟩,⟨(R u116 Z1025 116),Z2421,Z3665,(R (R Z6935 u6 6) u30 30)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z7466,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1549,Z2806,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨(R u91 Z546 91),(R u101 Z1895 101),(R u121 Z3136 121),Z5970⟩,⟨Z771,(R u44 Z2224 44),Z3310,(R Z6730 u6 6)⟩,⟨Z1182,Z2444,Z3750,(R (R Z6973 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7665 u24 24),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1634,(R u54 Z2873 54),Z5026⟩,⟨(R Z640 u5 5),(R u37 Z1969 37),(R Z3206 u118 118),(R (R Z6054 u6 6) u24 24)⟩,⟨Z807,(R u101 Z2304 101),Z3386,(R Z6824 u24 24)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2476,Z3866,(R Z7008 u6 6)⟩⟩,⟨⟨(R Z192 u72 72),(R u98 Z1750 98),(R u121 Z2934 121),(R Z5274 u36 36)⟩,⟨Z706,Z2011,Z3260,(R Z6122 u24 24)⟩,⟨Z933,Z2374,Z3508,(R Z6893 u6 6)⟩,⟨(R u91 Z1384 91),(R u116 Z2571 116),(R (R Z4034 u8 8) u72 72),(R Z7109 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7410 u18 18),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1430 91),(R u116 Z2690 116),(R (R Z4738 u8 8) u72 72)⟩,⟨(R u65 Z443 65),Z1851,(R u57 (R u27 Z3015 27) 57),Z5799⟩,⟨Z753,(R u98 Z2148 98),Z3288,Z6682⟩,⟨Z1029,Z2431,Z3690,(R Z6941 u6 6)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7506 u18 18) u24 24),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z1570 27),Z2841,(R (R Z4886 u8 8) u72 72)⟩,⟨(R u10 Z576 10),(R u101 Z1902 101),(R u121 Z3143 121),Z6006⟩,⟨Z775,(R u44 Z2230 44),Z3316,Z6777⟩,⟨(R Z1196 u85 85),Z2450,Z3757,(R (R Z6980 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7699 u30 30),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1643,Z2893,Z5039⟩,⟨Z668,(R u37 Z1973 37),Z3211,(R Z6067 u6 6)⟩,⟨Z822,(R u101 Z2313 101),Z3415,(R Z6837 u30 30)⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z2483 u108 108),Z3881,(R Z7015 u6 6)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u98 (R Z1760 u97 97) 98),(R u121 Z2941 121),Z5736⟩,⟨Z713,(R (R Z2035 u8 8) u38 38),Z3265,Z6270⟩,⟨(R u27 Z945 27),Z2380,Z3572,(R Z6900 u6 6)⟩,⟨(R u91 Z1390 91),(R u98 Z2587 98),Z4095,(R Z7119 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7432 u24 24),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1483,(R u116 Z2697 116),(R (R Z4747 u8 8) u72 72)⟩,⟨(R u10 Z481 10),(R u116 (R u98 Z1860 98) 116),(R u121 (R u91 Z3041 91) 121),Z5849⟩,⟨Z758,(R u44 Z2175 44),Z3294,(R (R Z6717 u6 6) u18 18)⟩,⟨(R u116 Z1035 116),Z2435,Z3696,(R (R (R Z6948 u6 6) u18 18) u30 30)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7634 u24 24) u30 30),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1590 91),Z2854,(R Z5013 u36 36)⟩,⟨Z596,(R u101 Z1935 101),Z3158,(R Z6038 u6 6)⟩,⟨Z780,(R u44 Z2239 44),Z3351,Z6791⟩,⟨(R Z1249 u86 86),(R u44 Z2454 44),Z3820,(R (R Z6986 u6 6) u30 30)⟩⟩,⟨⟨⟨Z155,(R Z7721 u30 30),Z155,Z155⟩,Z1649,(R u116 Z2903 116),Z5065⟩,⟨(R u10 Z672 10),(R u101 Z1987 101),Z3240,(R Z6078 u6 6)⟩,⟨(R Z829 u72 72),Z2329,Z3443,Z6858⟩,⟨(R Z1358 u74 74),(R u57 Z2490 57),(R (R Z3979 u8 8) u72 72),(R Z7029 u6 6)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z1765,(R u57 Z2948 57),Z5751⟩,⟨(R Z722 u74 74),Z2058,Z3271,Z6320⟩,⟨Z985,Z2392,Z3616,(R (R Z6921 u6 6) u30 30)⟩,⟨(R u27 Z1398 27),(R u116 Z2623 116),Z4182,(R Z7338 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7442 u30 30),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1530,(R u101 Z2740 101),(R (R Z4795 u8 8) u72 72)⟩,⟨(R u27 Z518 27),(R u101 Z1889 101),(R u116 Z3096 116),(R Z5954 u6 6)⟩,⟨Z764,(R Z2217 u108 108),Z3302,(R Z6723 u6 6)⟩,⟨(R u21 Z1162 21),Z2439,Z3743,(R (R Z6954 u6 6) u18 18)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7655 u24 24),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1597 91),Z2858,(R Z5019 u36 36)⟩,⟨(R (R Z614 u74 74) u108 108),(R u37 Z1959 37),Z3196,(R (R Z6045 u6 6) u18 18)⟩,⟨Z787,Z2276,Z3359,(R Z6804 u18 18)⟩,⟨(R (R Z1253 u72 72) u86 86),Z2469,Z3854,(R Z7001 u6 6)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z7803,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1656,(R u121 Z2930 121),Z5171⟩,⟨Z699,(R u101 Z1997 101),Z3251,(R Z6094 u6 6)⟩,⟨(R Z878 u85 85),Z2367,Z3469,(R Z6886 u6 6)⟩,⟨(R u91 Z1379 91),(R Z2537 u97 97),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7059⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z1813 u97 97),(R u121 Z2975 121),(R Z5765 u36 36)⟩,⟨Z728,(R Z2062 u72 72),Z3275,(R Z6458 u24 24)⟩,⟨(R (R (R Z1015 u18 18) u24 24) u52 52),Z2407,Z3647,(R Z6927 u6 6)⟩,⟨(R u27 Z1402 27),Z2646,Z4246,Z7371⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15577 ok15577)
