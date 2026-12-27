import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s41950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 8117504250012521594950) (lf 57349)) (node (lf 8412490009117514285188) (lf 8855446045267516456984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 135799082123276) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441600868452) (lf 720652909012058124) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 94568470126724) (lf 3211609) (lf 94568470126724) (lf 94568470126724)) (node (lf 12819243183) (lf 954857690277511208) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 1112510066051481648) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419363537) (lf 8781388850795878055956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214797333) (lf 102266124656698) (lf 2214797333) (lf 2214797333)) (node (lf 2023615) (lf 1117010366875762774) (lf 2023615) (lf 2023615)) (node (lf 52232909938719) (lf 1153042462899437660) (lf 52232909938719) (lf 52232909938719)) (node (lf 8523833403) (lf 8781541979780278698016) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613844549654) (lf 126456320278586) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 9298023808193998979228) (lf 9298239994716249522262) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 9445471630853560107016) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 1062958370958917674) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 89070240841860) (lf 3178789) (lf 1071965570348154950) (lf 89070240841860)) (node (lf 15503515783) (lf 7084306414808068325404) (lf 15503515783) (lf 15503515783)) (node (lf 7047094281) (lf 1071955127537877012) (lf 7047094281) (lf 7047094281)) (node (lf 1957999) (lf 76972793610252) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 8855301938875533361192) (lf 97318524526761) (lf 97318524526761)) (node (lf 794709) (lf 1112511166368432188) (lf 794709) (lf 794709)) (node (lf 2023669) (lf 8117459186528457113620) (lf 2023669) (lf 2023669))) (node (node (lf 3959676957) (lf 138548666662936) (lf 3959676957) (lf 3959676957)) (node (lf 16711622837) (lf 1144046258291196016) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 5903588682303826657288) (lf 140202699612319) (lf 140202699612319)) (node (lf 68727329366109) (lf 1062937480238268448) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625612834976808796184) (lf 138553498501216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 806221308240166920) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616135) (lf 792708308187611144) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926621089857) (lf 1153051255569743914) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1220741) (lf 3244337) (lf 1153035862406922320) (lf 1220741)) (node (lf 101716705222793) (lf 7896071240443822080028) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712209) (lf 891811143516471332) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 891789699013197836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (node (lf 417811) (lf 9150666016837537234984) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 1062958375723958342) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 9445732846229017837588) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241361933) (lf 11544100904) (lf 6241361933) (lf 6241361933)) (node (lf 137451571470514) (lf 8855392017465150701620) (lf 137451571470514) (lf 137451571470514)) (node (lf 53332689952801) (lf 6493920521460625080328) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224653501) (lf 7674737337554715590692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008894837821505688) (lf 6198817661073102192664) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268019740704) (lf 990890333439754248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129454243881) (lf 8707754990291166740488) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224686273) (lf 8707854091473201627184) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2751668233) (lf 3350935) (lf 9445804944504986124382) (lf 2751668233)) (node (lf 130304007577741) (lf 9150666010240467468316) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 135802974158890) (lf 14698569875) (lf 14698569875)) (node (lf 70926084202577) (lf 1062926485121990668) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2080579607) (lf 3211649) (lf 2080579607) (lf 2080579607)) (node (lf 6936804533563976614036) (lf 1080966176693944378) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709890977949) (lf 1062963868517138483) (lf 123709890977949) (lf 123709890977949)) (node (lf 2040055) (lf 8117360113933724549152) (lf 2040055) (lf 2040055))) (node (node (lf 121506840682637) (lf 15033794656) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696718364) (lf 9298194946625347829824) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 123710025113761) (lf 8117288043145546956808) (lf 123710025113761) (lf 123710025113761)) (node (lf 115457138711704186634616894) (lf 1062939679261524004) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773348921001831055364) (lf 1116987275789402136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602264933595545760) (lf 806225706555179020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742819) (lf 8781650052977196253192) (lf 7315742819) (lf 7315742819)) (node (lf 3383707) (lf 8707800054874742849596) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 8781587036667273412678) (lf 155655)) (node (lf 2751782947) (lf 8855464059666025971736) (lf 2751782947) (lf 2751782947)) (node (lf 14362927238) (lf 1153019920293822476) (lf 14362927238) (lf 14362927238)) (node (lf 139104127639781) (lf 7674566187574735667212) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 94568470126724) (lf 3277149) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040583343) (lf 1080958479844114472) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 1112518862144634928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347121) (lf 81370840121364) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84122774184073) (lf 1144046255204073539) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361316282518) (lf 1117015864433901664) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105784551419033653416149022) (lf 1153043562411065438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 936836690403262496) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 9372026976508780085344) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 936823494652805128) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 999913472794427434) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 9445804931310846591046) (lf 2483101701)) (node (lf 26940786647049) (lf 810742501396086812) (lf 26940786647049) (lf 26940786647049)) (node (lf 745539) (lf 936836688792412192) (lf 745539) (lf 745539)) (node (lf 62129856700463) (lf 8117360102938608271372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29138736029715) (lf 3260781) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 8855401018067335692328) (lf 132504104607919) (lf 132504104607919)) (node (lf 696345) (lf 1071960077420576828) (lf 696345) (lf 696345)) (node (lf 2007219) (lf 8781541973183208931348) (lf 2007219) (lf 2007219))) (node (node (lf 1270064576834289692) (lf 98966515908636) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 12416524441) (lf 7084360467899201519662) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479582) (lf 6936606350433440595976) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852675792889672658288700) (lf 891802890870800420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756967207516225560) (lf 138554572243056) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 1112477078017802248) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 7305757404690416893960) (lf 131407143297191) (lf 131407143297191)) (node (lf 116061638510497148122693696) (lf 7674737344151785357360) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1122439) (lf 3375413) (lf 999920070535397468) (lf 1122439)) (node (lf 828755251310133384) (lf 9150449837458353291292) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1513271053890756686) (lf 936838890433151012) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1080995317913796782) (lf 8117504218126684389388) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466515) (lf 864786797510000686) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 1153030368271532102) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 8781713109969049321492) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521685) (lf 105564391079976) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026781) (lf 9298239976024551850036) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321697) (lf 8117233999950018412552) (lf 6510321697) (lf 6510321697)) (node (lf 139104664395965) (lf 8707755005684329529380) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1008911880453062808) (lf 7822176175558769311768) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744801) (lf 98415418343432) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642341) (lf 8191291192222633558024) (lf 66528037642341) (lf 66528037642341)) (node (lf 9482770506747171700960) (lf 1071953475720249392) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 756688309476966532) (lf 3547567) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 9372062967922403770396) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852499029) (lf 122057803939882) (lf 7852499029) (lf 7852499029)) (node (lf 62129722695761) (lf 7674566191972782178324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 10469531676) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 1035933478955040832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218709) (lf 1071971067906097203) (lf 139103322218709) (lf 139103322218709)) (node (lf 2039929) (lf 7674692299359418548256) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730837) (lf 16912842876) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557073053) (lf 9298276011418640646208) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474209) (lf 8781370829800298774536) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358887647) (lf 891809487940616234) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125905424130211) (lf 9371756720948718764056) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 135799081615372) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1152996279988322312) (lf 16040960235) (lf 16040960235)) (node (lf 3293449) (lf 990895279094595644) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548899) (lf 3440927) (lf 8707854103567829532742) (lf 548899)) (node (lf 11342766243) (lf 9372026936926361485336) (lf 11342766243) (lf 11342766243)) (node (lf 663623) (lf 1112497969544347668) (lf 663623) (lf 663623)) (node (lf 132507057823917) (lf 8781370831999322030092) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1425542) (lf 3211615) (lf 1425542) (lf 1425542)) (node (lf 62125695688745) (lf 6862999535715749363752) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885333) (lf 1112497972228702268) (lf 8120885333) (lf 8120885333)) (node (lf 1153054011731837104) (lf 792714905257377812) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101715094446217) (lf 95667712540696) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 1080989266438127716) (lf 8120639541) (lf 8120639541)) (node (lf 123710025195735) (lf 140749501890664) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846250171) (lf 8191345248612301635616) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022470681) (lf 136352327729216) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 8855473108646722584676) (lf 8523341871) (lf 8523341871)) (node (lf 15906676963) (lf 1062924286098227208) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 1153035862406725674) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 8781641085360360095824) (lf 9463472261)) (node (lf 57727649128457) (lf 1080958479038808092) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925339) (lf 98417028956192) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567834670) (lf 8117414146134136815628) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607913) (lf 9371954888128416448552) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967193) (lf 936857586157355078) (lf 8120967193) (lf 8120967193)) (node (lf 2023603) (lf 936830093333495828) (lf 2023603) (lf 2023603))) (node (node (lf 2214830101) (lf 125354795368476) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 8855301942174068244526) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 8190984947447971807240) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768221) (lf 7674638258362913259556) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954589) (lf 139654889193596) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221944865) (lf 806241099449761800) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108016365720617126) (lf 846751503716155400) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304359002337) (lf 8117504237917893689392) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1237127) (lf 3359031) (lf 1062970465587101788) (lf 1237127)) (node (lf 1342130966160039970) (lf 9298122869240100470812) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 16107962577) (lf 98417297391652) (lf 16107962577) (lf 16107962577)) (node (lf 1974385) (lf 8781587004781436207116) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 3416479) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593337380) (lf 864790096044884020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057749) (lf 990906275217506384) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 738678306798600224) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 131952670539816) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838161) (lf 8781316786604770230280) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345000124) (lf 936838889426518052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6644129827) (lf 8855193843688383250456) (lf 6644129827) (lf 6644129827)) (node (lf 141300197728433) (lf 1062947927477813256) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500738601) (lf 9445669789237164769288) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770504547611443392) (lf 8191246184813662093372) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 92369178402950) (lf 3260747) (lf 92369178402950) (lf 92369178402950)) (node (lf 1062952877965025420) (lf 8265006123018195828766) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14295916693) (lf 130853897093162) (lf 14295916693) (lf 14295916693)) (node (lf 62129722499121) (lf 8707583860102396117012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 1144019870012129344) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 1153035862406725683) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 113643749955258445950943288) (lf 8707709967489032486944) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282853224596) (lf 102266661453876) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100905971885) (lf 9150548947436481200212) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 6936714436824497684488) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 140203773386943) (lf 1071953475719790634) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95119098552453) (lf 7896161310237346398232) (lf 95119098552453) (lf 95119098552453)) (node (lf 1736836) (lf 1112497969007476748) (lf 1736836) (lf 1736836)) (node (lf 16846282987) (lf 5903624713299868942348) (lf 16846282987) (lf 16846282987)) (node (lf 3260685) (lf 8707863105269526151228) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 8707863110767084290118) (lf 1335429)) (node (lf 11745419427) (lf 6862900449926877265948) (lf 11745419427) (lf 11745419427)) (node (lf 581641) (lf 98416223649812) (lf 581641) (lf 581641)) (node (lf 1080994218402152620) (lf 7674584201973245181964) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 172051) (lf 3342687) (lf 172051) (lf 172051)) (node (lf 11216124835161333678120) (lf 7084387486198430908456) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510272537) (lf 1112503469786923068) (lf 6510272537) (lf 6510272537)) (node (lf 1153054011597390000) (lf 8191201126827155750932) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 828750302635278484) (lf 117657945423896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639529) (lf 1080990365949755494) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 1153051258992459884) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 999887085186564128) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53328528793625) (lf 131955757547606) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 9298276037806919712880) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 7305703361494888349704) (lf 15906676901) (lf 15906676901)) (node (lf 70926889525345) (lf 122052770775082) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 8781650092559614853200) (lf 10000375941)) (node (lf 97318121824393) (lf 9150395794262824747036) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 1153019921635999776) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 9445579719443640451084) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880040) (lf 9371972902526925963304) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376104027) (lf 1112510067527876678) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 990873288862040084) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 138548935098396) (lf 1946329101) (lf 1946329101)) (node (lf 138001528627387) (lf 9372026949020989390894) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510338129) (lf 9445363544462503018504) (lf 6510338129) (lf 6510338129)) (node (lf 139105067049149) (lf 8707655926492527198244) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863938201) (lf 7084252369413516525592) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862534689) (lf 1112497968739041288) (lf 70922862534689) (lf 70922862534689)) (node (lf 7047274597) (lf 7674737322161552801800) (lf 7047274597) (lf 7047274597)) (node (lf 141304224751857) (lf 8781587024572645507120) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13356032135) (lf 3195197) (lf 1062971565098729566) (lf 13356032135)) (node (lf 97318390243469) (lf 9298167905236374257692) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1153019921904435236) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946225) (lf 9445723834631716569100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1135006073687605300) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492372788973043740) (lf 999913474472263760) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443416757) (lf 87967909888032) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223348365) (lf 11678351406) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 8855446067257749012544) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212113) (lf 6493974564656153624584) (lf 123710025212113) (lf 123710025212113)) (node (lf 2089087) (lf 990882084955062308) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 954857689203769368) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 1071955126732570632) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584161833) (lf 8781641045777941495816) (lf 7584161833) (lf 7584161833)) (node (lf 3260675) (lf 9445624781828193304636) (lf 3260675) (lf 3260675)))) (node (node (node (lf 17985282052) (lf 3211601) (lf 17985282052) (lf 17985282052)) (node (lf 61026184060971) (lf 783720904437121064) (lf 61026184060971) (lf 61026184060971)) (node (lf 16443416725) (lf 891811144321777712) (lf 16443416725) (lf 16443416725)) (node (lf 70926083956785) (lf 7305649324896429572116) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1253401) (lf 1008892084880957468) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 1117009267364134996) (lf 1466535) (lf 1466535)) (node (lf 1135030266232471708) (lf 120958292394076) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 136905708437688) (lf 8117459193125526880288) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 8855446079352376918102) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 936857579513495594) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517413499013) (lf 8265105198911463276568) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1112503466565697548) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 7674512144379207122956) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195157) (lf 1071960072790016060) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 8191291226307494019142) (lf 155653)) (node (lf 8412526037914533249156) (lf 9150593950447406153752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 1062947927746248716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873125) (lf 6493974566855176880140) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10470137988) (lf 3178845) (lf 10470137988) (lf 10470137988)) (node (lf 131404458762415) (lf 1008900885806055464) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976631495) (lf 98418102698032) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363505) (lf 891794094777778196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677893641) (lf 1080987063388209219) (lf 1677893641) (lf 1677893641)) (node (lf 1368215) (lf 1144031964640034902) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1153042459476811868) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 9445624766435030515744) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (node (lf 4362592315) (lf 9372062999808240975958) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 792708304429465608) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 1071965570347876394) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1153030364848783430) (lf 1089541)) (node (lf 1384489) (lf 8412471988117571960860) (lf 1384489) (lf 1384489)) (node (lf 860169) (lf 806234503990509600) (lf 860169) (lf 860169)) (node (lf 69826572574823) (lf 1071933684510441484) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 3178861) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 9150449844055423057960) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967253) (lf 103366106349628) (lf 8120967253) (lf 8120967253)) (node (lf 2056437) (lf 8191246162823429537812) (lf 2056437) (lf 2056437))) (node (node (lf 6107389981) (lf 139648178307096) (lf 6107389981) (lf 6107389981)) (node (lf 12953526441) (lf 1135043457082949752) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 6051162634893771505672) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 1071944679627227168) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756950164884652056) (lf 139653010145376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 1112466082901360648) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 8707655911099364409352) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926620958785) (lf 7305757426680649449520) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1351813) (lf 3260721) (lf 8781713142954398154832) (lf 1351813)) (node (lf 6789194545579406164104) (lf 8265006121918684200988) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6510223439) (lf 1112497970618089508) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485231) (lf 8707754992490189996044) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482931) (lf 9298239969427482083368) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 1112518863621029958) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 1062930883168501780) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624093) (lf 95668786282536) (lf 6241624093) (lf 6241624093)) (node (lf 137451705688242) (lf 8855401024664405458996) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010329633) (lf 6936642379230459625480) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224522429) (lf 8117459195324550135844) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8265006124671624773784) (lf 8264852997332330070040) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421873) (lf 999897532694511624) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032807) (lf 8781541966586139164680) (lf 8121032807) (lf 8121032807)) (node (lf 141303956250849) (lf 8781641067768174051376) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 1071986461069115496) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 9298239962830412316700) (lf 103915460010125) (lf 103915460010125)) (node (lf 981902380739747986) (lf 114361222430762) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 70926084202545) (lf 1071933684510949388) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2080563219) (lf 3277185) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 1135009372222488634) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766869) (lf 1062963873282097232) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 792721502327144480) (lf 2089207) (lf 2089207))) (node (node (lf 121508719763613) (lf 15302230116) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 9150666030031676768320) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490593) (lf 8191075019440519381000) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711701987074490430) (lf 1071946878650482724) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10773348927598900822020) (lf 6862999526919656341528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595480224) (lf 806232303625043980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255283307) (lf 9445732839631948070920) (lf 8255283307) (lf 8255283307)) (node (lf 3211529) (lf 8781587031169715273788) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 9445669823322025230406) (lf 286727)) (node (lf 3154452519) (lf 8855473066865280729112) (lf 3154452519) (lf 3154452519)) (node (lf 15436669062) (lf 98416223141908) (lf 15436669062) (lf 15436669062)) (node (lf 130307900350637) (lf 8117288045344570212364) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 11745353863) (lf 3293533) (lf 11745353863) (lf 11745353863)) (node (lf 1071961176731410598) (lf 1116987276863143976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553853078) (lf 1153019922709741616) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507057660081) (lf 7305703368091958116372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515577) (lf 1135030262943416416) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186910) (lf 129754385449064) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 17114816747) (lf 8707800039481580060704) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 9298276029010826690656) (lf 4228341807) (lf 4228341807)) (node (lf 59930430972003) (lf 990866690986557448) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023808577) (lf 114356189265962) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 8191345275000580702288) (lf 1409392645)) (node (lf 57727649128485) (lf 837764099160358940) (lf 57727649128485) (lf 57727649128485)) (node (lf 876611) (lf 936847139521822752) (lf 876611) (lf 876611)) (node (lf 61030076833839) (lf 792710507210866700) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 8855446054063609479208) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120868889) (lf 1153024870713393212) (lf 8120868889) (lf 8120868889)) (node (lf 2056439) (lf 9445624759837960749076) (lf 2056439) (lf 2056439))) (node (node (lf 1270064576834273298) (lf 105563585773596) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 16711622825) (lf 7822284274044454305838) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621446814) (lf 7305541231908302716936) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 114852675792889672121417788) (lf 936838887815594020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10625756967207516209176) (lf 139654083887216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356260913) (lf 806234502379896840) (lf 35738356260913) (lf 35738356260913)) (node (lf 1108016365720846534) (lf 7674692286165279014920) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 116061638501487749844697152) (lf 8117459201921619902512) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 8707863122861712195676) (lf 10134560903)) (node (lf 828759099802173576) (lf 9298023790048298139676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16107962577) (lf 1112503468176310308) (lf 16107962577) (lf 16107962577)) (node (lf 1144046262788374702) (lf 8191291194421656813580) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516071190661) (lf 3187075) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 1008901985586118702) (lf 1482805) (lf 1482805)) (node (lf 1126021967399051474) (lf 1153057307581481030) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16712114389) (lf 9445795896623801139220) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537319477261) (lf 117659019165736) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311931) (lf 9372026952319524274228) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313297) (lf 8191020976244990836744) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104127525053) (lf 8781541981979301953572) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 8264898033328603856920) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 74774777495560) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584161893) (lf 936823496263729160) (lf 7584161893) (lf 7584161893)) (node (lf 9482770506747171700928) (lf 1153018270220877872) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 83572078723204) (lf 3211591) (lf 83572078723204) (lf 83572078723204)) (node (lf 846773498580074636) (lf 9372080982320913285148) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241820693) (lf 12013338666) (lf 6241820693) (lf 6241820693)) (node (lf 62129722695729) (lf 8117288049742616723476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893319) (lf 1409091) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 1080969475228827712) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 1071971072536854608) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131113) (lf 8117414157129253093408) (lf 8121131113) (lf 8121131113))) (node (node (lf 121508719730829) (lf 17047060606) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472877) (lf 9372062987713613070400) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345375905) (lf 9445453616455050592264) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358887615) (lf 936845484885409834) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413499043) (lf 9371783742546483036184) (lf 99517413499043) (lf 99517413499043)) (node (lf 680003) (lf 806241099718197260) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 8781713103371979554824) (lf 15906726115) (lf 15906726115)) (node (lf 3178765) (lf 8781641074365243818044) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522847) (lf 8781641079862801956934) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 9372062965723380514840) (lf 11745435815) (lf 11745435815)) (node (lf 7047094343) (lf 936847138716516372) (lf 7047094343) (lf 7047094343)) (node (lf 139104396091565) (lf 9445453618654073847820) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1425566) (lf 3277151) (lf 1425566) (lf 1425566)) (node (lf 62126769446959) (lf 7084360464600666636328) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 936852081955274803) (lf 5839167513) (lf 5839167513)) (node (lf 1085498367919390896) (lf 7305757411287486660628) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 101715631349897) (lf 98966247473176) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 1117018063457157220) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 140754065293416) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 990879885931806752) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749213) (lf 138551351017536) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341855) (lf 9150621013826612281444) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 1071931485487185928) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590897) (lf 120953259130922) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 9445723872015111913552) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 1135001674567352348) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1917146) (lf 135800424300576) (lf 1917146) (lf 1917146)) (node (lf 110620845065368920025317422) (lf 8191201122429109239820) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840616371656237074) (lf 3260783) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 8486529186987256873000) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 991257) (lf 936857582130823238) (lf 991257) (lf 991257)) (node (lf 2056419) (lf 8707800032884510294036) (lf 2056419) (lf 2056419))) (node (node (lf 2214830093) (lf 126454307012636) (lf 2214830093) (lf 2214830093)) (node (lf 4094124075) (lf 8486529190285791756334) (lf 4094124075) (lf 4094124075)) (node (lf 53332690051153) (lf 630578721601978376) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768189) (lf 8117360116132747804708) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123705863954585) (lf 5829873772398985314328) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567473) (lf 1112485874110955528) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870067985174806694) (lf 8707709954294892953608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358969585) (lf 8191291214212866113584) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1368199) (lf 3408183) (lf 1071977664976060508) (lf 1368199)) (node (lf 1342130966965370923) (lf 8486511165991677591580) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16107962577) (lf 135800692736036) (lf 16107962577) (lf 16107962577)) (node (lf 62129856946281) (lf 9445669791436188024844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 1008905284121002036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861204) (lf 1112510068198965328) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549813) (lf 891800691847544864) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 136350717116456) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 9298239979323086733370) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510223393) (lf 9445399573259522048008) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513899808129212) (lf 8707800041680603316260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11208532131) (lf 9150341748868272947224) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728417) (lf 1062924286836965384) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258153) (lf 8191345235418162102280) (lf 7047258153) (lf 7047258153)) (node (lf 9482761497348356702400) (lf 891816087292264508) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 92369178402948) (lf 3293515) (lf 92369178402948) (lf 92369178402948)) (node (lf 1062952877763625100) (lf 8855446048566051340318) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482325) (lf 140749501890602) (lf 16443482325) (lf 16443482325)) (node (lf 70926084153425) (lf 8781370836397368541204) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671546503) (lf 1008889885857701912) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 963886880033259604) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 1153035865829670992) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140754200477940) (lf 8781496943784004911136) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 990895282853224588) (lf 105565196386356) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139100905971869) (lf 8855446078252865290324) (lf 139100905971869) (lf 139100905971869)) (node (lf 9445746397716005126304) (lf 7305649318299359805448) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445881521099734106334) (lf 891816085010481194) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692598437) (lf 8265096191712208519192) (lf 125905692598437) (lf 125905692598437)) (node (lf 1867908) (lf 936825693676134412) (lf 1867908) (lf 1867908)) (node (lf 1126030764565946594) (lf 6493920523659648335884) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293453) (lf 8781650081564498575420) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 8781650087062056714310) (lf 1204359)) (node (lf 15503515811) (lf 7084261378811794538524) (lf 15503515811) (lf 15503515811)) (node (lf 7047012361) (lf 135799618994196) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399415980) (lf 738667311682322444) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5570207763) (lf 3391845) (lf 5570207763) (lf 5570207763)) (node (lf 1369155862660497448) (lf 8264979106917989695528) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 991319) (lf 990895284127760444) (lf 991319) (lf 991319)) (node (lf 974965) (lf 846758100785922068) (lf 974965) (lf 974965))) (node (node (lf 828746454143238280) (lf 123155503644696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1117019162968784998) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 1153057310131617900) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 8707863089876363362336) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293663) (lf 136353804124246) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 9372063014101892137072) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 7674638242969750470664) (lf 16443547813) (lf 16443547813)) (node (lf 70926889525313) (lf 1062971565098647594) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074117765) (lf 3440943) (lf 9445732879214366670928) (lf 11074117765)) (node (lf 101716705222821) (lf 9297969746852769595420) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989319) (lf 1153057305031344160) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 7674737324360576057356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564863656) (lf 8855473075661373751336) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 761947) (lf 1112511167039520838) (lf 761947) (lf 761947)) (node (lf 1859763) (lf 999880488116797460) (lf 1859763) (lf 1859763))) (node (node (lf 4093878293) (lf 139648446742556) (lf 4093878293) (lf 4093878293)) (node (lf 104466222637234) (lf 8855274923874838855732) (lf 104466222637234) (lf 104466222637234)) (node (lf 8657838175) (lf 5903624711100845686792) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719085) (lf 7305757420083579682852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454621) (lf 7822122132363240767512) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 936847137911209992) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498665) (lf 8117459179931387346952) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751841) (lf 9445669811227397324848) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122313) (lf 3277117) (lf 1153043558988316766) (lf 1122313)) (node (lf 130304007577765) (lf 9371954881531346681884) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 1153057305299779620) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 999876090070286348) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230218758660702340) (lf 3408255) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1144013272942362676) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441811996) (lf 1112511167710609488) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 991351) (lf 1062937480237760544) (lf 991351) (lf 991351))) (node (node (lf 103914654638229) (lf 12483657786) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658630518499585720348) (lf 9150593972437638709312) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 141302345490653) (lf 6936696422425988169736) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 8707854084876131860516) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 29139809902627) (lf 963864888458526744) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197630113) (lf 1071931486091722760) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032745) (lf 9445723832432693313544) (lf 8121032745) (lf 8121032745)) (node (lf 3293443) (lf 8117504244514963456060) (lf 3293443) (lf 3293443)))) (node (node (node (lf 17985404941) (lf 3293521) (lf 17985404941) (lf 17985404941)) (node (lf 11142328850567662002214) (lf 810742502201393192) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1098999269653364884) (lf 936847140595564592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363565) (lf 7674584206371291693076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910037) (lf 1080949679992627228) (lf 1677910037) (lf 1677910037)) (node (lf 1466519) (lf 1008923975818674262) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 135804450832476) (lf 1826911) (lf 1826911)) (node (lf 140754200477880) (lf 8191246169420499304480) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (node (lf 9298023808194401697948) (lf 9150593984532266614870) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023779) (lf 738665112659066888) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 990900775847247914) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 8855401009271242670104) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839118407) (lf 990890333708189708) (lf 5839118407) (lf 5839118407)) (node (lf 1639371844329750628) (lf 8117234002149041668108) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227925) (lf 1153024867290644540) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 936857581124190278) (lf 286725)) (node (lf 8412526040113556504708) (lf 9371954879332323426328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 1112518859728715788) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091627) (lf 6936696424625011425292) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11543879812) (lf 3195229) (lf 11543879812) (lf 11543879812)) (node (lf 16040468655) (lf 1026915284315570216) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951430) (lf 135801498042416) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507191877809) (lf 936830091722571796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797321) (lf 1135030259721961539) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 1026943871886327904) (lf 2023591) (lf 2023591)) (node (lf 69825364353055) (lf 122057804021854) (lf 69825364353055) (lf 69825364353055)) (node (lf 16980599019) (lf 8117504229121800667168) (lf 16980599019) (lf 16980599019))) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (node (lf 4362592303) (lf 9150666047623862812768) (lf 4362592303) (lf 4362592303)) (node (lf 15772442787) (lf 846751500763217928) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 1153030364848504874) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 872488965) (lf 3227941) (lf 8781713137456840015942) (lf 872488965)) (node (lf 26940786663433) (lf 8855193845887406506012) (lf 26940786663433) (lf 26940786663433)) (node (lf 745551) (lf 891811143248035872) (lf 745551) (lf 745551)) (node (lf 62129856897071) (lf 7305703363693911605260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 945853788350218387) (lf 3195245) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 132503030849709) (lf 9298023796645367906344) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510256153) (lf 1062952878165819452) (lf 6510256153) (lf 6510256153)) (node (lf 2007267) (lf 891794097059708948) (lf 2007267) (lf 2007267))) (node (node (lf 1270046982769180690) (lf 92369446043676) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 12953526425) (lf 1144050656337707128) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479638) (lf 630578717441228808) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852675792889672658419804) (lf 8781713116566119088160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 87046201075363972919820312) (lf 138553766936676) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325167) (lf 806225706286743560) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 8781442887394336833544) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926084087873) (lf 846773493948710960) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1105927) (lf 3309873) (lf 9445795929609149972560) (lf 1105927)) (node (lf 828759099802173604) (lf 8486367050803601473564) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7583965263) (lf 936838887815667748) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452463) (lf 8781541968785162420236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321931657349) (lf 3375481) (lf 86321931657349) (lf 86321931657349)) (node (lf 1532083) (lf 9298275998224501112872) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 1071965574978715718) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 1071938082557460500) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888187405) (lf 98967321215016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 8855446060660679245876) (lf 1548349) (lf 1548349)) (node (lf 6510321745) (lf 7305577260705321746440) (lf 6510321745) (lf 6510321745)) (node (lf 139104664527069) (lf 8191246171619522560036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453079196) (lf 774711505085333528) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421857) (lf 1112511162878771208) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500754985) (lf 9445624753240890982408) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956119745) (lf 999895881279586352) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 92919001325703) (lf 3408193) (lf 9445804952201567518828) (lf 92919001325703)) (node (lf 130304812884133) (lf 9372026939125384740892) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 135803645329450) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 1152998479011577868) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 3309953) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 1008911881190768704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733455517) (lf 1062963869255565392) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023655) (lf 8707655924293503942688) (lf 2023655) (lf 2023655))) (node (node (lf 103914386137229) (lf 16107536496) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 9298239982621621616704) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 720650714149552136) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358985951) (lf 1153011673151111204) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10773348927599102173188) (lf 7084360455804573614104) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 9445602264933327044768) (lf 806234502648332300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315742763) (lf 1062924286098735112) (lf 7315742763) (lf 7315742763)) (node (lf 3227913) (lf 9445669817824467091516) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3293467) (lf 8191345269503022563398) (lf 286739)) (node (lf 2751782919) (lf 9150666008041444212760) (lf 2751782919) (lf 2751782919)) (node (lf 126458200121478) (lf 846775146168942612) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104127639725) (lf 8191075021639542636556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11678236806) (lf 3342685) (lf 11678236806) (lf 11678236806)) (node (lf 1450033) (lf 1144008874627416104) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 1153057306105086000) (lf 6510272597) (lf 6510272597)) (node (lf 141303419117745) (lf 7674638249566820237332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88520954912905) (lf 92369177608216) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 1144037462198173792) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 130853897093224) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 8781587015776552484896) (lf 17114816731) (lf 17114816731))) (node (node (lf 999903581619609750) (lf 123158187999296) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341791) (lf 9372063005305799114848) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971941) (lf 999873890375516168) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023743073) (lf 1062963868517138474) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483134469) (lf 3375401) (lf 990906274210873424) (lf 2483134469)) (node (lf 57727112224777) (lf 864785696924631068) (lf 57727112224777) (lf 57727112224777)) (node (lf 876635) (lf 936836691409895456) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 7305757406889440149516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801122309) (lf 3342701) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030833321) (lf 9150593959243499175976) (lf 132503030833321) (lf 132503030833321)) (node (lf 991329) (lf 1153057306910392380) (lf 991329) (lf 991329)) (node (lf 2023651) (lf 8117504222524730900500) (lf 2023651) (lf 2023651))) (node (node (lf 1270064576834289682) (lf 116558702215196) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 16711622809) (lf 8265006131814288850990) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915530088606) (lf 7674476113383164837896) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 114852565098911132447113276) (lf 90166933143588) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521357631641) (lf 138555109113976) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356162593) (lf 1112479277041090568) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 8117414143935113560072) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304359002361) (lf 8191246178216592326704) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 8781650099156684619868) (lf 11208302727)) (node (lf 828759099802157192) (lf 8265105201110486532124) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1835217) (lf 990890335318802468) (lf 1835217) (lf 1835217)) (node (lf 1144046262788341934) (lf 936825695286984716) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108257235077) (lf 3219847) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661720085) (lf 1080959579624177710) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 990906273405468723) (lf 1810525) (lf 1810525)) (node (lf 16712114357) (lf 7674584212968361459744) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 125355600674856) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 8855301948771138011194) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 666607518621007880) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131228) (lf 8117504231320823922724) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2885984291) (lf 8412471985918548705304) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728441) (lf 135798813687816) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129454227497) (lf 8707800026287440527368) (lf 62129454227497) (lf 62129454227497)) (node (lf 9482770506747171569856) (lf 7674737350748855124028) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 92368171745412) (lf 3162443) (lf 92368171745412) (lf 92368171745412)) (node (lf 1062952877965025444) (lf 8264925058224903012382) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832804051) (lf 16576741418) (lf 14832804051) (lf 14832804051)) (node (lf 70926084186193) (lf 8191075026037589147668) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429659287) (lf 12080144436) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 1116998272247857216) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 1071971068510322768) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034793) (lf 8191201133424225517600) (lf 8658034793) (lf 8658034793))) (node (node (lf 846764701413179532) (lf 102266258800686) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139101174472861) (lf 9372081002112122585152) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942032) (lf 738665108498317320) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358756543) (lf 990888681219162154) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905692565667) (lf 8265006119719660945432) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674885) (lf 846775145632071692) (lf 15369674885) (lf 15369674885)) (node (lf 16846266603) (lf 9445795890026731372552) (lf 16846266603) (lf 16846266603)) (node (lf 3195149) (lf 9445723861019995635772) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 9445723866517553774662) (lf 1106053)) (node (lf 11342766215) (lf 9372080980121890029592) (lf 11342766215) (lf 11342766215)) (node (lf 5436399625) (lf 1112503467102568468) (lf 5436399625) (lf 5436399625)) (node (lf 139104127590573) (lf 6493992581253686394892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11678236806) (lf 3293535) (lf 11678236806) (lf 11678236806)) (node (lf 62126769446953) (lf 8855247895680004816936) (lf 62126769446953) (lf 62126769446953)) (node (lf 794711) (lf 936852088599216188) (lf 794711) (lf 794711)) (node (lf 9445818464107209818288) (lf 7674692292762348781588) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6789122479188201341064) (lf 102264782405656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120705081) (lf 1135032461966671972) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195679) (lf 1071986465699643500) (lf 123710025195679) (lf 123710025195679)) (node (lf 9372081034554964132026) (lf 8707854082677108604960) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793629) (lf 139650862661696) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 9150666049822886068324) (lf 12953575611) (lf 12953575611)) (node (lf 15369789605) (lf 1152996279987814408) (lf 15369789605) (lf 15369789605)) (node (lf 70926889590881) (lf 1062970465587003434) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11074084997) (lf 3260715) (lf 999913473465630800) (lf 11074084997)) (node (lf 97318121824421) (lf 1144008873822109724) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 1062947929088426016) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 8707709956493916209164) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080961229026328744) (lf 8855464068462118993960) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12691900407449786155032) (lf 1112503470458011718) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056403) (lf 8781587009179482718228) (lf 2056403) (lf 2056403))) (node (node (lf 4093911069) (lf 131951865233436) (lf 4093911069) (lf 4093911069)) (node (lf 4228341803) (lf 9150611976940543574062) (lf 4228341803) (lf 4228341803)) (node (lf 70925010329693) (lf 8707493781512778776584) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180253) (lf 8191147092427720228900) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454623) (lf 6198808653873847435288) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567457) (lf 846775145363636232) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454243941) (lf 8781496930589865377800) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358904001) (lf 936845486496284720) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1630343) (lf 3424567) (lf 1153042459476688988) (lf 1630343)) (node (lf 1342130966965346338) (lf 8855446047466539712540) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 102157552558725185994768402) (lf 1062947929356861476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084202605) (lf 8191345237617185357836) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568007182266614972436) (lf 1080962878159061044) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839366271999406669852) (lf 999913472794427443) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547861) (lf 936836688792338464) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569877) (lf 138549740404776) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 9298122889031309770816) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838113) (lf 6051252706886319079432) (lf 8657838113) (lf 8657838113)) (node (lf 9335178535360133824700) (lf 8781587017975575740452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15235063971) (lf 810742501127651352) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 1112518859460280328) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098345) (lf 990866691792273416) (lf 8121098345) (lf 8121098345)) (node (lf 3162371) (lf 8707755018878469062716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 9150666011339979096094) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832803989) (lf 140754065293354) (lf 14832803989) (lf 14832803989)) (node (lf 70926084153393) (lf 9445453623052120358932) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14429708439) (lf 94568469520412) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 1008922876307046484) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520860) (lf 1153035862407045200) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153058410315284664) (lf 9445579730438756728864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282651824268) (lf 123157382692916) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100905906333) (lf 9150593983432754987092) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564843680) (lf 7674584199774221926408) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099734106302) (lf 936852081955274794) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229469349) (lf 8855392002071987912728) (lf 125906229469349) (lf 125906229469349)) (node (lf 15302557828) (lf 936847138179645452) (lf 15302557828) (lf 15302557828)) (node (lf 1941613) (lf 6936642381429482881036) (lf 1941613) (lf 1941613)) (node (lf 3326221) (lf 9445732868219250393148) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3293473) (lf 9445732873716808532038) (lf 1335431)) (node (lf 11745419399) (lf 8264852999531353325596) (lf 11745419399) (lf 11745419399)) (node (lf 860241) (lf 1062947928283119636) (lf 860241) (lf 860241)) (node (lf 1135037413930598572) (lf 891789696731267084) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 188435) (lf 3359079) (lf 188435) (lf 188435)) (node (lf 1369155863667154990) (lf 9297996775047603634216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 712729) (lf 1112510066856788028) (lf 712729) (lf 712729)) (node (lf 1007733) (lf 9445579723841686962196) (lf 1007733) (lf 1007733))) (node (node (lf 828750302635278472) (lf 131951596797976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1117024660526923888) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 1153052358504087662) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492541) (lf 8781650066171335786528) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342732825) (lf 131956428636256) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 9372081028500401651824) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 8117360100739585015816) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889394241) (lf 1153043558988234794) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1155205) (lf 3178801) (lf 1062963868517335120) (lf 1155205)) (node (lf 97318121808009) (lf 8264979100320919928860) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 98417296883748) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 8117459182130410602508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (node (lf 434227) (lf 9150620980841263448104) (lf 434227) (lf 434227)) (node (lf 778331) (lf 108863664488518) (lf 778331) (lf 778331)) (node (lf 1728691) (lf 8707863083279293595668) (lf 1728691) (lf 1728691))) (node (node (lf 6241361941) (lf 95668115193886) (lf 6241361941) (lf 6241361941)) (node (lf 1126004373065261234) (lf 8265006135112823734324) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338081) (lf 6051198663690790535176) (lf 6510338081) (lf 6510338081)) (node (lf 141304224719069) (lf 7674692301558441803812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123708011454617) (lf 8264843990133075312664) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241712) (lf 936823497270362120) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66528037642343) (lf 8191246156226359771144) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751809) (lf 8191345257408394657840) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 22541666164743) (lf 3309885) (lf 8781713150650979549278) (lf 22541666164743)) (node (lf 103915728511117) (lf 8855464061865049227292) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 98418102239274) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913489) (lf 8781650055176219508748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 864793394579767354) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890978005) (lf 114361222627408) (lf 123709890978005) (lf 123709890978005)) (node (lf 1040503) (lf 1153009474127347744) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682645) (lf 12886310976) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900736126696767516) (lf 9298167925027583557696) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123710025212065) (lf 7305631303900850290696) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747998) (lf 999889284209819684) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 55528894308389) (lf 1008900884732313624) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 1153019920025387016) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 999873891047030792) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 8191291220809935880252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 147336437276676) (lf 3342673) (lf 147336437276676) (lf 147336437276676)) (node (lf 11142328850567594852390) (lf 837764099965665320) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 1112503468981616688) (lf 1761367) (lf 1761367)) (node (lf 132507192107217) (lf 8117306064141126238228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143619768329) (lf 1144000075715338268) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564839) (lf 1035945573582946390) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 1071977669606621276) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849851) (lf 891800694129475616) (lf 8523849851) (lf 8523849851))) (node (node (lf 6375612447) (lf 123157785346106) (lf 6375612447) (lf 6375612447)) (node (lf 9298023808194401632412) (lf 9371954913417183887446) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772459235) (lf 8707601867903835865096) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 999907975236206634) (lf 2105473) (lf 2105473))) (node (node (lf 6641602578041397330052) (lf 9150548914451132366872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912860231) (lf 999897532962947084) (lf 6912860231) (lf 6912860231)) (node (lf 1639378441600868458) (lf 666609717644263436) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277077) (lf 8781713131959281877052) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 8707800060372300988486) (lf 548869)) (node (lf 8412526040113757855876) (lf 8486529178191163850776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15436792007) (lf 1071955127001006092) (lf 15436792007) (lf 15436792007)) (node (lf 132507057873069) (lf 7305631306099873546252) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11544002701) (lf 3244381) (lf 11544002701) (lf 11544002701)) (node (lf 16040452263) (lf 1035922483570327592) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1062947930162167856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419347153) (lf 990873288056324116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88520954929301) (lf 1135039055815114819) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023575) (lf 1080987067414872160) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664186958) (lf 1071978769118249054) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 8191291205416773091360) (lf 16980599003) (lf 16980599003))) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (node (lf 4362592287) (lf 9298240000213807661152) (lf 4362592287) (lf 4362592287)) (node (lf 1053968771944571042) (lf 891787497708011528) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023808625) (lf 990906273405468714) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 9445795924111591833670) (lf 1409359877)) (node (lf 57727649128487) (lf 9150341751067296202780) (lf 57727649128487) (lf 57727649128487)) (node (lf 876623) (lf 1112497970349654048) (lf 876623) (lf 876623)) (node (lf 69826572574767) (lf 7674638245168773726220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 9371810772940340330536) (lf 132503030849705) (lf 132503030849705)) (node (lf 991317) (lf 1112518862949941308) (lf 991317) (lf 991317)) (node (lf 2007251) (lf 8707754996888236507156) (lf 2007251) (lf 2007251))) (node (node (lf 1270064574955225106) (lf 11544002588) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 16711688377) (lf 1144052855360962684) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973726) (lf 6493884492663606050824) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 114852675792889672658419772) (lf 9445795903220870905888) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516225564) (lf 136355548954736) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 806232303356608520) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 9445525674049088651272) (lf 131407143526599) (lf 131407143526599)) (node (lf 116061638510497148659695712) (lf 8707709976285125509168) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 4764803079) (lf 3326257) (lf 9445804936808404729936) (lf 4764803079)) (node (lf 792726454291169416) (lf 8855301932278463594524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192783) (lf 936847139790258212) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 9445624755439914237964) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466531) (lf 9372080988917983051816) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 1112519963132674118) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 1153002877058088980) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477269) (lf 102265856147496) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026805) (lf 9150666023434607001652) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838173) (lf 7674512142180183867400) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527037) (lf 891802893152731172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008911880453079192) (lf 6862945483724127797272) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 74773770428424) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274537) (lf 8117504215927661133832) (lf 7047274537) (lf 7047274537)) (node (lf 141303419248833) (lf 1062946276331290672) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820755) (lf 120958292295722) (lf 6241820755) (lf 6241820755)) (node (lf 70926084186217) (lf 7305631310497920057364) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893331) (lf 10201096216) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 1026926279700283456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766813) (lf 1112518864292118608) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 7305757417884556427296) (lf 2023639) (lf 2023639))) (node (node (lf 121506572181645) (lf 16644407416) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138605) (lf 9372026958916594040896) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890896033) (lf 8707583853505326350344) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358985919) (lf 9445795905419894161444) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 95119098552483) (lf 9297969744653746339864) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602263833815416992) (lf 98415686270988) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960491) (lf 1071931485487693832) (lf 7449960491) (lf 7449960491)) (node (lf 3260681) (lf 8191345264005464424508) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3326235) (lf 990900776652734534) (lf 548883)) (node (lf 6912548903) (lf 9298239960631389061144) (lf 6912548903) (lf 6912548903)) (node (lf 126458200121478) (lf 891811142442729492) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104396091621) (lf 720652913172807692) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1294470) (lf 3162463) (lf 1294470) (lf 1294470)) (node (lf 35737416622121) (lf 8412499016312405999656) (lf 35737416622121) (lf 35737416622121)) (node (lf 712789) (lf 891816092325429308) (lf 712789) (lf 712789)) (node (lf 1153054011731837136) (lf 8117360107336654782484) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 101715631349909) (lf 11543969816) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 1035953270164340836) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424395685918) (lf 135805658841192) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816699) (lf 9445669802431304302624) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 9372081019704308629600) (lf 8523341883) (lf 8523341883)) (node (lf 13134604255219359170596) (lf 74773770354696) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023743041) (lf 1071971067906097194) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 8707854109065387671632) (lf 2483200005)) (node (lf 57728186064937) (lf 1008900885000749084) (lf 57728186064937) (lf 57728186064937)) (node (lf 1486246157188972610) (lf 1112503467907874848) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 110621361578709332567834702) (lf 7674692288364302270476) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 9298167911833444024360) (lf 132504104607917) (lf 132504104607917)) (node (lf 794649) (lf 936857579513495603) (lf 794649) (lf 794649)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 8412580084404233699374) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1843297) (lf 8117197971152999383048) (lf 1843297) (lf 1843297)) (node (lf 114852675792886373586534460) (lf 7305703376888051138596) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 106113677910173) (lf 139654620758136) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222010417) (lf 98415417835528) (lf 35738222010417) (lf 35738222010417)) (node (lf 1108012517094375590) (lf 8191201120230085984264) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304359002353) (lf 891809490222497840) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 9445732885811436437596) (lf 13355786375)) (node (lf 1342104577880973346) (lf 8855401011470265925660) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1966289) (lf 999897534573559844) (lf 1966289) (lf 1966289)) (node (lf 1144045712696983726) (lf 8707800028486463782924) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 837768498280611892) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725718605853) (lf 990906279244038224) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549861) (lf 8191093047033168429088) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384602653) (lf 126455112319016) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 9298023806540972556346) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 8707529810309797806088) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131196) (lf 8191291207615796346916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2886000675) (lf 8486258962213521129496) (lf 2886000675) (lf 2886000675)) (node (lf 106115557105825) (lf 1062924286098300936) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032805) (lf 8781587002582412951560) (lf 8121032805) (lf 8121032805)) (node (lf 9482770506746634698944) (lf 8117459208518689669180) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 756688309476966532) (lf 3195211) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062946280693858444) (lf 8855247890182446678046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785941) (lf 135805524607018) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084186161) (lf 720657311219318804) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10671546515) (lf 16107044931) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 1135012670757371968) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 1112519963803762768) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121032761) (lf 846764697855688736) (lf 8121032761) (lf 8121032761))) (node (node (lf 990879889489035404) (lf 131953073193006) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 103915996946589) (lf 8265105231896812109908) (lf 103915996946589) (lf 103915996946589)) (node (lf 1013431976714698912) (lf 6493992579054663139336) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140204578824415) (lf 96764002959402) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517413531813) (lf 9371810764144247308312) (lf 99517413531813) (lf 99517413531813)) (node (lf 1867988) (lf 891811141905858572) (lf 1867988) (lf 1867988)) (node (lf 16040943843) (lf 9445804897225986129928) (lf 16040943843) (lf 16040943843)) (node (lf 3244301) (lf 999902478349353020) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 999907975907491910) (lf 1204357)) (node (lf 15503532199) (lf 774706007795548188) (lf 15503532199) (lf 15503532199)) (node (lf 860231) (lf 1112510064172433428) (lf 860231) (lf 860231)) (node (lf 1135039063399416036) (lf 7305649320498383061004) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430824) (lf 9297969753449839362088) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120967255) (lf 936852084572684348) (lf 8120967255) (lf 8120967255)) (node (lf 1153054011731607728) (lf 8117414150532183326740) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 720660063086346376) (lf 105563317338136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825541145) (lf 1144039661221429348) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 1112519965682810988) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 9445723845626832846880) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749209) (lf 126458199326806) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 9150666050922397696102) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 6936768480020026228744) (lf 16443613413) (lf 16443613413)) (node (lf 70926889590849) (lf 1153042459476590634) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1122437) (lf 3309867) (lf 8707863116264642429008) (lf 1122437)) (node (lf 92919941079177) (lf 8855247889082935050268) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 1112518861070893088) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 8781496932788888633356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83418980840616371656237060) (lf 3309935) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080969475564880044) (lf 9150611973642008690728) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794139) (lf 990900781685899334) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 9445669795834234535956) (lf 2056371) (lf 2056371))) (node (node (lf 6241394717) (lf 136349911810076) (lf 6241394717) (lf 6241394717)) (node (lf 8254873643) (lf 9371972905825460846638) (lf 8254873643) (lf 8254873643)) (node (lf 53332690051105) (lf 8781280757807751200776) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067180221) (lf 792723701350400036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677893785) (lf 774704908015468568) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737953509409) (lf 891811141637423112) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500755045) (lf 9445579717244617195528) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358772929) (lf 8707800048277673082928) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3178813) (lf 8781713149551467921500) (lf 13355901063)) (node (lf 103915728511141) (lf 9150593952646429409308) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 1071955128611618852) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 990868890815528972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 1116991675178090548) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861148) (lf 999913478498795600) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547829) (lf 999887084515049504) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 139649252048936) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 8412724209487914467392) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010214945) (lf 720650709988802568) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872510601273245884) (lf 9445669804630327558180) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1017911383462019235) (lf 864785696656195608) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 1071931485487259656) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642281) (lf 8707854069482969071624) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227907) (lf 8781541995173441486908) (lf 3227907) (lf 3227907)))) (node (node (node (lf 147336437276676) (lf 3178833) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 9298239963929923944478) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 846775148047990832) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129454063665) (lf 6493992585651732906004) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642887) (lf 864776894858919964) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 1080980470345105492) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703452) (lf 1153057308252569680) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315284664) (lf 7674737335355692335136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615890572) (lf 131953475846196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7084401006900703232156) (lf 9150666041026793046100) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214430625952) (lf 8117306057544056471560) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9445881521099733975230) (lf 103361072824362) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130181) (lf 9150539907251877609496) (lf 125905424130181) (lf 125905424130181)) (node (lf 15302557828) (lf 936825696293617676) (lf 15302557828) (lf 15302557828)) (node (lf 68726792478821) (lf 7305577262904345001996) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178773) (lf 1062952873401057340) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335443) (lf 3326241) (lf 1062958370959196230) (lf 1335443)) (node (lf 15503581351) (lf 8855148809891132719132) (lf 15503581351) (lf 15503581351)) (node (lf 663561) (lf 1112518860265586708) (lf 663561) (lf 663561)) (node (lf 1135039063399366828) (lf 936825693676060684) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 679955) (lf 3408231) (lf 679955) (lf 679955)) (node (lf 1369155863667154984) (lf 8265006128515753967656) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8120885273) (lf 999902483382517820) (lf 8120885273) (lf 8120885273)) (node (lf 111830139851395718072385586) (lf 7674737328758622568468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635262088) (lf 136349643374616) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 1135039059036438640) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 5460866824533992112136) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889361469) (lf 9445732852826087604256) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293657) (lf 136354475212896) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 9372081032898448162936) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 8191147077034557440008) (lf 1892455) (lf 1892455)) (node (lf 70926621089889) (lf 129749620686890) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 1071971067906293840) (lf 11074183301)) (node (lf 101716168319113) (lf 7822284264148849655836) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 806241101328810020) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 8191246158425383026700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (node (lf 483379) (lf 9298194933431208296488) (lf 483379) (lf 483379)) (node (lf 745555) (lf 135802974437446) (lf 745555) (lf 745555)) (node (lf 9224480056518695862450) (lf 8781650059574266019860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093878285) (lf 131951999451166) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261234) (lf 8855301945472603127860) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329681) (lf 666607514460258312) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 846766896878944292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 864779649745649816) (lf 9371648634557661675544) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241696) (lf 1112503466297262088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161895) (lf 891787499989942280) (lf 7584161895) (lf 7584161895)) (node (lf 141304224686305) (lf 990888682024828976) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2751537159) (lf 3326269) (lf 9445795937305731367006) (lf 2751537159)) (node (lf 130304812916909) (lf 8855473069064303984668) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 108863664209962) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 9445732841830971326476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 1008908582655885370) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218715) (lf 135803645526096) (lf 139103322218715) (lf 139103322218715)) (node (lf 974951) (lf 7674638256163890004000) (lf 974951) (lf 974951))) (node (node (lf 103914654638221) (lf 14228488276) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900734477227950108) (lf 9371954901322555981888) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 141302345490641) (lf 7674566185375712411656) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457138711704186634747966) (lf 8707863092075386617892) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773132748219717271556) (lf 1080958478770372632) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9445602264933595545776) (lf 1153057303420731400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 8707863076682223829000) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 936852083566051388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293049477) (lf 3277139) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 864785697729937448) (lf 11879702695) (lf 11879702695)) (node (lf 6376054855) (lf 990890336124108848) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107185) (lf 738671709728833556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619751945) (lf 1080956277062393896) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564823) (lf 1080981569856733270) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 1153042459476590643) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 8707755003485306273824) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (node (lf 9298010295745849426076) (lf 9150666042126304673878) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 8781388844198808289288) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 108858631045162) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526040113757855906) (lf 9371909843336049639448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912925767) (lf 98415686778892) (lf 6912925767) (lf 6912925767)) (node (lf 1639378441399517284) (lf 9445399575458545303564) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293461) (lf 9445804925813288452156) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p41950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110414683e31dfe155c8e49011098246ca8e7cfd5051a390c8d788cd107e0a7414f82770446025400a801d00923704012822900f23d243f9889710ba04fc8e6c361059609c40fe51afa35e470e024808ea3833f541d9843720321df4146852f239240442ae91c307c63bfc45591c1112e390c3f991cb829601ea8e4cfd50286109426b888b112e21148e3c29d238b09dc04950af884a055c85751c38a5e109c2fe8fd507661df421b91b9051a15748da83e32382390c0a5807b0fe61fb444b88cd11ca205c3d584b3035547061d990e7237f13b44c951bd883e37028ddcfd90ed23f5a8dcc4270bfa40628dbc161010546d621385fd1dfd46ce2948b59236318e434a51af8fda229421385fd1b82390c8d6c02500f146ae8b8887aa353109c8c751a78dce1b8c29651a58dce1b8c29251a385f21aec2d651a1847e01ba8cfc1630391467604b80d6a3373bfc8c38e06a333154c77c5197826601dc04c912a901722d440550cd8d06192a071c1290256038c8668180a32b1da42945193806e01ba8c8c22b217d45160ad9144a263228c45588cb112e20143f99130a31f45fc03c518d89b2462e2c4918988ca0fd28c3c72302ae46162fe9183a0f601ea1ecd15d11150f261e483d90611460616482c7004145fe83d85fca2fb15142a98f10a2f7044c03550bd804a08c485e517981f2067c037917784460a7a8bac7d30c7e1f328b9c33312b545c644b8844a2df061c293516da2da45bc29c8545209d45be8b690330a6240ea8b6c53b0aa2151c815516ba0ea102a8b4c04108ea0fc203bc02b028a01da8b3c06d00d60ca408c5165830606141845163806e0fca8b0c02b22bf01f483d85faa2bb225c455515b80860fd28acc3290239455e21885268c7318e4219515581e2121a882c6e3074244123bbc6e30eed454e37e86dd0f02189c3af40c78586031c18f82e4a2a318440fd826c86770b1419d514f8d0211428a6cd9d08463efa8a5c4710d7d3b860e690788df31b8437c4e039c06050477051498aba13d28a3c58907ed21d643a842ea28b0b7c1bd51438fea218443e433b873e0cea3f2c8c30fc9450623284f0a27f0c8c037513d919a2292883d10705a544ee2d3840aa2730e6c3da83e491b30bc41f246fb8dc21bea46bc8d911ad44de17f83e4a26b06ec1f151338132049a898c0770006049a897c74b09e944b62118fcaa257049c894d07d0fd5449e22b8488a24b16241f9486790ce21a446a512391922132890c2170b5d1bd637086f4a23f19e4337866320851bde37086f6a12f1b8484b511d874a1922889c6cf2225433617590cd1021213e0ab8e9a8fbf1f7c42742d3857a0b4a88dc6e30e061dca88cc31b07bd231e46488c6a22f1b3c3a842e985860ba288ac7030e9d444e307874ea223068c887c7ed221b233440b4e9782823a5a885ce5702663c4a45dc6e10d9a0c8437a47e18fc222ec34f51098af616ba883c8651097234442551058e1e1dda428c7e110a20baa44ec8d91139440e36b82e69cd705040998e6aa0e70b1483942e385860b8a173c2c305cd41ce3879072a20317942fe50ff8e061dd287ec9e1094627623fec0ed02351d5e45a87fc85c30b0c17047538eae1a8c3a950fb94422a4c1a68a98a1f30b143848340a1ef1b9c0768457090d27c637086c913e143d6367875521e71acc2ce5087858a0cea553c6e121e5218e368875487830e141e082eb210e218a4f9c6e113e50f9e372821b0b0616b208fc6a30d6a11ea08bc11f05e6045a1f1c3e705de0f8a551caa7153e1e2455150f386561b2c37c50f196be2e243d08b8ca1df0bbc17e8248a1db2d8c5cc8785173543ae0ae847509e543a60b090e7807a020a872c3290495438e0ac90dea1c3032486fc03901050f1e1eb83c706114376133803b0109436e191824b21b30bf41ef50d78072059c04150d5864e1bea869caad0dc2272c8638aaca1a300f41f9427b84f60bac867c83b219b232442a50c98dc24322865c03d0109432619586fa93fb0c8c19481c693ef0964042424d81da0472123c24705e209324f8c32b0df112364f889f713fa123450150c7865a1bea4f9c32d0df127c624b89f9092227ca24bc497094627c2862c5610a55430e10f857b0b59430636486f2a17f00b485ec07921770a6c85cc7ed119a20fa85bc08f012201b403580f507460ca483a50b5919620ba859c231053542c618d83e0a15f01ec856c4d721571fc4854c8b51111429e2f490a70032075c2d785990c8e0fdc30b870d0da2116435f50a78436086432450a58d9e1afa3eec7dd106d428e2f48432a1431a2c2284829912e20a284fc4c70d7d427633e85e90c31426e4668830a0f300b483c8078a133179c13c8250a12f0cac37bc6c70ded4256036806b21270ca4122509191a222f2847c823119a1f8a846c6590bf5422e2f285faa1130bac424908791b2214211ec23d00d9421607f81a2a10720bc46587eaa10319f422740c5874e1c0c062507f82160c2283ec8cb100941ee45588970fe541e60f090778fde209646188248f6316342fd40c58dc6146c3d88776817302e40628020a0eb1b9410b8308a0e70e841a141f783d207dc0105071865203b4244811b20df013c205506da0da2e5c2e68abca0db16d42dd8ac0a0d7085c2d6506981da121a1dec30d068e0ef22d1c5790b45419e0f381f10041) (q (ReplayFast.packedGroup 6 0x232c4668681105e20fc7238e4123e60ecc048829f009208c469551ef827e39128f6c13f1c7d473e09f8e3aa35f061c8d791c3119a20fc8e785610126071413b83a90539473e8038e3b238236e2733c427084a399c0bc920d0bfa390c03d87eb11962014769d2230251399e8f685051922473c1468ed32386489c1d9920b0ace10fc2288e670d0247bc6e2522d8d0248ae1388964a44f470c905843f1cce09c44b289690d021d4a905d0191c7e47046de51ed8a0a32448e791e18ac21132733d1ed1b85213608783090d7a1222282cc91051a109c733920b109a3f447ea8ee71f9a17f445288a9119a22d440b88e11112476c21f8fd723c23f641dd85430f5214140d351e1884a1a04228852f0aca135c7e7484da4160a3442691db825e47460418859810e00ec136484da4163244733884d10b205e48ed83b1084e10948e891b90bfa10fc8129227034e205c4668807110a049c26b80992022435c75351db8762109c80190070bfa229446688170a7a069a8dac42723b6401a426d1b51146232c402882f23c205e4212884ca3c3478404952298a5e1142913c52f0a86453c81351cf884e401c8c28e3a9da7109c8d788cd107e473a733d20b1da604bc7338ee721be04c47494e679da604bc90590df026a04ec73350b3826a3bda769c4271da63f542fe88a5119a20fc45188cb105e20149058c911f9a3b9c146842521663f641f183bb13260a743a9827721ae024c7498179226542ce212855f08a21a047e98fd7216605e4093800d21323dca859d1c3012636a413b90b29da7482c42c817903163b4c1d8828d084e47442fe90871f020ccc4bd8983130e1f041f151d18762109445188a51152232c46688b5100a205c41f885b111204a409381a1053a0d841998097013203e413b82cb23a1489623284d8a3a3024400a8e83084a435c06d846509b23dea769c85902f210948da8ed3114521668e883b110b1476e8ed85fc90b3109c8ed85fd012609dc14e883f119a21641ae922386663e028edd1db114947468da91d1114a024c4668277107e0a6c1188efca417482c90f8ee7026638b290fc13f026a381a905c42724163f548c28e2ca417109c90f83b1241605e49118e430bfa22944668817107e068414e8277020a486c6955223a43e0ec4213807b0fe61fb444b88cd1156211440b85fd053a068413b810524363702905c427235e233441f921f0762473e14e8277012a01248e78d2b230a37028e7c427239e390c2fe88a9116a216c905835ca39f47048e7521fa36a460c70347f590c21fd2903c55d098243aa8ddc13f00f542be0bc91ba992342bc0bc8437084a32440c38fd12372228c4658805243e481c71f521f884a3df40948143027640348f8d0d71d453df61998f7c992342bc0bc8437084e47c47e88fd51dce06242fe88a3114a22a446588cd116a201440b8889192236a49048e2d0062487c910c12f0105482621281332261324621385fd115222d444488a5119a20fc40b88a31196201464884391fae10dc7e891c11c5a487c09b81311f9e3a4c90e8fd90aae0eec904521f992210e47eb84371fa2109409380991d26487c7e7921d1fb2155c1dd81a6a43b1da490e521f884a153426b521d8982059c2ad84f323fe149290dc0490121486608281a0a41306a4030829e903722d440d51f1883e42bc0bc9209026a47c290bc83f053947c61d8842723e217f46e080490122485613b91f524270a74908c82f241f232c41e51f1876247c2906c425114644c446588050252482e1998e1ca41346d46ae88a30092232c41791e10121481e09f9130a40b2334442520386663dea769c8cb100a213676981288d370a7c118901e85ab215442682eb0d360b52900c8050dce13040c48179084a3b4c0968129013204bc73384f323ff11bc2444ed386663b4a8fec015003a47328f8c8a5119a205c8ddc553034d46ce1118068a15f10e48d98437084e42bc7e88fd91faa3f5c64891bb0bfa474c4548fcf116a22248fe8ee70ac647c28fec4250a9a479e09b84d6a15f10e48d9843723ce470c8578dbd1b862ee46e285630ed247c6294852b098e023c8f1c051091142be8f3843723c642bc8dc88a5119a20fc0498277053608c480b51e3887210dc8d991f108820a343a986991351228645088c911b942be21c84372366479c8f88563215e023c049805300a209dc8f187690a5247ee29584c723f31b9c24451f78666261a8f1c427084a331c8128cc5079217f40e381c51146229445380f9025e056446588cd11863aa4402883f0ff6026401380af053a0d1c09550afa3c6390c8088443215d47d6213827723be3e028f1c427084a17f48e088a91c7a22d40a1888923c547ce213827723be38728f8d1eb23da47bc8e99019238238fa8f7d0272382391a8f6d025238239128f5d1b723d3005404751e7887246cc21b8427084a470c20f91d11b8247642fe8dbb0a9a053c8f2c8a92152135a8f1c44309ad478621382771da6477e1998252a3bb130429451db919a20fc8e351d99b7a370c6e291d389821da48e951d7886e10e42138f031df63c048cd87691df2475626091d38ab614a28e8d1c31ab946ce21391b30bfa2294466883f083e470c6d483b3238d47260a784d6a38300948d451b39faa0ecc8e791b3011e00548db90110a9647228d9cfd50766470421b90190efa) (ReplayFast.packedGroup 6 0x3a7c04c81611dee04bc8e18db901fe009c05887fb118621049284819a016156c26084f502c240248e981790312332a34dc505087210dc40c8ed30d36486438b81870126023c029805120521c8c6618cc1204a3be48135029830e32dc65c9013202a3be61e482890ac61da43e681c7065a0c22769d00d0e46406234dc505103245240bc8ed31dfe40441d8854d029e48548f6921b103a370444b88450d353b4e3918ef907623b4c90d9028a293141440c91c3237a1c8c814c41f1b753b4e13b921324d12066703828d103221660b08859236d3aae26091489033381c21b88191df63aac0bc8ed29f0b0124018806c9da70ec421b813523e2489c40288cb107a205414f81a1044603e407f8f851b793aae21b91c31d55207e430881e9d57107c6de48198872381c2828717084a20640bc818919961c7477f8557026a47b440b88cd100e3b4a665c4c1205249147818cc919960ec409a92491d5649b60b384f708ee11bc935d201086549269138805119620f440a829f0342088c07c80ff1f0a3712922c4c10ab61da427892318a4a449e3739126a40317c42f786bea3b309dc14e920f246140a626090291e02156c1d8813509ea059c7549227100a232c41e8815053e068411180f901fe370c7c2c049006201a240cc5050e2e381c40c871d0766485404948199032474c78183b1012609dc14e8f85233720fc84d8e66903310e421b91c323b213048148f010ab60ec427a84f1025e059c2328ea901fe026401380b10ff6230c40c84430355381e28284271c0e48049018437233649240c391c3248a49ac8c38421203d49ae210900ea4d309dc7338f7aa493109c9245267830e465290cc71d0e3e4042901d0070e4640028cdc5051c0e4804212919b0762052c8e587f30fd61fb444b88cb119a21144028817053a09dc049817923da15349018128a403390c3918e3ca337109c8cd8ef8a3db0ec40d34e078a0a381c90091ed200e486471d52659cce0ccc931c835101604a290cc71d201615a438b8427027e46ec3f987eb112e232c4558845106e20142fd92190b12498c0bc922724be3a7a931c09524c300541f951ed8e2e10dc71f90190e3a40742b491ed00f61fac46588051efa3a8c92fc15d243f11d427c4f7d884a02647be812aa4031c5c21284c10aba13d4278812f02ba11949008e3b243e3a7a900c439084a480438e8e431d4e487e03d802b01321fac3f788cb118620143fd921ea403061c8e184c109f6109490091d900f600943f587ef1196230c40287fb24c2474c92f8eaaa4c31094754925f8132487e095834f016948662138277053a3de41a58252a3af005400e91d6a403391c8ca8e44a3af09c41004e079c0e475c71d8ef72006472c0a583b10fe61fb444b88cd108a205c14e82770122012491a8db8a3af10dc77d8e3f0762472c0a587f30fda225c4668845102e0a7413b8091012601240bc92191b79381e7038e3b1dee472c0a583b10fe61fb444b88cd108a205c14e82771dee0244049804902f248646dc4e07851a10e490f91d71dfe390c81283b123961fb446688171c0e497c2ab91ff82f2069a8ebc5050e3a381e90f84390a0a1c5c70391d70762472c3f987ed112e23344228817053a09dc8578092a3af13045f88e471c8a156c8e9876909ea13c40c4852523fe05b2703c4390982475c7038f031e0246ec2ad87690fd614944659200a4bf474c1f1827112b9497610182db0611496e1388a2ca4b3495c804843f2005495e21c84372035495631f925384e22baa928c29d04f23de2927c0ff004e493604c80aea22b13048e991150a5146562b19194a4971dc42945249a032461c80652478ace1132922c4271a5637048c38dbaa48709c48438ae0a4831da4325523f8d0248f61388a3089cf139c219523b8d8e1d5291cc709067948de07c8062a46b14f408281aaa4670ccc1ae5231900a20bc9138e671d052a767338c910bf92a5e54e8347152d47d631d8432a3bf0c941ee51db8666399c1ae882f1196215a8dcc53509ad44c621291309ccf109c8ef4c91a16a228a282c28d1cce476c64885051cce438c7498fd5084e46e40bc922723df203c2fe8861115946e68718e93084e10948f58fcf236b17f445488b5111246d2648ce67051a476c64851af9d5210fc7514c919922399c2828427235e05e40c391ef21c647d48dc85fd087e3a9c8129227100a232c41e920b204e48be2b5914ea3eb14147338c91235e05e40c391ef21c62294466883f23ea482e3be83b3053a09dc0488015236e020c3a981af132547d645188cb100a47d421f920b244f1094899520ba4163aac911c56b08a1482e75486811d5547d680e91f38ad611328f7c427084a401c2fe88a3119620148e7c12906663de28d7cc911cce1414213842523d6023c049801504ee46bc0418159239e17f4753809923ea3e0441b8333112e203409551cf884a229445488cd116a20fc444829d07661134297856b09ae40528dac46b09b146be8f591c3084e109480391b51b7240042fe83a91146229c45488cb118622d440287fb1112135c29781c5038e056407c8e9f0132009c0958347015d399e2828e671faa38b48e091a91b52008c015804924163a4a733c5051922399c09791af239e47b421f91f323dd4836024920b821a01aa8f9c427028604fc7218e3d0bfa159c45188a508a2))) (q (ReplayFast.packedGroup 6 0x3c2c1d88435087a410c260842524e205e409a92790e2e4a0c942c35d025241f442b528386663e3293cc435087a410c6738ce31e0549c6294921f8126471e32184329fa313047e8828d07c6109c90f83b124aa17f445188a51152232c46688b5100a20fc42d91c702f204d421a83b1051a263c34a927102ce292c27984330da217c43a75255887a10d438b871d19ee411c919ccf31e05487e2608435084e3c3c38e83b30bfa228c45288a91196233445a8805107e216c90f8179086a30b414f829d19ea04bc09d84f308ea39a290fd1c31abe0a7c1188f089fa33f4421d8435084e40ec81b871d22fe406a7e8c43d086a13048dd83b11fa248766708ce51c9e472c3f98897108a0a7413b809302f2433a7e8c3b1087a10d4213921d02f233c438e85fd1146229445488ab1196233445a8897100a20fc42d87f323960a7c14e8bf7026a33d6105843d084a0d741b082bf061e0e2c0938333013a3f42678ce5319ea33c4867521d87620a3421e8435084e024c2948277243a1c742fe88a5119a485a90ec3e324aa411a8ddc4271e163c3c704871d0bfa22ac44b87f323753b9e282843d087610d47738ce119ce40dc67290431e16474c1d88179031204d48678e4f243a381c7598717244e20144658f8d10ae48ca867c135076210948e587f30fd61fb444b88cb119a21144028817053a0a7c09381290342082c1c5809d06660c5c7e8c2eb219e09f2773c5051dce3f4421385fd114a233441f8817087610d490f8f07026a0ec493c8179053a068413b921b020a372293cc3b1238d487e21385fd115222d442d88a5119a20fc40b88a31196201421e84350982483c90f876923a614940bc81890dce4874938c13507620d7491383331d09487e1d88425053a0a7c13b921b1b9e08a47aa803b012605e409a91bd024e0d840d08eb5012e0b2c07c816701a9483e21e8435185e3c348e9817903124874734813b244d3f462138ee70bfa22ac44b87f30a0a3f4480dc43b086a392c8e58f069fa314142138ee70bfa22ac44b87f31fa2228c4658805086a10948e981792036472c09a81290666387a8f9c425239604d4913812706c206846fc8097059603e406c501b9c1204fc8984fd1887a10d478691cb1ca13b9e77387170a0a3f4421a843b1e0e04d41d891e302f2406c90d8dc9237a3abc0b3921ea3c710d421d91c31b92106c81a519b8b1217ea80dc277053a466c7c44fd1887a10d42608e0709ea13c4786812f02ce0ec475a84c1087a10d47e88dcf237a05e401e847308da478a7e8d1c3243605e413b9227053a483c4024ee78a0a1c5c21e843b086a109c2128ee71c963c1c1d891cb0fe6225c45588450bf60a742c48277012605e481a858d1e9e010c1fb8475232e3aba773c4c109ea381c728812f1e1a0ec48e587f30fda225c4668845102e0a7413b809302f2068425781a69c7f1da471f469b86663e3a282c5050d363f5480d8ee71fa23f3c38d91f31fb13f467739247203528662b384c1143213c2773d01b0d363f542828ee71f9e1c6c7ec844d0abe3f4421f8f7d1fad3b9e80d869b1dce0a346658fd124e2435c74992790aca3f641f1928182020eec93fc917022e01248e1803124fb03a48b35279887e3f5c773828d08a21a0493e52718d36406c7738e2d24f214bc2b28fd9077645a47498077028a49c293cc69b1dce406c6658fd1051a49e493ecfd907c60eec2a1898c83e307c493dc1f307e549e621f914f1fad49de0be92518a7a48d608281a2a433040401380b0a35f135480ed20510f1406e34d8fcd083a3f4a769c8a5119a21e271fc7cf0f920c9c1ee818b051214a4218864a9c0f474c0c492448d37141470392190d3638fc80d90270abe3b4c21f8f7d2049406e34d85051c0e38fc90c8723202a157c806843f20263df6340844e8ff323343fc4efb85fe0f72703ce071c7e3a9e01e808309d60fc271fc44d0d35381e71f8e072032390c34d8efb084a05f48cb91691d4d3c0e92884f09dff11cc23692009df7491c77f4e3f9c0e1a6c282871d1c7e14bc2b385651e06391c80e83b1029601ec3f688cd102e069c91a81792386371271fc5050d36381c38e92471df60a341d88e3f04e2114434083e3203a14f45724e3f8e3a491c77d8427026a406c21f8e3f00f61fcc3f58897119622ac40285fb1efa16248d7920988ea49a280dc427084a391480d817d232e48248d785fb24eb11d40209146a4e7010c1f95271820249be3f8881b03553bee77d8f03087e453c780526980820fda928c473249311b493551e3a34e149c24480f123c5485608080b0a4271f3c3e4832707b947c629286e701ea12228f1d1a70a4e14a4244876505f603dc35f84330b0a00828ecc02b004e34aa8e7c8c30ff5381e34d8ccb8ab21132661c213051528662608559030e469c293808f08ae478a40cc04900d50cf6162833c8d37141438b828d1c0e1a6c80392030e3a206442c8717143205e477b83b1084a42cc665921b1b7246f474f81671986487a8dec0ff244e45260d09029900a3be64658814999705e486b91d89433400c77b83b124b242cc0be8a190125330e29791ed102e233440391ce94330a248ec81671ef2421c1998a189033402c2ad84c109ea058477b83b102ce3a7c09784f108ca20646618179244e2014465883d102a0a740d0827701fe486c6dc4cc382ce) (q (ReplayFast.packedGroup 6 0xecc21d843501c637248e98dd081c70eac1d783b3075210ec21a8c931c9640dc81d91c1004a15a403d834b0fd61fb446588cd100a1f8c21a843b19b23354023818f084a038c09582250132018c07e8eae99270ecc21a855d0982474c8d390451ca633cc8e088db8e2e3c0a16ac43d086a394409f8427086a10f48218e51087640e40c391c31b9e009403c87f3112e22ac2fd85890fda23343f187eb1196201442291c1230e40c414682d5053a0a7c13b8223045202548eb8f54917b115c35f42d5887610f421a90390aba011c6748ced031e10941d483af06960eac071812b044a02640318eb501fb03e40ae81c2813f027c282843501fa3ba416a81371fb604c446d42d5813e141421a80fd08763f7416a818b031222f421e84351fc6326464a828d083236ac024921b050e0c2401890cb010609b40b88a35847e044403448bd81fa141421a82d502f2027c7f08427117a1c5c2fe88a31196201491388dba1ae3a5245ec09f0a0a10ec21a80fd1fba130416a8189031605e4774843d1fc63f8464c8c95051a109c9228fe5077649b474a9227100a20344658897114620dc2fd8589237a36ac02480312436021413b828704da0c247ba823f04a201a40e5831f04050b5628280fd05a91d768f285fc85ab10d4096d1c3083236aa04fc505086a03f47748e2f0266141421a80fd1c5e3f8421e8fe3192610ec7ee8c97051a109c212807b0fe61fac44b88cb115620142fe85fb0d8604b40bc81270252027c37f88bd1fb605cc38d8fe50ed209c451a875d11b63f7c468858b05a922f62138ee900f61fcc44b88ab0bfa1c5c3f688cd102e326464a84c11c0e3f941dd81a70a5e3c0a16ac8bd0d3d04b62138fe1115617ec2c48837108a0a340498277053609c47ba822304a2072c0e68f3d23d2080207ec505087610d42138425025a0b5481590371e0e1c8c0a785fd1146229445488cb119a22d44028817107e216c44484d9199a05e407e4ccd8762470c6e4883b853e08c481a4831a5060d7e212928485ab141421a82d5025a3c2c1d8902f029e4a0c21a830f243637341af823120790e2e20c8dcc86bf10d42138425053e20fc4668807106204ac00682551f190c3e2138277053a3e3441f909b04a50b56096850506be04d46668179076210d4213842519e217f445188a51152232c46688b5100a205c41f885b11120d7466880fd09b109f61998d8881fb0ec41b0835d087a10d414e829f034209dc055921b01fa2ef467a40fd861e0e2c10582bd01fa08a416a88c910760ccc13e4cf1876210943918cd102522014465883d19e240b28d8c223053133c614e829f04ee08c490d8dc6999b04d48e183b1086a109c66685fd114a22a446688b5107e216c678835c9dcf0ccc7c84cf187620ccc6c4829f04623e2a668c3331f0d333621a91c30e462d8620c8dc6949300741004a41883640b250bc01d03f90d7e0968505086a109c2128f050e4617f445188a51152232c46688b5100a1f8c42d888906be05e40a1901b02510d7e2828435025a3c140a1835f0803406c1ae435f8a0a10d421e8f0d07663c3c3b48c2f025a3c14200842509b2135c232852f0a5214ac263835f08d6122473480ed01e200f406b435f886a0eac1d791c31abe011c6148c2d087610940b8803920360d7c071812b0596089404b8003246e036a200c505086a04b420083b1087a48742828435025a100452483b1087a109c2128a1702f205cc52087230bfa228c45288a91156232c46688b5112e201440b885b11121fcc91291f29483334466690cf1c91285e2828435025a100452483b1051a09c450b8a4107c61d4c577871d0e4640ca520c173145a1f1c5184a17851a10d421e84011482024c138828914920ec40b98a169493052c0a78e48942f28b450b8a2f07ba066419289b69483109c81891871ca110062138f0b1e0a461c704412d9dce29242ba8a490a0a3b9c678852f025a0ec42008135086a10646e691c302f2435c77c8eb288031414524812d026a14147738cf114920a341f1812d0762130421e8435251646c40bc851916c2291c5208433080218dc5224b618a5e10d40b384ed23c61c745b28b550866100431b8b60a3c73be475b51b18762130414683e32386469c8f18a47086646c431d85f10a5a025402884890d4e115c3a784f6a3c70ec40b3811723c61c748df51e39ba2472e0828916825b10d421384251e163c3c38e85fd1146232c402882f2036472c0bc812d001a095476a51cba38646ee20c8d5ea0370ccc76a4a498a0a3b9c678843b086a156c7838a49028e435c7574a49886a10ec2ad8f070762336c21e9039051a478c0bc91bb2036130c27084dd090a291c51f8a410f86124452451bb8ab60e641ee82f30319406e2ad8cdb19ae14bc80d816724da1efc523501b9e0e3abc77cd2270202201477c81a499e314bc80d855b086a46ec1d88cf11c9e052c94491ca99e310d421e852f2036156c8dd83b109820a34213928d02f233c438e85fd114a233440b928f826a47b2946c3e3012604d4945827123ea2baa945d0470d2a1c7452384ed16c9406e21d84351c963c1c0a583b120364a263f987ed112e23344228817053a069c943c2771fa305e40494ee78a0a3b9c21d8435084e3f4481d90371e0e1c741d985fd115222d442d8135087610d41ae927186663e227e8c4351fa2) (ReplayFast.packedGroup 6 0x216c61d83b123ea486c21986390be2149489384f10e9e1b1c64b8ced932a26343c48990992f37b48de8eca987713042ac8451149606240bc868121ae39c479383b3244e2014465863910ae149476d9127066613c438b835c90b72a7406884c1013e15642288a4b03120a34340842710b60ec48fa8091002a007404284330c7217c4292826d224e13c438b874f222617f43698203114a088c4668c39907e0a7a42dca9d01a2130404f855908a2292c0c48179051a1a0486b842718720ecc38e85fd114a22a446688b5107e216c1b082cb23ea024400a801d010a10cc31c826d0be2149489384f1222645dc1014c39884e30e461d8e75244e201446588a311b617f2525c0930c7e14a2398c4250e3e0ff62a784d681a30ff40688a9d013e1cc41d88a4b013d324e9298ae9a3ea024a525c28d19d20f8c0b9925a8e633c541468ce907c61d4c79383b30e3e2d521fec28d0a0a027c54e8a4b0e62324c1f183b10982494c1d8828d04e210cc31b83fd15d1324e0c583b1051a381c13886810ab2494c91f8b0707ba13bc1928af7094a277a398ca4b02f2027c2ac80d1153a0a340c581890e620f8c79383b324a633c438b8ae706bd1cc661a8e070d021cc419f827115c22b9e1998eda9497027c2ac84c101a22a7414691d30a520f8c52583b1051a324a525c28d07c6325c79340d1953a027c282843d01a22b9c5258cec99eb153c5ae4a4b82f20ec41468173247e0f8c3a98a4b0e3a1c8c6818e5919fe433a676c3b1051a470c67483e30ea605cc525871d0e4633366ed841b20a92b9e666809f0ab2130406883b1153a0a34213818919da0f8c9298cf10e2e17f445588970fe601ec1388ae5086618e42f8863715e21d3c8898ae90d8e2b9c57687890b6e3992678c4c109ea13c40b6846f0c7247e42924ced8ab2453a666c09f0ab2130406883b1153a0a348e9852907c6324a068ca9d013e0a3421380d1199a05e40b9923f07c61d4c07e8a4b0bfa0ecc8988e12999b0a348e18ce9084e33346b091871a4133a634081732479333614683e30ea603f48e08e1307662d561388aee81fb1c743918f1681a32a7404f80fd02f21564260842716aa03442fe8451199a01248fa8090999b44c469040d18ab2130438b871d1c0e13d42788d6b02da0344064881896ab109c2128b550bfa470445188cb100a04a41998e0096ab130438b871d1c0e30ec5aa40fd8ab213048e98529234e109c8e18ccd1a4203f46b54ccd851a0f8c5aa91c11c26325e1d98c9384e218e45754b558e2e1c7461c8f02953b027c146844d089e157c34843fb87f62d52520d1310bf925fe665809e875f201405888cb0fed0eae118829e861f157c226412d87620a72071c7af21fd027e28280e3025a027a16ac1870ec504b621a843b1fba061c09640e3813e141421d8435051a038c16a830f030e21640a1902a85ab027c0718505087610d41468427084a0c3c0bc8187206e216481587230bfa0b54451430f813e038c282843d087610d421391eb2386024c13b83af075612241878dcd153a36221d5c427206e40ac7c4872315390c3e2828435013e038c21e83af07560c3a450d1db18c51226450902f0e3e1222187c505086a038c04f809304ee47ac213829d107e2334452830f114217f2187d283061d228638e87230ec640ca1d5c09f01260a242828435087a10ec1d983ab09111d8e04780510b47158c3b491fb24cd0eae1d583b3210e09dc14684270b461d8c2fe4489811e014467390450ac61da4933852b098e12223b1c8a3114a232c466882f107e0a6c1188e671f15168e1a5835512b6260c4b8826d0c7e18f40f79151131226044a3897f0dba1d8c2dd820f1142168a1d7c09304ee47ac213904320621c8c2fe88a3119620bc7338f8e81c7027c282843b086a038c0bc81871c9604fc212807b0fd60b56465880524e204a2071c505013e0b5421d84352386038c42383af027e34b2423c13f19250ebe1d78847027e392a423cc970aba13048e991a72496211c5204c97827e393a423c4270e3a17f48e088ad192e21844234c99838a070419283de992f2fd4146829d053e09dc1118229012a386400a801d00a601441848271027607f416d8df8948304fc72943afa3860ecc1d78d2d1b9237440ab91d31b8d0ebe1ab83b314820ebc64991c102ae40ba649c1431c91290672591c1206d0ebe8e98e5323824112071c09f2386141421a82d50876109c0718d2d1b9237341d78837a30e371a1d7d1c3084e474c6e880fd8e3a4612071c505013e038c1d78435051a20dc727807b0fe6225c422885d053a0a7c13b8223045202547a98015003a03f48e648378a0a027c07183af086a0a3421388371481285e00a8a16906f10d421384250e46392403d87f30fd6225c4658cd1106e20140958f871077003412a43af886a10ec1d78e4b00f61fcc44b884510750ebe21a82d5051a157426091d3234e0ebc6718e4f00f61fcc44b884510ba0a7414f8277044608a404a8f53002a007446d91cc875f10d41468427075e29068e085fd114a22a446688b5107e216c14e829f04ee088c114809523fa38621d7c4350e2e1c7491940e3813e470c282843505aa109c07183af1a5a371c8c38dcc875f141404f82d5086a470c07180fd075e141421a91c10836393207ec43501fa1c8c1d7c41b207903f621a8a4081c7)))) (q (q (ReplayFast.packedGroup 6 0x1c6c76e4b55995632b41844a419936327418447fd94821ff420b8ffa961707cc1234a419b5a106c7f448a58776153c38d8b5c905f109c212882e909b478421e8feb1ffa0a34779844d0abe0f8c7ff87530ffb0eec38d899281c7034404f8505051a1ff40c391c3012609dc42680e32455213621e8e371b6a42f47fc47fd92fe034404f8505051a1ff44268e051c6238d467483e30ea638e41dd871b16a9213628280d1109a222620b8ff6909b141404f80d112fe1ff464b884c905f3bac417875c909b109c03d87f3112e22ac2fe85fb109a16242c6841b22c649cc6b8484d9ff61c6c7f4482f9dea1c6c77547fd887a109c7fe8e371fd601ec3f98897115617f438d830f1ffd1ed626084f28533119470640d181a2027c282843b051a0a6409783ab23a2491c09f81431ca90eae2b081872386024c04781c1038a0e5c0298051064a326422887b5218a1b9c42687fc8533027c0688505087a10ec1d58889248e0a64825922f20be0ecc38f882f012605e41af83331f3520be13b91db1f350a6621d843d1112491c14684271482438c8e8922f1a3617f445188a511962334402882f107e0a6402491c30062486c0bc81ad04ee2c2c03483b323610a6691790e30532024c0bc920b1615397638687769617489c760429984ee2c2c1d982991cba08c47338d8c9cbb399c7cc4b0b9cce3e72520c43b087a2224923828d1cba01248e1809102f20614138922f0ea63a5431f8a410e3a2c2c0d88a329483109c8278e5f0e46290274ac271248628c458f81af06962baa73ac7230bf9397621d843d1112491c72e8e751ba63a546f14e75887639d472a8e5f1d2b151c7094e75884e47048c3871d209d3976340828d245538be012823119ff01e485c829e96170a341d9871d15de2c9c58583df0f120c9c5914889884e109482e9247209a1c8c2fe88a9115622d444b88890fe613642328cff1cba01f4706c02307e133fe871846b1d7d2b1e26391f921892b165628aaf0f122b1a67ac46b0161038e2b0818701260a2464b8c9901c6023c0288053002a006c31f90c502ea1b9c893884d038e446406d4a19a1720a721d5c09f23c2034207ec56108a5038e0c380930ac2130450c84510a52469c52583a501c503461d580d10a0a10ec14680fd025e33d40a5814f23a2395267ac12f1e22055c8e88e0c81fb0eac068809f0a0a10f421d828d19ea0ec467f905d01fa38067be857081fb412c228868107c61d4c07e905e99ff027c282843b087a03441d58cf5051a33fc2978e13209a3df41f187531c0138461928efb023933fe67a828d19fe0f8c3a983b11c5e38061d88e95209d33fe228868119fe413268dc71d0e46413a681c049006601a23b5c76b0512192a67fc5491c2533d67888f1d1e36384c29784510d02151c78f43ab875604d414683ab025e141421d80d123a204fc70643ab81a2027c28283fb087610f4146856507c6340c68d91d102ce13b427083ab1e363af41d88cfe875714bc21d8cf51cea2ba40bc91f524360eac44b881d23d933d678f8cf507661c740bc8ae916c9346e21d8d1b082e416268dc43b0aca14bc2138d1b0762380438e85fd114a22ac466889711c21fcc3d5807b0dda396a700c41720b5324e64984e124b5346e2138e0d1e3e1c742fe91c1114622ac6b188cb112e012441787f3012201f413b800504a23b5a681c565084e3c7482e906107621c742fe88ab112e1fcc03d8e5d21ae3afc67fc10124fd33d62138e6d1e3e489c38e91ee908b0ec4700433f858a0e7c19f43ab8762109c45588450bfa1c741d543fb889a027a1d5cde30756416a068c09f0a0a10f414680d1025e0fec2ac8cf487f70a341fd812f19eb474442dc135028604fc70543fb825e130427a84f30da20fec88a818910b61d3c54ec76f2461216e3b4923087f704d409f8e1121ae04ec73940fd8e3e33d2068c85b013e034454e8505051a325c1f1875319fe3b6c0bc818b0312145428c80fd07620fec6818d1b0e3e3ba490d8f169dd3421c7ca833323ea2d3268dc52f051a346468d8ee9009200c490d8ef9010a0a1c7658309146a09b2681c71d0e46340a709c427084a1c8c3ae4d03a10e384a07ecc970ea60a341f180fd1e4e3c541d98cf18e3e264a07ecc970ea60a341f1842701fa340c2fe921b114609dc76e88cb076620bc6784edb992e1d4c14683e32386024c1448d0307623b7476d8ee90e3e3c5e20c8dd69dd310646f64edb8e3a3b6a76ecb6523ea14441fd4edb8762325c73a863b086614448438e130e460fea73ac3b1131d340e68184191acd340e2978427084a03f42fe88a9116a222426b84191ac133fe42d809f153a325c14683e319fe340c0c58e750762325c3a990871db6264c38f8e011f293b6e1d88e011f4139d6146809f153a216c6818cff192e1d4c1f1818b0762325c8438e751d2b1c744c94e758762384c717c7231325384e1d88f971c030ccc4bd4d039a06114267fc09f153a216c64b8753051a0f8c67f83b31c023c5438f854716b9381e199835e9c030ecc1468c9707c603f44c94d038126292c047863f098e01448fc852a99ff325c21384251e2e3c9c39185fd1146232c402882f19fe05e409483331db933fe049827719e3399c76e4c978abe453a61dc6b30be216bc327485b813e156426080d1153a0a3486b84510d020f8c52581790312) (q (ReplayFast.packedGroup 6 0x1b948844e3f8dc2431a71bc6e1218138d637090d49c0f1b9486147738dc61dca1a1c2c506850d0616283408ef71b8c3bd47758dc61dd2379c6e10de51de63718778814b0b2405242e585860b922d7c6e50b5d16ce37285b28b571b942d54e058dca41aa2d6c6e50b5916c637285b083af0b1c0eb4dab8dce41a2242c6e70909121e373848689171b9c24548b38d62468a449c6350a1a22cc45a889299d304e404c912b00f93346027803504793276184810f05b6035264dc04308e632662cd83f6888f13142234c938dda269a5b0c10d006601aa5aac46507e1292e6d584231fbd1fee46187fb016122de13f8308914b225c45b48a18bca458242cc75b0c69214e260855d22dd076e0ed80ae909b00fc100483180960134184480582c21d8e018808280e7105c7ef407180e20054039475d8d9e1d3a34dc56508a1122639184d681c704142a481aa81a3038c2448fe101a219ac7ef450585d61a7c84888528913034421a86711fa9081e212926483ff081c00c81fe888b014c143809088031b3c3aa42d588b2132a071c0d101c60b542008444888f130c35f444581a2038c16a90070cd64012200c43b206e19ac81a435fa4b210ec21e903885ab10d421b86712031038e068835f030e038c3ae8435087a229416a87530912024c1449087130e3b9c337928285ab03441af818701c61d7421a8093087a2294260855d238e14a2071c35f030e0b543b180d10a0a038a16ac35f01a210d416a80e286bf03441af875d086a216409a80d106be1d7421a885907620a341f1844508021a6c42c828d07c60ec4260892b237e111c2944401886a10f4452885907620a341f184010d371d4c4c9440190b20ec4200844782f220c2222c0d106be1d7421a8859051a0f8c2228435087a22946748c9d09820ec44ca84330f0217c46798ee7068225ea222c43519d23274260843d114a100428d871724aa49e2200c4c1243d0d7e2238445153a03442228447084a10040bc869b0a5e21341d8880519360d7a402c3b1084a22841998129100a232c40a81a691433e343918f86909b2d54426469b888e111434d840102f20a3406886511c7e1c5c42683b106be062c4508549131a24bc1ee83250646340c0b848a181a2111434d8651080205e40c5828d1c7e1c5c223884d07620d7c84388a091570f642ff48a18a9222ac13e897c86bf33441af484d884a3b5464c829324c9100642680d10ca21a6c2228447051a228429791c308020ec45258c9316c1292e9019001115636e2200d1c31dee2d5420048a1811e005400d809305121da471f85290992020c68d886302e20f74192831b01b52136223828d10991a6e222844701a2038c21e90311e1a410c0a783b10e461a6c450495f902e069a450d03120861c8c78683b1029e470c525484d84e21ff60b98926888f0344328828d0982156c2238e050ed238fc292873d0ffa21342194889826a04fc70447fd888e38148e98179051a0344328855b1c7e1c5c3b487fd0316381c71a8c9921ae130429286e70312257c136803b1112012490d8277050e2284184823f00d20c9419687d09c6b109c14983b120363b549078e3384a638363ee880c9c0f421c14682711c0e257e493895d12c213bc1ee832512be12944874e078762406c4ad4e058ffa10f422380d1208610f41d547fd888e156c0688651051a038c8e98e3f02f21c5c85987fc888f156c06884350ce2111c07191d303163e04843833312f9346e3e7923b0fa133a638f872320893276817866f2065326e0d3888509ad32667038ed48803326421a8b610801201e466880696c310d42128b6109ae222c44b885d06ba22ac13e4401884a3c1426b888b112e21742004c99886a0ec48dd4c93886a2d84391838a96c310d45b04b559e161c8c7824a9d828604d47824a4b9b9e22ae2128549115529060d58885a21a22124bfd18d0bfd22ae26b8885020a233440b81aa888b11140684831915619bc41848ab9dce0d7a452d11f208d22261d8835f04fa0ccc8de8e848d3705e434d835e90b33c2c3378f0e909b1b9c09784f308ae480409a8c2a905f16248b147fd9dee3de41d88e068ebb1d748038679204d1d7633786712015141621e9043075719ac81f40e381c6401c21c902481c71964338900881a3034404f850508760a34071812f07564744719875d248e05047f3475d887604cc77643ab81c604bc068809f0a0a10f414683ab23a204bc3ae83fb098215642798c9709ea11443688ae90e9e062454e475d9c6e04cc77943fb87f6381409b8e3087f704cc0a08eea81c7034404f8505087a10ec213842501c63fc47f983fb0ffa3f9c3ae90e3245e3a647fa871b23691d767f38ff1084e1094417852f1efa1d72417ceed1fce3fc414684510d021d4c7fa83e311491ff621d83fb051a474486b88591d323bb42268565226a4a047fa43fb887a10ec7f983fb0ff91d767fa871b0eb91ff67f38ff11c660a34213807b0fe6225c45585fd0e3648b47fa43fba48e0fea3f6c8cd0fd90fee21d8e33087a3fcc1468eed00f61fb44668817089a14bc2b28ff507c60eec8ff8c9281c7034404f850512fe21340718561030e1144049808f149618fc0288ac681c7027c071850501a225fc1fd88890a5e21341468c9707c61d4c41787fd0092470c018921b00da01ac0c58189050e0ca45208b550776) (ReplayFast.packedGroup 6 0x4c2e33f8648a6131da43265307874e1dea982c71709e14c0e27984f9096e1c5c980c7d9114617f24fbc03b13ed4bfe8ab8525074e1dd297ec5e90c2d4bee2608526a5f310c430c43c780a20f1a97bc55b20c14bd601c81670111452e23c914aa5e70094978c14d00f94bbe0a084bb09a94bb684d87ed0bca215403d80790246001412a52eba152134a8e8c61f0c321c148e8486d85de21b2974c187011d4a1680d84b925094b9e0c381c4a5cb1ae42f952e389e24b862f685eb25bf11cc23686bea5bb040c05852db8cd24b662f2858d0bf64b4c415c82b11594b5e3b4852aa5ab1cfc27852d3839a0782968c025259f17ec83d8078a18b026486252cd830e30ea965c02b00f14b262bd840aa58f156c27a52c583f60362961c5e90c954b0611f823720ce4afe0508308a57b431c09552bb81f2036a95cc47f0a114ace2f28875101e20e495951bb887a46ea0c4c189011d4ade0048062a56b15ec35f52b3a536049a958c4c9098e4a2a957c5e50bf64ab68ae8802a557132421952a98bca1f62921c7e124854a9e2f28854a54b15ec10d81ed03ad4a8e87083f0a543470c1d1921aa53f062c8e1529d8bca094294dc00d04a14a6638d854f09b54a5e181828a937f1d6c4df529589ea13cc36887050d7d4a4e04c923c9fd701247f5529184c20212946c17903454a2e2c885970d7d33d604c8cf4a50b42a421748bf809e22fa93ec0492386325693e806a8027202c0094a4b8436160c0eb407380e6292c0248c95006e22fe20488bf08154a0e242847f15f54a0618481111a0549fe07a848aa11b177c8464fe3897648f429b907d1fc549e693284d4a4e31b3c2ce526d887e1f6245bc08f116e0242932c8011119496e14382890611496623791d6a4af05f40d352558312062c18448b7874622da11ec035009208f2860c5372181494e26084f0a497028c231c48308c5491632985faa487233c393523f82fa12f48cb523d82fa12f409341db83b61f5291dc5e704a148e60288053061148de8eb8432a46740a40d1523196aa1352916c01d040548ae2f28255210601ea90ac46b2429489e08b890aa43b0264058520f8e8a11dc27b50cf8b32433a905c5992411480e29a84d28a0b0cd419b8504815307340ef80a90fad47fe133803b011147f61308086a3eb01f48f9c7570fe147be8e7880885070c8c1224239850608e28f2c1872385478e22291652385476e18e82e2a3af17b48e8c5eb0d7d473636b82e8a37f1fd443a51bd888e1afc2f68432a377179c42a51b580820fca8d8c8551121469e30c861d0e7e1a5a3d3c65b0dda1e9a8d1c0a308c5213600f820081bf213417240d981be005c06c518d8e8a111c2195185827244ca867c5e904b6433a8bbc7dd0ffd45be3f6807c9f9b00dc834407380e63f328b5c73f0c2d226e2cc91628ee300b40e6807d21064262141c67f0bd2013c01b906907e201b42048113021643dc8b587710506192a11cc04f006e41a48b183f100da04342c882390b5a226a8aac31d0db20b928a9c2612195454638b8616a263010c2cc83f6a257430c135470f8e061dea1d0c3a10e1e1dea890c57b0b59446613b829aa21b4594047809300a20a041845109811e014418450c38086430a87fc457090d43562f490cf8cfe1862863c80b085d431625e8875101e049a861c59907e5430625c84d4a0ff044c83f501b8972406a85bc7f500f942ce3f5807c9137226c20650918b2e187436883f6a0e300e406e506b88b60292834c04f00d541863b48524a0bf45743ed505b813204f4093505581de03cc010504f8e2e17fa826c71b0cde1802812c1cd04a1406e29884d49fff0fc47fec6d50b393fce02780209fe31c6c33785fc9fd70fc403590f708113f9e2c490d09fc33f841284fe391061352418c83100d13f8641c88749fbf050403d4fdd8ef61f2a7edc7eb00f52d860248b609fab015413b80949f3b074c0104f99897604a27cbc3db0d060ae27c0c153005601f27bac5fd1e7b10b426b4f1f8b2a166c35f4f1d8d9215ec2ce42418216090278ac46b09a93c461208070993b00fc64e4ef9806e013c0364eeda0fa12ec77681269de741f425d812b1ddb003c3ec4ee989763b7604c812a9db70154760c285012139ae25e889699d3041c087830898770a1404948e580aa0252471c4c3098a165435f48d18e1e0e8419e48cd84e2249a465c55d23b923262cf840a848308e412083089187015404748c18086080245fc049216d22d63558c3a915f04c48de489b88ae41c244bc02b19d11cc60a787308de304e473544978962125a2d2c6df0b491b6e36d86f08ec31b743b0475f8dba1d7a201c3e908050b3e15e82ce85a30af416843bd87060ef2436c2c524710d7e1af8869886a495a409c86910252186464886c85d72324175485f90c2217a41cc861107120ae430882a901f2184407480190c2200242ac8cd10a9208e4668822911f234444d487f912e239242ec89710b9115645a845481cb22d40724873916a238a3ebc8c30fad1f6646587d88fab232c3ea4871919622ba437c8cb111d1a7e460869e90db22fc34f445590fe1152217c871085d2156437842e900721cc21747d990da10ba175c85505d5039640180e480271f6400947db8fb6004a3ebc7d700251f563ea801287230e448a94e998dca448274ac45f22a9399e37190fe9cab))) (q (ReplayFast.packedGroup 6 0x4b6aa2fc6cb0de5517621685faa8b7018c00581e0a8b311b426e926aa8af1624939545587d212e421d87d8a8a7192432683a70be2146c3bb54518b120fba96dc22d25b5513e01b83f0a89b108c7fd544b80720222a24c5590895511e22b8484a88b01248e18037089a510e0d9806aa57b12e493652458bbe4912882c685089d41de0248ec09f3b0ccc2f392bc90b701647ce46db8ef244141cd837c87f7216c1fd431986321b6a433c7f300f11c9e83b92d2877f20a43ed4315862a1b041a586ff077e219c39342e38da60b8a3dec7bd064e1bda82fc5e5039a417c2fd54418d8e1bcaa1fc3a50ef11d863c286fd0ec150f61bd943b873a0d0aa1cc141256550de85a907d04a6093c216800d025550d683b81e2a7a312ec9e8912900f550ce3a184f48e031c043b0542f8d9a50baa18c099016950be19086f8a85b0c8436682e2a8571a243a0861aa8531f94031508f83be423c031534b873a421a897c74b0c3532560b1912e82230e8c035806d2696325408882130611509e14e90b900f9509614f9423a17201eaa10c6cb13e5507e25d833327ba383498e541d86d20f8aa0dc53908911ea61d9871f0f514ae625c92b8a833053403d541785360c4c14e541582d64ff2a09c15700f550460e690988e931d2435f540b8982502aa07c0550815027604e80e1024d503602a8020a817156429453fd80764ff2a04d201261d501e2a68448a80b0ea41bc54038076098c042540189760ccc9ee800d276d4ffe1d8814f01c54ff61318088a10b052484253e787664f9a98ec5e726394fee3e081c8a3d7061c8f553f980aa03d420453f78202068a51ac03514694fd619985e71de54fce07c81aaa03b407426b4a49802a29229f8c01d07ce102a9f7c75b17194fb631988b9907222e21c2c57b0b5509ee1c2827aa7d7005404253e98062021285dd0bb00f54f9e38f835ca7cb12ec44b519f879e467a214c429001e10ac9ee833327c720349f0c7dd04a94f7e0af825d01014f76199814302554f6e18e82e0a7b3053c8f653d785be07f29eac15b07a60e029e9c0a10212036a9e8c141024d4f3e855807aa72b179c9ca4893811e02440bc827711254f369988f80a79706c446153c98a664f1e21b8448a78b1c8c2ef917e993b0c7c067811a841f083c2d2401f807e0b7c101801f058e074c64e45a58af2169289dc05522754f0e21c8657089110be2f28333085e200c40587dd0256003499653c184d2021a9dfc3b1053d4ef625d8137024d4eee0a78537097212229dcc14b00f94ede83e90b502524a1c12753b58ce217942248ed30bf54ece218860509ed4ec607a84870d724ca27d3c3bb1f4d4ea62c88597088e13c275fc4270bf530866108ea908763afc9d48d510092470c8f2803719294eae04781c700a2014c1e44c21984222fc9d553af88ae4eb607a8486a75735449d4c4231d894e9e0e6929ca74b01ac20480ed22cd4e8e26b93a1a16e22329cfc55f0d0e112a9a9d35300f94e760c388c2a7371d0430f53998982156c96a5397829a3bc69a9807a9dcb3b9477853958eb618ba51ec33314794e4e01e83f695eb2c242558af4a72348240b6538f8aaa14ec78d4ee5876a3b927d3c55503550f861cc818d05e60f82772c3b31dc93bc677883bb1f4d4e3602a8408a7170c941f0522d802a48b29c4c01f04054e1e01b83f6a70b0584043538389d21b443a6538182d60222066c40b23f102f606680bd00411236243848c959f3c7c8ad4349959e0d24514834714590d265678349069a2b429bfc09900561a7c095537d890e103a567ca2b159e0d4c56e5375858a0b0c9ba4ae3a6fa2bbc56c834715c54df69be8add069e2b429bec34b06aa2b3a073c0eb01ce00829bdc63d081541c616182c920e14de60b193778e8613e29bac16307a61d0c1bd5373883a3eba0f2c22b059a07929b8c67b26254dbe0788020a6db169c207469f90161fc403e43c18fbe1a7a147c28f04160f029b5c4310cf6185a9b4c6c506b20b4c39785d58fbe23522dfc5bf0baa176455e4b7b882e10746584b7588622dc637286e30c8d015e02b840a96df00fc06a44998142035224bc417083a108c6dc448d891a125c5b7849909262dd25b7cb71094a2dea24bc4ab092e127c5b752bf807e036406b82c3257d4d9e9b393690bb2172c55b5369a6ce2b042e98b94a6cf17542ed85cf15694d9603d87f30fe242a426a9363a2ba11948a3536188d64d529afc5df08721f629aec6710891451e8a385faa19b1da4866535b883e35ea9acc6590bf94d5e0a084bb024d4d560a98f8126a742ac26a5351809e10229a7c3a305154d36099807aa69703cc074806aa69301ac036821321254d1e0189290a68b1d6c286534382d64d0612e8086a67f09dc719533d865209228bfd17f00f94cee7a388bf806e22fa7f5c0371fd5416e25d905aa67311ac80d5337901e223299ac33310ea20e41295333821e0f540e45331a2861122997c2d901a94cb62f28254a6571de43b982ef0d461bd2994c63d264f087c2d647078042460410c83088e0b1c143838432a64b0cb408e5323802a0074102532185124c7e0c28092a63b09e412943f593e22a9c1fa52cf805a1634967531b8ace114298cc05501211d7e37e875ea62f0e241df53158c721dd2989c5e90c354c463818776a37312e48dc530f898210ca986c02d00f1) (q (ReplayFast.packedGroup 6 0x10e4abf54898a9a0534a44559382c613e2ac8c31b0611563e02a840b2b1b4c6410f934eab1710fca4a5589820604f4058558786664c72ac2c3310e2e0deaac1c3330e3e261aac0c187012955fe2ef8632aafb0f64300557b82f2230aabcc47d02f241a2abbc08f0036035418d81beaaeb11f483442db85b60362ab9c5e71b2155c616d832ea60312ec980556f8dce1b8c295556d8e461802ab5c2792ad3179c0e68fe0aacf12f442ac8551161474e0c391d29c47179471155658e46050c26b5563a2023492ab0ce95081d468601a81132341557e25d842eaabb0e5c145524d826a03fc166924caab70ecc78754f18e4653c2aacc4571b560352aabc135292240a494755558cb254aa520c5372776053c520514982fa45249495553828e02c2aa8c5df087a1f62aa7c5df087a2152a6dc10129b5553640d8842aa970e6c3bc55498cde153ca9b55478e7a5022aa2c1432801550e21995418e220d02a9fc17d097a1432a9ec5a9081d54ee09a949186665242a9cc13b1db954de1dd871b0f55093674a80dd01ae0c7c12653bf8ce24efa2c3c1d50b0d54d61d8952aa9a709e4a6955338446080aa81d50327b14b1e26092c6aa63177c2fe552f8e46053c7ba47158ede1c52a96c16709ed54ae13c829caa53191420755278a3215d2a92c7550f95548e25e91b10a1154861b78202aa3f12ec9af529785fe4a5a7cec4bd1f395476199951b9c660492a8cc2c3058e080aa8bc16b04d954562d094ceaa2746ac14d408182ca02029dec8072779544633c911caa1f08fc11b8308aa1b11fc284528f82fa4a3aa85c16909e5542625d8143085d541e33486571f91541625d94d4a0c7199433b9062a3db04bc8f6439d873a0a2aa67c5e7299d540e14e950182f23f52a7fc18b29fb0a2447254f7a2ba1794a7b908aa9f73a5401054f9a5a63e2a899c131226553de3ee882925a60a4481254e38976538aa7ac277263153ce2f292d3105617faa78c1ab110a136aa77c2790c6953b68ae904ca603177c32c930090bf217c45654eb81fe4a4c406880929d320a4a2dc7e528b5539e16f8378a9cb003405a54e3826e1352a70c28903160252a6fc3bb0a86069aa6ed4071dda21daa6dc14703550ebe07f9293026202641d754d9826a0ccc98e8e0d292114260be84bd0a11431e25e90c72525535e89e883ea9ab04d421754d3876204d4199829d286e20f2a68c75b16cd4d3e461934f2631533e13c8632a99b05e447254cb87760a7aa64c14b034d531e0a581511cd1531602480352301530e140809307320ada426c0171099530616182c7040952fe02a88c3263210cc703851f081d52f60a581571e0906260288188a97712ec0a084d6a9733d34818923b1f0d52de37186e7030e14b2a5ac3cf070152ce218861aa21b00fc88681ff2646081411a823b29520b1c22a510d85860b6c8868303116f014c45b54b18502024aa57c0551186060c45b54ad8dca1b9ca55c055081d4ece30f93b30c3952a614081850119529e21c84351b855296299854b1bc5528e0868d02a94310d421b8dbc81e70a1488493210bd219fc32580f3056e1adc1ed8776a93f1b94207549d84be44ba91dc1cd2475526e0a690c0a933185c21884f0a92f351c9498dc8a92b12f43ec549383fe4c8c1538090a4db12e42f3926ca0eb08ec83a5491897a05f4094548f85860b141bf548d88ca3bc28fad1f501694f1e2a093c6a91710c430e5489884a135aa43d33100f944260c38092a0eb0b5c0ff4455a2ca4422079c2850bd21154760864b056a0adc04980f3074e0c8c83a54858dce03d41845483a8da077aa40c2b5056e0c8c12453f58e96058c7554859887e2162084c1091a054f760748118a7a7450ca03431382864fd20f2c02f03c90a3e189828e8db7446c36d53d182824f4218ac79706294e5621f9394a6ff04e49bf4fe3826e3f8a9dcc4bb27b910a600884288ec300949dc4455850a4c2a1f5c3eb08a91c0601993d287130e243b0438f871e1c02107c5bb041d4de62b49378a64b03b49924ee9827a3ba2a38c18b074a02529ebc03d07e14e9607691269d2b1b9c74a53458bce09524d8c9af132a1e5c4d840df81be07fa88ec3bb053941fe9f88020a0d312e42844ffb8a6a4d1274ec03f1d393fd688e86469fdb15ec7024fe5898215742794f11807e4f5a77ac54b08913a7616f885b19d22dba71cc03d0111219e3ee88669b6f131494542418cd617ea025c04b00d60904036404b809a012c83f8f10995b09a40424cab995632b4a268db7006e38e402491c324364ba40884e39a89a36dc01b83f108ca4e9471c8ff51fca3fb4a388e9d1dea430444687f528313f6625c93549d3b3f6474e8fe51fda51c47fa9339274a38e47f28fed111a1fd47c04fd9a89a36dc01b8ffb021a41a47ec5471a74a050471c4fe5a8e23f9492394809fb3105c7ec5481a89a36dc8b4803724f951fe345844ea8fb0cb437a547b8ce251e6a039143283151de00d80d6a8eb05c4873547384da432a9d2d44d1b6e00c49d28ef528e23f940418ffb082e3f6422681b91f994e960c7944d1b6e00c43b18ffb082e3f649d283f101923f32a38c41d1ff54e96018804f274951be2a98448a8db209441940bb81760082a35c4df086551a63f088cf0e51519e94b818ca52704c4949546584ce1872a31c0ff28c304c490e52db8052) (ReplayFast.packedGroup 6 0x3724080853d118601dc3f8881b028a4a3290ec5df2d0a487471d90050ca64b3c7a090050ca60514b499272a43b5a5490e80ff028a08f408b969b82de242ab4cc5492059487690e96958846393290ec05501fe18840a280770fe2206cb4a84c1086648740d1817911ca09fc20596978b0216b290ec52f271a5a5424184c101fe051403b87ef239e0154a5680270866188420588b30b024a540b6873909e2119490e56958c4217d402a938d27e23a5401080432d2a121c07a88c2ad2b1a9c35c84570b3a0fbab49cf790b122282b48c549206549460bc9250a15742ac26d568f9106136ab46c59923695a2e01c8080ad1309748655687883234b2b42c411083208f4b41cdcb07f2125a982cc9b00860fdc2c485950bf2111c98256818cae19746f2567f8e7e5262b3ec7050d7d36de2618db6ac5305f494984bd2c510d860a382cd0e3a0d82b3dc46507dd59e6223855b09e21f3c23687650d7d13e60b684f8acef155c3308448aceb05e4047565f86664d12aebc4bb026e0ff285bd0b71159217e38d95d686c30d8442f8600acaf055483bc72309b51d2636982e8847b08f43a44c6da3ae580a613c62d04a11d26b2b874920ee59dc433ccef295a331c2098d0e8e93595ca5696770e9247944338c2718c3107465f4c27acae52b4b3b874923ca1044433c6e50dce32d466f965f19b51d264339657295a59d43a48bf108263002433c0370092595c35786ad0d420c14183934721ce16740eb9393004203040524749acae52b44338c43184e00b490d874918c1219eb3a96572cf259d4209802d2cae486c636827710cd59e62098c52aceb595ca5696772cea32d2b3bd6570d5a1a848b1947f0b3959d6b2b841719bd1d2613b81330e9159ce20e9020ac7f5114b1f5671905617eab25d64b252559be2c492d297d3054c7c08be90fe1595e02496572cdb00dc8c0450f887a1d6c29d847f0a1d535625d842929a959ae873803300d603249eb5669a02e10748015667883a3bf2b32c13f2cc1598e77690b2acc300b403e565f8b4211fc4cb565d9c1a3b72b03c6892c0d596e0bc8e6aacb310447a85657809258fca5480370095595645185faaca715f42f986a30b39594604c9632ac9f1bb45c2564d88225922b25c5091133203c44c5649882e3932b23ceed110544ce0bc9132ac8b105c71d53dd80d20bc49ee56438b124e1a433c5e710ce40929f6c5e727da48eab20c5cb0bb24b4ab1fc037022158f62329386ac771634587563994ba28940ee8a36ac6f1ad43a756258b1a5892b19c02f028e58cab1acad3150607745825633859a02bab18c47f16f103b6076848aa68b07349a2562f8aa64f0ab16c4bd027658ae19993e3839a179c9f18edca86b0b340f14ed382a20b34a1a807c983f3b4cadf408184ba020260ecc1f183a0c225f4d0a926712f9e5f48be7061158a640388910a19431e21f90c6ac4f1d5c4134b0f961e2a142e28b129a2f18342194d159a2a345c184537d8d7a22cc9be528187b615a40e44e97827e3a5a084c109250157ee12f95faabdb097c34495ecabf71a24afd56258bbe194c8b0474980fa420c91d47398e721d22b11c14d1d5958863a786a50be5587e1aa8a32ac3b0c9408c561182b60b7c1bb55f7abee584469d560188de028c06b4c4d82665802611cc23029a313249dc93512561e3c49d561b827e04e46a15619876a0d72b0bc36f01b55856178811aa6af08ec11a8308a33b13549ab84652339584e25d84d89ff33fe43308caa843b1c1c10e830880bb077c004805d015d5846afb81511ab5583e199960ca94b52946e9853f1bb558362128427107720ec095560b82b60f3c0e456098e3e46e25bec53b0eb62df2b03c73f0ad21f3a9cdc25f2735581621884f68f6b15643da56038e961872b00c1411ac157fe5558ab10f1e2a7a9d9c74b2765531ea638072ab830f44ae055fd8abe114aafdc3d1057557e616182c703f957de0a2814b1a8557d6346869aabe7052c0a68dacabe308b4969525d8dee1bd436584f6803b00fca8c801d00a24972ac8c2c32b2157be199932d001a04923ddc7bb117557b61e882b686c31c741da836099db1d64676878b0f22267aaf5d46d25a5549635086ab0dc65492af4c5f30865344e6888d1322c9579e2658432abcb1c5c1bc55dd8efa5774333903eabc712f409f842eabc31c74a98507584ae41d2aefc71b2a61577632986552081576e85484d8abb32f345e48308abaf177c32a85f8abab177c32985f8aba705447f4484f909e3ae2ae8c2d90611573e16182c506ed54c632a9530ab9b054403e55cb8e3a04fc8bf55c984ee4e9c7c555c78dc21b8c3e855c5839203a40e255c38d1a488aae0c7430f9d56fe2ef86570bf54f160ab93c4ab7b0ccc09f94372165453e2b2914ea9bf05341fe46df826605f4a6f43fd8e360ff236ec6dd0dbe18baaddc0330223012490d81112385494e2ac9252803f056c00f55b98272562c85955b7887e1422a86c53d2a19495e0999256ab6b09dc85f55b3866650daad8c0492342478a9bbc16926ed56be050818cab5b057427c55ab82a656a638d917eab4f17946c455a59cd640aaad1ceb11cd640d2a4ac43b29290eae32c83aa8d3f04cc34f9594ab434aa47c5559f877606aaacec1d50041566e2f28f8aa23b19bc88e5599a9ee3a12acbc21f0b615656099923caaff))))) (q (q (q (ReplayFast.packedGroup 6 0x8a49694c0f85f20bdc17682fb197a105488395d890c3119c4304ba78cee46424dcc081032a0a348958081187a26e414682f705da0f7417c9107176a25741dd944d082a323c9a7867b12ca19dc65149b9810230f414682f705da0f741d8895c9317010c13294e692e71664135419985ee0bb416282c306ee0dfc3a083e4832b0654a0196a900925aa44dc96a901020a340ca90cb04d2262c0cc82ed05f2090c0228973175e2e945e8802f0ce2026402a8bb707d23f9c82f497381020bec176819513160454b548055045225cc4f6c0ff121926e65d3841500aa30924c5c03d05da0bec16182c902ca4ef24b9c415181d066602a8bab082a31020cac1952d4206545da8421194506568af8081291e0a3417b82ed07ba00f435b86a905f60b0c1d896b12196439c4b996b504da1d54277907107ee262c08a81f3122e25240558ba5046230620c8c19503320644521419593da06544dc56b5858a0b0cb59c97312f60d3c4c954fb97b208a462b515f8102523c14682f705da0f74a7d96a1176a5aa402a915ead435a846478413194553eeb57808107625accb5a96a129f55ad604083b12d5e0a3417c82ed04862eac4a4823118a15ace04096af051a0be417b82ed05f65ac41218949045608a4aec56b180925aa259dc35506962ceab57c03d04ce539aa47d48f174e5a84612841318615ab621684d8ad570d3c99656a9807a4602b53c47b27ad5a960e69435805e50d2b51c25d02e15a860188ff2a0e311d4838569d90ee4f0a605c16918155a66232944ea9f7104462054e7858e0b0c2cc8204a91f10846184c3d883a30c2040d4e7010208f420f8ba68103539c11e82c705920204606805500420104021841f17422e945d5814500ee1fcc3f8855302021f7440d81a302f2239413b8285175e48ec5ec4c0d883e5a62605c74b291d020661e94e701023b0400a9291050a4c6411e90cb04ba302c5d78bb7174a2f445da83e9086a435ca828bc09817539c865825d25221adc3548c0b21ae1d54a7d8c0d22bd59f62ce83f6981b0b141618105122624541a7892098170bb417d82c5022a302c6068333020a245261ed4e701020a1498c823d05da0bec053811513ee432c12e82c5058632dc07f8913122a457c16683331879457e20a8c8e996f0b141618baf17562ed4166833312e1020616382c9010205e4b3e823d08820bb417d82c52d3a5a84b428c5f0bce32dc08a8c0f01fe24541999689191d32de21c90d7007232dc948915f0cae3302b50c4412d425a72040c44111865a7404096a1882a3312040c8c3088210e4b42808f012600549488cc10cae5a8486b8081196d5a86461969d047a0bb417d8115181e03fc48e82a5121d535620f8bb6810300e4461929101025a1462f8cc129aa323ab4ec23d2d0a2eda985c2850bd24c2ab4cc23d08222edab48c2c7059259f602a803d004158be11e841f17413fce16382c91fe541c60b39070a20f0124b3643bd861a0d1c88383bca9f70bb417d811ca9cf539c20f8bb0a9cf59b4027841118f153761998c5ca77b047406a408984d2022283fd07d277108d606b831f01b9069611a823d034a41fcaea41a5846a069420f962f10f21fb48b4823d2777313403d532580824b9291ec13724794b9602a938d27e253ea8afc13729b941fe20f8235ad0a08f411a904f892e4012788d18920ed20de2c4904f09e108d60d285df0c4208f49928d2d177620dc78881331b96194c11a8d75005a16348af423584ae08d2788c8370bbe188411e8dc9087e41fc6e3814d097214dc91e93bd1106123c26a4837a95a177c11e80731e22372c3298837177611d490484c12496162421985fb0afa22a4a7388731ba215541da871d0f571bb43d54f11847a372478891691b8d3c460a585df2776220c44692bd0fea4b9211ac23527e23c4211ac055295a08d411d967ca64b4c94b4a507f8082015423a920902d2093420783e720fd462e45188830bf6462c26a523da0fa562c007923caa4741f4b078312a77b14dc0be95230a12003c9de8890a0ef053c83b5325834a4c942978025026601f43f8881b2d4159f692a808ea64b010401291692d465a94039813300fa1fc440d87f322ba177c31096a100aa08f4b4c92cf2d22095c16f967d26495a462a48f4ca64b5a441e88257264a103c1f3969ca64b5a442a48f87020a44044ef8717264a1f4ab52c025278a108c81656a3804a04cc03e87f11036194cb4c96a1820a5a7eabd81a2ad231554b48569d84ae0b7c7888fed040959f68cd9492a9cf13042ad84f10e7a59f28dfc133097a1a7c21f807d001e46fa83fd1211c0e008417e95af11c9232612b94e6834b5a1411e81a5119241fc6a2969d1a554f4e9e992f29193069411e907f2d3e347c08081310aa62322b4fc553278621e43f6934cad3b01dc3f688792c5d5a4e90e8432abab107469952e5800e01f290ec48714231ad497248c980aa2324508507f883e0692508c657278621ec43e881f114a068ca80957e834b0694758823d0846351a0d2d6850c4208f490e8d2d1b72372c015814500aa01dcb1287f30fde1fc46ba915d239e206c0219693022e04040d28dc708d602c404b907e834b08f408080431b96194c5dd8bbf0bbe17d431088c302f202640588465260a0fdc297855b0a3616240d28dd10d1e28443c295d4ad2708f4b428db9047a) (q (ReplayFast.packedGroup 6 0x15418846b1858e0b0c2cc82028aaf11ec9c9405d80160172286c037083e2f4401b8043175600f45d08067002a008c0208ba50a1a2ec498687f30fba2ebc0e6909917b217a421984b7007a00dc5d080431756019c00a802300822e942868bb105da0be417b82fb112e05e404a8277174e5762286cec117b22ebc97485e7178632dcadc825f11d5066684c8279032b484414d40818a663f62033c2f905ee0bb417d8081051a019c0ca8c35220e2f440cc91810086010462a8243183a045411489ec8333019c0ca910717a2015420c8cc0832b441c0ca8081051a066433880670622015498c840b230209dc2cf802300f21fcc8b888a5053655fc286863d12ca010c137450d808653ea188d07129a906660ca8199263202445f78049082a2e820ccc19500ce300c17b82ed05f60be45f385e5010219c41468be3058a0b0c13b819917ca09bc81290b5114620f4880812d053a1c5ca028bec8333065417b82ed0d620bec16494c500862e84383841500aa2fba055d12311b9019e53687ed10f2019c28680ab184626e461e8081051a0bdc17682c505860c441f28a6f10860dec0cc8169143e11242ab8c7304f2347250fc425087210d46108cc5299a225a0ccc3110331210e5378a6d0fda21e43f890a900ce143405589b9187a020438b874b1086522450f4a6f81020a3417b82ed07ca29b43f688790fe61f748b880670a1a26e461e82c5058654446398d1d087248ec4218c590e9609941bc431194da1fcc8b880670a1a26e404082c505861d04459907106220a7414d83a906f20994a07912a86230c442868a6d0fda21e48388067116630f40408a1f280e10e4a078cc48623143453687ed10f20c444dc8741187a4f1c3f8881b0fe645c40338081051a0bb416282c314de04bc53b8379075244e414e8a73215e475253bc50d14da1fb443c8311187a4f1c3f987dd00ce26e404082650c0e4c3c6838c69189e48ec539cd0704f231a2537c2c505860dec96383a91a0e54ac6344a6d81564d3461e431180ce14346118c3d01021fb443c896f0622287ca038439086a4c646624a1f99fa09e46334311810230f44dc8c230a1a1fcc03387dd0fda21e49e383110ab6143461e855313390c466838c6904f248ec5668265189d019e61185e9062219ec03343118332143461e80ab01020a3417b82ed07ca0b1416189b90e960dec097807b0fda21e49e383111a1224f626090a2862302ac03d87f11036308c61e80810aae0eec1884199883a30f405581990fe2206c61180811a2233e42ab83bb029a0c42421c449280e155c680450d810219e433b850d1a21193e3bd87c88a1b020433b86651a1a17a43288c2300cf0bdc17d80930c961da40c6406580ce019401043119fa2069a0ccc0ab1372066404040ab832a020461282f705da0bec0ca82f917ce30f4040850d181202ac603843904f259dc8d5951081570654220808118460bdc176828d0a1a0f9461e8c09077602ac2ab85e90d760be498c898d012615cc28d85af0c9d02ae040828d032a0bdc176850d07ca30f460483bb06220bec4dc82f917ce308c16282c30e960dec0b48be1015609e460385e9020245249878bfc81570eec2ab951116522cb442184eb10362cac05581aa8a1b308c49e896f032a26e4286893d06220bdc17682fb05f22f9c6118c3d010209e460385e90c961d643b48bfd031a10dc2a0817d2c52287c0b48be08a1b24f417b82ed05f6065417c8be7184630f40408bfb0a9a25bc13c8c070bd2192c3ac876917fa10dc25c93c910ee21bc7e8850c927b0bdc17682fb032a0be45f38c3d010219ec6038bff087209e449e8bfb280e21ec8b888a50536171ca67493d85ee0bb417d819505f22f9c040867b180e09e46118c3d0aa624f4260855b1596181c219493d85ee0bec5fe818d02fa24f2188c2f705da0bec4dc819505f22f9c6118c3d0bea020414682c5058604bc82f84cd0e960dec1f28131258e2ff40c6854102fa457c188867b0f8e301c13c8a6c86231df45378a7314ee4da43e2831114e9457e04081951849417e0ca8c3d026e2fea612c67717fd308e4dc8c3d032a020413b905f184a1c5c3a5915f0aae544441f9171240a21ec6118bfb280e10948f34c23810230f413b915f2a2220fc3f689b9184a1d2c0ccc28d00f64c340978c2304ca06628afc9b9184a1d2c3a0871720be30f40ca8c091a0215340a694190fe21fb4854887909ae1094a034c2585f226e4040828d05ee0a2c13b819505da0b141618c250cf60f941bc826522be31646048ba71a21457e61289b9058a0b0c040828d05ee0bb417c828b0cf60f941bc861106f604bc13b8c3d032a544441f87ed00f62ffc210916317413096612905f010226e40ca898b17fe0a3417c82ed048a2f941158950984b30f49a6905f1372020413b82c505861fcc8b88829053a0a6c1d4837904ca41c489580552302008c13b8c25045642f4b368baaa25732f41158c40a0e30fe42098c0ea0bf020433b905f19f226e417c8081051a0bdc14585e90ca219e433b8d110e8230f40ca912f0c2e09942c48bff18d6314498681cd261e1fc483c8d0510360a542a09256a0bf020433b86791a2230f40408677032a2ffca0c87f313721d0404086770ca220a460780552302008c612cc6b05f20a3417b828b0bd20bb417d898b2cda185c62895d90b12) (ReplayFast.packedGroup 6 0x3d8413785e511d61f6222fc0611da20cfc7ac812f1e5a117c7ae8e1b1a2e01ec7a887f3192e11448ae8f650ca219f47b0871b22013d76796828d02be10cc79f85e92a820ccc136895a9a2f0cfc7ac80611da20a3403a8d170a96499c7b24d1792c210cc2f4826e88bf0184768812f051a049429785630ac23d947a88679089221e43f6845f00f6386a22fc15f219610cc2f4826c867f3cb40308ed123d6018476884c1051a386c22f8f3f04d610cc49e85dd0be23d8468b8f65232a0cfc8b94d179e7e1df438e866f12d2463c4b2802b2226482473f445f80c23b442ae84c1051a314c62881631d5613cc3a587431ec209bc7b2866f12ca10cc31c85ef252a115c292406180c23d6449e80611eb2117c7a88c5318a23d843388d1710f21fb47ae8e1b1ff34f5c77fceff261d3d7603b8ee9a2d239fa68bcf51024a51ba030c45f1ea204947748e1b00c251ec7b0406180c23ba470d845f1ea204946298c510bd23d747b2867927a635ec68b91629ebb17a43b4867b0e82192c3238617043e39549c688c300e3147c21940619dd2386c0a6845f1ea215340928f3f07623cf4a0c8f610fe61fc43f685e922e2206c43c81ab089203e432886791eca1da43258277052e088c03080711af53cf62a68671280e21e4902913d2a5d3ba622f8f5118a631447968ee90bd210cc20f84c9098e2ff46bd4ee99ea215340928f611c633f9c9da4df584d221ce3a0937088bf325c840844d089e3d947b0852f0ab219447ac871b1e5a44044548137103642a4439845f09b612aca9b4ac7a8321fcc3f8915d21523fc421694de8e6301048549230824b04947ae843f1ec610dc7a88731115f015498c937b089d04963988125115e3d4421c8f6326b644ec4afd1631ffa513a457c7310ffb230c226851927191cc67a3843d1ec610d47a887310d0a3cdc3408f650ffa3b441dd865108763d740928f61084e2b1c7ac84c10ab22ba40bc8df51af622bc73f90d71c36470401295cb0e2e257c79f4df5a43618ec9874ac79e8e1ff4768843d1ec610d47a887310d023d9432881251ec2109438d8f2d026e44041ec83fc8ffb3d1c21e8f63086a3d44398843b1eba061c0498ae9031218fc56347319e8e10d42278f50824b04947188f46824b04947ae8437087e37d2290cc5318a24ac2092c1251c3601547748ed111864c6409987311ea210e47b190a3127a3b0428a85210a3e3d6479b840f0a9a18f44ce8d09125e258433c871702e60da43e78f648e633ba476881251c3610944618179232e39fc099844f1e7a1ff4343868b1ff23d9479b83bb0e623d642ac84c10e96257e0b484f48e633ba476884250a9e1cc44af4ff98c0652fa79ed0a30cfa145422841259dd23b440928ee91da210e47b1893d1eb2153479e4fd98a3a54a279ed0a3098e1324a7f805518a6314446193191d82145428f8f2d06863cdc207936d12fa18f435f8333133a3cfc33c82690e8e4dc47b24ee99e7a3ba47a84f3d9fb23d1c02a939d11862f9c7ae843f1ec6428c33e922f1cba11447b281b1036a24ec98d8f3d1eb13f6621d843d1eba3d8c2b08d069e7b3cf47e8c1411c353cf653b81431e7d3ba621b8f5d23ca4d6a398d2050fda1cc470d92f322c635ea398c7311ec610e4092c1251ea11cc63988717026e049426b854d1ea138c621a843d1beb3d448408f628e6317a4851861d26d609a47b287311e7d345e95884329a1305049e794ba996f199421c844898e7314c628963e92f71a1c34d47fd824a386c79f87fd1eba345c8948d088ffb25ec0928c73031e1ff42ac90a112f63cfc0928e1b1a2e1fc440d8f3f1e6e0ec40c78cb707c625724bdcf3f024a386c68b87eb20fa34244bd8f5c9a2f314c62887612c7e35ea684cc7329223cb24bdcf3f024a386c639818f12f634247ac94190fd641f4a008f2c9a1315642608d1709e925ee6658172824b31cc6808f3f12f6205c40a8807213604949488f371e5a0ccca009491263a3d647ae8f630ab2341e33e8450824b3cfc00a8039011e39fc0bc8099024a0ccc7964d0184d2432a4bdcc731e7e25ec04293e9002a00e46bd808f1cfe05e407f81a3034214bc1d890a11e6d25ee79f818f04c23cdc79683b1066632dc1f1897b19a30d043899542996f1a1c228852f0abe4a3c7ae4c73825e04d40998f3f2782386a634c02500f9319e0248094989f0ccca1b8c3d90ae0d6a2c1c21b0b0616ba61ac07b0fe61fc48ae90a9184b3cf42ff4c238de61bec35282f10b5930866108c2316b61e3c5c64c238f1a1e945b54c218f421e7c3c38b5e81d700fc16f820481d303a4075808e983b38c409e8df498130c0cb0a40ef81de03048354bfda516458a5fdc71b231d2fb665586731ff12f9e04883a3011d2f962898432918316644604be38e7e4dc20acc1590ec52f860a0807c88bf153cacf40f188be03c40524b7b8d961bd24a1c95112920a4c4a1483b901e20e441d4a6d883a2dec5364bc388ca456a5bdc44119a22dec6074b2d8fda01e400392ec80270734199802f013210a40098ee89657167ca674a9585f20bb41258a949653001484c4acb845a08ac5d84a95858e0b0c01d826703f929de0af93c094e70b3454a4a6f858e0b24a064a6d85f20bdc17682fb083e576250fc24500d126e623d83f090870be417694e70d62096c125450d8a1a0b1c16491070042))) (q (ReplayFast.packedGroup 6 0x73411581989fdf3fbc64f841d00e542be2088072878f3b0422283c6a15b177c956908ca0ff1ae42ce41998cbe0662838c61121a141863238ff51cb9417e1dd8caa9fb7177c9ac4fd18cea532a7cbc44f089a1a342b84f618d721a9423d4daf8b3244325fdc6550bbe2fea650ce3728be49a264fcf611b5e328464f963e9eeb01041f84f65a1ce113427593d69ec718f47034f6188463fba0e0c1c1038a0c9408d4b778a3243fa4fac9f509662dda7acd1c30092510a7a8c10d02b606fa7a3c153215a3e0279fc47f0cd62de2319c6530b42177c21e86329e6f5484100463f8c7e0e943ba4f2d97ce0a2a77acb9d21da2e7e5ce8b9e9af73bd48768b9d1af53bd63c3878f0f022da25cfc79b173d2e763d0878b173935ee3c3877f16c92e763cb8b9c98e71dfc3c48b5c98a314f49fb406198e635ec6288f5100c210647a38ee9a71a0154205844f11864ec40484ed18c82087cb4b4c7398a231cc7a84e7f8fea4bc2628c41f1af61044628933a9c67458c02792c912bd386e0808d09828a444403b4c53a0fe220a4c4c589272526169c98e390c2a13da4c0d28b21a125b6a5984f4925b0a147cb48f1806e458c1f886d511d315f42ce48e78bda013ca278bfd08ae102203fd2e108650186030807f1ea2107c6bd803722c610447a388db809e102c7f6806c80ff3cb403f8e1b00c23d8c66591e1089a113c7ac8ed10abe19447b2885d1e6e51fc7b0941920f6577a42ec27928320eec50c473d8ab2542a19fc01500b244841f941258c22113a03fd0cb067e1cf40af852100fe049493e8d7a824b0cfc39e816b1eb209a47b08f2d00c23d8c12e8f3704f212ec0af8ed1025e148473f8099024a016c07f88db10ba024246dc0ff004e196409280551e8e0fa4aa892af0fee3d74058485d8312023c5f3817905164acc178811511cd1cf619f81890a4239fc03080830ec6021c00a8d7b04ba4ba40488be71da20a2c09880ff05e20454485452182ca437a19fc33f21ae3d6486f812f00c23d8c29080551e8e0fa479684bb1e7e04942f383330c4b20ec43a4521867e437c09790d71eb23cfc0308f63011e02440bc82771e5a179c1998e331f310cfe01e833f01063cb40308f630bce3d6473f8f3f02e202641999109267e4ee2268c5df0cb239d219fce7f067e062c0bc80991e7e04ec26080611ec6134404882771e5a179ca8e44d180a6015404584330b623d1c7968f3f1ec60ccc843898112da18b413c862513123cdc4c1870b0eea1a34b42433f9186470c7a38d7b082a332c7a8406180c23cdc19f812f09a23d642908e1b21be4d0c73f813b1e7d14862688f59067e148476881451dd114862688f5909820cfc2ae90eb027239fa268c33f00c23cdc7e8812f21be021c73f825d02aa3cfa19fc0611e6e0cfc8828f50867f0cfc70d80611e6e314c62884d11ec217a4130867f21aa4c4c49e870508661b3c68b96890ea1134619f8e1b00c23cdc2fa84d10ca219b47b28f2d0a423d6439e90cb04ba43d49c9870510c51cf609290cb0a8a097479f8723134223c42b195051da114863b480611e6e13042ad85210f9e1f2427883d70bef1b2c37c45218ab613048308c5318a2551c39e86b908ae16749c944d1867e386c0308f3709a23d9434189351e5a14847ac9343261e3cfcaa08333130514862fa84cd2d123cfc39189a912ca1c1403f905e89a30cfc70d80611e6e04942688f5926864c3c79f85dd0e3a17f48ae887b0a411346092871b0a96112443c9205227a3dd219fc5f71eb20cfc7b084d100f61fac0928f2d0bca55ec77645f780c23cdc19f8f61220a3d4403d87ed10f217dc3f5907d0fe61f748ae812518a631442608f2d10ba19b47b287690ab647540bc95ef2b823cfa42ec449220214bc46d45f7824a19443418f650a43154422444d19e8e596403091051e6d117e00a83f0867f018479b85e90cfe0cfc2908616867f018479b867f0e2e0cfc12f8f3f1e5a117c3a2873b0d8e3d647b290f9066634244c1879f1309117e19f80611e6e097c79f8f2d0cfe17a4199893d0e0a1d443b4807b0c961fac13b9436867f1c5c0308f370cfe17a46298c5121aa249c4b286cf086624f43828d171eb21d447b28d0906da1e944ae406198a6314419f8f5910ba386c0a084d1097601842f48433256201ec2f487f10fda42a443c84d91dea4542030c33f1eb212ec22f80611da2217470d814109a224b4474828d024a3d8403d89271de21fac3f882750a5e1f6485484d90e2e17dc38d89311eca1b543b483d3039223ae4f987cc89a30cfc7ac885d1c36050442e8e1b09a23f6a290c5210865134619f8f590976117c474885d1c360184768812518a631443ec85dd086623ac2c492b11ec201ec3f9915d209a3d9491785631ea224bc33884d10c0123ae23283f7002a4ba242ed0e708bf0cfc7ac80611da204bc22f84c911d6386c871815f1cfe3cfc04c8f2d06820ccc9dc880d10ba4f9c7b2922f0ac63d442a2897ca0bf43d443183f691d723ac7964f5d8b1259ea475c33f1eb201d422f84b7086204bc1468c5318a201ec3f587ed10f223ac7ae826b06ea3bd495886169deb0494328867d0cf63d4477a8f649ebb117c19f8f59024a314c6288d171eca3d74328867d1dea3d427aecc5118a610c495886189a2f131c26484310ed219ec9b886190c8e1cec95a48eb824a) (q (ReplayFast.packedGroup 6 0x512eb02912ea853010c1f84e0b8f0229a26fdc6f1285237ec0988e0aa88719bc3368fb0a85b1abc23d4237806a08daa14c137027a37c28f9c02b23e550361cc839718cd442e1cb87069727130c0524237846e2e4a707ce0f221522de18288b6a80f588c7344e0f826e05047074e159a4e38ac1168e149cbf151c2988e5ea3e7054c7c091f3016d174654685d1162d175e2eb83188f071e543c18a6894bb288c2ec8a5c8b97172c2e98a24a2fb14e48be506d828601ca777cd2f027e36b274bc14318a129ae3c48a6a94b3295c52c877f14b5307602c953c972f298c3c9877f14c92e5634684509727074c1004ab5956a04e474b4ab5956a307255ec6e10dc61f22531ca6314ce1e1c5354ab7956e3bbc09b8fe8956f04d40a18f128b7f2adc2df85c30bb62aea55bc5bf172e171c5604ab5956a04ec0a18dfa956b054474b45b9956a16e42e985cf15792ad655a85c30b8e2ada55acab30bb62e4a2dec5bd20da2e5455a8b92a80b254c2e1894ea8031c8c61a53bd872a0cf29b8c053011d0856029827f0119032e01593c48177032c05d4211842a084291ec02708d656227d1d327081d365e01d8082913311f444c43bf839a0efc9694c51a47a3e8c45f8d96915f41f440a8c508c8722bcac7452d886214b48ab8643074a157c3ba53698be210ca73fce7f111949be2a3871b29753e9638d91b8930b4b849eb475d8982059c9048475130a13cca96855b0e0a1d726cbcd9708463e9291ec4171f4948463798e370d8e185a8b9d2f3029a49ba857d09b254e09e482bc011253908461088020a09715fc01050198e161dca6d9c169276510d621a9153194910d66d98435215e36a221ac07300aa3b046da8657263209dc21a8d8513ee35c47ca93ec9b6740646d48db321a140669b489f71b0a17942fa910521a24f5c6da85890daa16742fd857d1146405621984b722553e5e89c8f958b3e503a21ac439086a36d476d8da88edb1db41d185289dd7230c9b8808e999b00a40314c9f993e3ccc9088d76993f327c7df82291ba9327e115822d1b39269664f89a51dd61c8c38e90d7047a3e54227868d19993e5664f89a51dd61c8c38e803921ae0214227868d054a4c6480a4f5b866654ec0e68e0d26593bae01c929121ae020c09789a5193e02147758f951eb640647cb823d1e2d409e20d90509f2f0ccc38f84bb204e04a440687dd268a3e5a813c17901260a9422750199dd6415c825817922e61c7c04988c3054a409cafe9018a2e7230c80850578976404422782a52631412e7ad81cd066604a440687dd268a093c12a82770bba45cc825905708661a14325851308a145ce38f8f97889e1a3434290649eb727dc7ad8f5f0e3e4ef47b34f95a1ae438c27d8f969dd73e5438f939b1f41327e4d2803921ae5a2c94890e3194a327ca008eea993f435cb459173193e3fa28b9d68b0072269494894011949327e7f3803925225a2c65289a5010a435c64f844f22e61a34655871b084636b264fcc9f082e3f3a64fd291194a1c6c655868d2bfa327c20b8f730bca501c91e9404a80f179445185fb0ca650168828fd6a8031c6c9cd8caaa1e71a8c87953e98afe075a9e9c51924fd1ace35c86b309953096902913d18494f0601495f0a77b1a34afe53b1abb622a2573cae719492e460eb86b90d661614af34ab58b822ada2dec5bd17222ad42db8aba972317442e28b908b7b175c2de85c9156526964d290d72d1600e4948875327371a34227537bab5e0082202ce95004210149b8c0f709154a8e02d811c934b00e44d292a313592696b4589f7285a25e44d2895513e243424d2c44f0d1a4dc471b89a4a6e3174c9b5c1dd00c14a8e25992a312411cae0b2872aa6d31944227536384da02129afc83b11594d6e96993599056422a91bd2b1246d4cfe41d888ca677182c21952ed8c0a10ca293c561030e0624049845106b2149c8fc512d8982482423a873d24a610cc36787050c121d3a7ddc13724ed369e020928b07e532369af969c9133416c44c9068991744b46d38fbb19163234b1f4c1f983e4f0a7ddcad91f753f2e080946095b310747e5472f85120252395c269289518fe87b8e9503ee48ca293c6b5098e18fc29443598a4e14ac264863e86a70d4c577835915a10d4e1ab835315b11a76395869d0e5d4ad63228e06a55b0b0c18e83088e1f0e9438752958f1e2e3a947c0ff2aa5499e3db8778a1db13ec8b64b9d9af643b45ce8b66a4af0bc4181811ca49716448de5233806e013c03751e7a3ce48c61149211846201828f3cdb1045635c27f5d1e51fd545460be91509af71d646bd4c738f1631ca421c0431085478e33695dca3ab0fa4a4a43ab8ce20eaa831c67120c547063389506875f009c1d74383a95a52ba18ac383062946ee1f491ba8d63010c35851aba20e58fa8cac4c7249522fe88388be9d3b1a249cd4b7781ea2dda615c0671855338e2868ce2912710fc44941db805e076a282c15b1d390afe15f8504a2f710c494a51298e1610ca6d9d319281e3d8c2274ca78452009498690790fde002ca144ca59b6644a40398ca7194a58fa7fbc5491de136ce6d984231fed3c562a28f14a2e7096471949638b1a258a8afc445264211528a8d2930a8204c407f9232a273195cabf512b87d25542894c41d1fed448677893630fe5444e024917b23c52cae595940ea21b) (ReplayFast.packedGroup 6 0x1b4208804f198906ce06a823d036507f62ce85b883670c4406a868d1a3a0bb435486f505ee1adc17d82f90d16345468688b30ca21aec16382c317b206cc16485b90b3a27dc0218c0703fa0fc40128257195217cc4c3871d086645fc26e815719f90b2618880d50d161a340d986b705f20bb416282c305620ab4124942927060de45718ca883670c445ec80d505da0bdc17d82f90d16345432882c7058606cc156824913ee261c6038043040a162496841b3862203543468d1d05ee0bec17c82ed0d1634546868651058e0b0c0d9822d18ae27dc6038025008607f412b8ca9130e572a0d9c31101aa1a3468e82ed0d521bd417b86b70eea343434581b3055e2a0c5468789151506ce68e82f70d6e1dd417d82f905da34543548aa315321c5c3a7874d2686301c01281b304ae315c638858d29e506ce54187a31515035617b831105f22b1417b831105f22a5c54a888f15260bb417c824b1522525417b868701aa0f9435486f5062222cc16282c307e618443078a8715160de457185c319450356447831105f20bdc06a828b0125035622692470d521af416182c9036206cc56580d513712b2e17c82f7158b0054145809095232a44a8c4a9995462b143c287970f3a2e32549ca931532300c54a865115963304685841b17a2486c13b94c523223152565c3111166503a54cca9306220be417b828b24362a645d088b317fe503ca6a4a9985ee0c4417c828b2436261c54a865105da2a645ec8baf04f222cc12586b11792503c2fd8bb7114621c43194a9986221adc35d85f3152a19448d687eb1166503c54c8acb202a32f2565c41b217a09e462f4a99998a106c6864a9386221aec35b82f905ee0bec14585f30122024c2198015153246dc5494a9985ee0c4417c828b01261adc35e84cb0a2a11344474a9586220be417b8a95152f0a2c90d4a9597620c444598c830836503c63c4a9389820632548c6112bf1227e8d6907b2119223e18888b31522503c65891072911163e10785798af2227c447858e95230c4428685f50d25261e2f285df18e12536015917e8b9f0b141618a93069e2a622dbc2c505862a5c16282c306960d545484311a20e173c2fa867d0a1a52bc66e94050b9e0c44a4885cf0cfa17d42868311220e19fc54a8c7b292a337433d82ed0d521bd417c824b00aa024431e85b68b9f441c35482f905da173c67194af0d0a1a0412586f51a32342c64382310dda254a2e7c3110b9e27dca3d45cfa20e0c4417c82ed0496173c4a68cdd00ce1adc35482c7058a0b0c4c3803b03fa098c8db8c6b194630fc67c498780ce1aec35486bd0b3a4e4c87490e308f525362e782ed05f2441c12583110d761aa44c38acb17761ac40338bb5292a16744a64bb58d6e1aa416382c5058600ec0fe8263236e2ebc5da8bc1187f1d5439191f695970c4488385cf130e1a6417682f904960b141618231128225144a384211596098c0398347069e25243e0895495971aec354859d28de311a4c3c6b70d520b1463d806721ce43a40af8c7f0eaa31dc39194dd130d173e88383110d02317417682f904961aec35485cf25b6500c2ce8c3f159651be2c6894ca5b7322c35b86a905ee0bb416282c307be1d3c63b871d12f25ad22e7c2ed0d521bd417c824b0d6e0bdc16185cf28060f7c3a792db0462254c4a2894912aa0d543cb8caa8b9f1aec35494950b3a254c2e7894c98bb0c4434086bb0d52320c62e940328dd317635b86a918b951ee35d86a928df16748684c5d8e9e317296dcbdd28de2ed262ec28d05da0bdc1ef8d1128de328a5f5cc63083a31aa5d5cbf5083a2ffa4a7d4d705351ac62c482f905ee0bb417d95d90b1a2a145d543118ca20be417682c705861ac418884410d0a19f46438c8317d631742f292cf187e441ca47824b004a01e43f9804322ba466c1014311a20e1ac44a78ce3299a0c445d88c8318ba51ec96d8a6f008630fa188c28526320c42a6fc42108262edaa66c6b1129e338c328948f19ba2fd46318c7b004a17943418079259e463c67987f3188e1c748ae804300e617ec12b85892981253e2fa867f0a1a31ea358c65105f20bb4146894f0bea19f42868cdd220e092ca5786b100aa501620d8cb08d6308c42fa850d17ea1ac46238a7bab6a02424a7c651299a501488386bb0d52253c53d859d008629bc67fccff176e104c5dd4cff883610846584a7b929e0bb417c828d049629ec542c0432a3129ee17682f9051a092ca4a826f150a163462384211755253e17682f9051a092c16282c317922ffc66e8c6b004a17948c78717082a32f45378043008252541378061183233fc53d82cd07520de465145b792a6253c2db894ca80b0bb414682f9220e092ca028043292a09bc4a05405a20e533453783f3280a17945d78c6b0836317aa02c6bb05f229bc2d782ed051a441c12586a90d021bd43288589280a2f249688bfea80b29bc8839404a9ab106c5f75405a80a105c5db540584625012a66c28d05f20bb4685910704962f44a66804314de106c66054cd9a1608c417686a919c61a0437a828d0d7616741378a850b9e2a2aa5fc63d263152be2868bbb0cfa2f42a4ad23105f20bdc17682fb2bb208ac5d554918c22432aa47cbbb0d0a2ec2a44c419177551ee63c8415176125e64bc8347130d51be1d996b4a89b057c87352378b2e48da474c60311d1)))) (q (q (ReplayFast.packedGroup 6 0x12ec0a1957d09ad328e3f9930c991f1d0416f826527a9321e132861e99071c143a648e3a41243ac64d88e298ef1d2c63b4c7f839654ca636c26518d92ae655c960498f748242378f1e98f3131438284f698ef44bc55c944a81d709940754c71970a2e1c3cb8b5898d715a4a19433986720dea62fc4e9289d3176998930c98b3513c236847322c6013c01b84c5295a3fcc96486be98af10dc29f8c3e98ab38dca2f83f6987f01e48a1935c981f1d6c4ab4c0d9b6e522a603cb8d171e1e5c5af4bd98cfe4c4a591c5a70b0d2bbe22392488c1318242194aed96462bbc3bf8aec96471e2c3c28b22964f2c9c578879716492f063a5944a976b585c06b4bb1a562428a5b6c16527f92cde25c871b24051b4e36982e4966b05ac9d94b3385fa0bbc125451f8a3e4eb2597c34306f52c6e20e8060962f01544618be727f2063258ad1b726364e14589c015054a0242536c5df14d9236e01b88da961f047c9c94b0588463c8256dcf0b083a3c82237c0a308dd2b5e241840e88df00fc0b482df08de0372565c4c708652b162118ed8957f2afc534879114ad2afe3c587a314b52ae6218920f24b12ace5f3818c9547072c83c45a988da492a02cc0590b52102a54bc5a104f24fb254ac6d108b211ea0cac19528212a4e25c904d0e3614d497588a89523039c08c4a8f8bca39d2546c4eb09ca13bc7814a878bd219fca4e4a85a1965a8c8734a7988e65162536c653259d1936326864b0b0316042d749b9965201e24c4cbfd08e2513a4c3c04107ee465491b40eba262166423c847101d6475c0ea861d0e6e1afa15ac09100a20ad4a619356870f1ff477442bd857a0e1c84486cc8e9f0e9438193111cce1d4449e874e92db0c9c37a4963864e1f145bd46cd8d8a0d5416846cb8d9651f2190c6cd06420b9a07bc0f726dd223e80c911b0c351af6002807c8d7747fc2cc913125c213bca3246b788ca2622316d0cb2a2e439a307c26902d61d2c4b64605897214c426b44538bce10f443a4311836608f4229831103660b2466e850d0c0a018498687f30fba183c13b93a718d5183e98c8c0e8c0b010c5378c0e8ba3167c89c45c58e2e48922dbc0250b672f842b0c7ef239e139e04c923c862306cc06a86bb0d6e0be417b82ed06220a142738ec1259a4c6400a85af0c9a1ddc1ed892d056e49ec12444e7850a019c20b9105263232c2188c1b301aa0c44227806711665a142e843118c1e03542278cfe85930c441648bf508a7035422742c98d521af401e8453134a020c1f882c909d611ea229d6912d0a32c2188c6a90d7a019cb1790e921c65a9a164c0d508a506ce88381b2858b35ec77a8b6c83fb51543f541b39906108c5d840d581aa08f40fe84e719c6210c27381fd0a1a0354671868919e60bb435486f505ee1adc188877519ba22cc162807304be08f416481b305f20924623822d150e2a34545862d0f1629e41548a7e89cf0c4445984e7281e1582273c0d503fa1a2c685850d047a106c16442c581aa07f4286823d05920b142b084e70d16106c68544e789ce03540fe823d1086338a273c34501aa07f4286823d059206cc18886bb05f20bb416285b30ac2139c34585c51a16092462a822d0b4216dc5438abf055e173a273c0d503fa143411e82c908363372162c34503fa035435b86a9058a0b0c98c82a9054a2b8c1a485c519c61a2430284e70ea1171635b86a90d161a343a7456183fa143406a8cb10d163302163c55d030e4772158cf63281d07f62fa81b301aa0c4435d86b705620a9498c85610d1a0b1c0fe8d11197a0fa42e282570be6328c21995e1096e554445145c58bea0ac435486bb0b3a0354152926101210b1e06a83110d761adc35486bd13ee2694873859d0be64e4c21984e508f507f617b86b7062203542b0868d0eea0ac41529319055a0abc45981b30bbe08f432881fd17de2edc6648025058e095cae58c8e858f17d435d86a90b3a31042c6822d0b8a2acc3168ab883fb0354158856105da1aa434686f5055a0c4445985f50d7607f40d980d505620a9498c85f5047a0c4432886bb0d6e0b1c2f98589086612dc20d888e8ac3035415882a52632258c66e85611961258e06a82b1054a4c6460642b186220ac4033860f181e0c4415880670c1e035411e94de8c1f0bec02a939d26f90ac61588311116633742b085d1a81e32c22b0c0d5047a106c5dd42b1a1960c4445981b30bbe17d406a823d0ca21aec35b86a90ac216242ce8043281e57e415885f3086612dc44785d10c1e32f2447c5df176e183e1f495512ca91746a6a85df058a0b0c01285fb083622b43fa807d025e0d24ae78c8e8ac30bb435480d50d1a1bd418888b3047a0be41619493049217442b08d112c7631622e8cb1315162b5c58d85bb26d5158606a823d05f20bb4161949304920bdc35b83110d1a1dd42b08b1715b62a342e8936a8ac3035411e82f905da0b0ca4982490d521a3437a8311116606cc2ef85f50ca21d6c3bf87890c1e1ac42dc82c300c22ffc68280292c6a45fc2b085591c1d183e17686a90dea1adc5878b15160a34142ac874c8b8b0bb435486f5151e2cbc59a8b3716661e2c2e28d1085932eec3458bd0858f010c54282ad298106ce06a83110d761aa40d98ceb0a1a17d41648bd9058e29b41568c571a1a16744b142c9862206cc20f8cea858f0c440d98ceb006e) (q (ReplayFast.packedGroup 6 0x55dea2a95538fd65062aa8c23d1aed51a61a786c528d1553e8b48ec4aa8f303421955458aa237baaa1c47526f154f62f49424aa6f11fc4cc55338db211ea73ad13d240a1c8c73a81552d5954be0208d14aa5b05e48e1519782fa465a9f9c223052a4fcc03755298f3606aaa92c3312659548e0ab9608aa431624b1e501d897214cc80e93c8aa3b17943d8550d8982469477f53e182d6439a9dfc2312a193f0611893be9e673f0486e8f328fb71f6c21693e0aa2f0b34017833321464c8425b90870fae25c402282e925d21a9c35184caaa23057c9fe46d78a9a4df2044c15f01110a4636b9392849f0734017809906664ee4166880d10521f740ef8291049d54361158d3caa175134a395507806232b40b880828faf04ec04c81cd06661f5c4048edca57f0ccc9db5015a1ce04bc80a42db85b64afaa82c72319554c560a19314a6131a0c984501590fa207c43d9171202953fe35b9076a9f7493487354f384de2c1aa75c5892d49539e2f4916aa9cb154c60f462d847a18b2a6fc3b129b5313e13c8c4ea9bb1504aab505fa0be322c1da8c50a9ab00c494f90d70092486c1458cc305e208645488068a8cf470c90d92a128cd2ae63068ab88557503415554cd883234d2a60c5e52929405601880492436470c13b8179053640540d152ff805e4bfaa57c55327695256391803d27ae0fcc2328589115641da8e4c7232391523e9eb948988ca538a97fc14725fd521629494850a4951f613c929ca5ef098497b547b883234ca9aad35510ad51be16680b2a8db107c697505f8762417aa32c03100924d2490d53e98e8217a49f48616a13f2dc484f8432a8b350446c547378cfe1cdaa25c25b2262166423692e10c3a1cd420a5435a27a440239bc25f0e6e4c4aa19c09902f24f42a15d28b22d532462f293a719221ec2a12c26b0c31506ea36932c8f6319a43d85405a8aa228a9fccf6107ed4fb6008842b2ce207829d9c279000a4a729d6c5e704f2507c25d8429001a3f829c2c33327094b0602492c102114e1604c951a943f4a8402480312386111486e893d031a0bcc0748a1e86831c4c1a053818b1a32a29bec4112ccd4dbea0888352152399a9b5c4292a114da61668976a6cf22c4a675355a16a095299bcc9b07e60fc42ca8aeea62b179c25d83331076114a97bd3eb1d814b1612e938084b3096414282b49fff130497b4ed7a5ea11d40b392c524113b3e1d9829e9cdb166430f4855a1aa0a149858bb11caa0c0c17882fd19f912260ab848883c717fcb5581e28ecf05e482d419584f208a40ca4415840207fc0ea86d90d7d0f5e21d83e90bce09e442a8858842f085c72a404b8a5e17d428686890e7e16442cb8abd088e13c4236928b07ae4b84a4e84f5025e0fb423a85990aa6162403d87f3105214e47f7804b1dae3b3cb528e6c80972af41ed87d30f9e1be43b382f3009643fc20a8765883a377220ac421082a4e3480b43d7957a59e41eb87650df21f220cdd1cf29c9065e7ff9162832717ac21941918322066c0cb8193137922f636a88bca32f12ec8cb4ca98e4632a2988c56f13394bfe16694e528694bae9e6842526a902de8008531200502ce05b8003016508860a28553290d086e10d822100411dde72e91290eed4b6e9b38e550b7d33f60c68cfca5a3379c1158d7e9c0704cc70145d180aa4c6413b85d1081d0cfe204833f080d3cd69188fc5046208b479a528f87a61f4a93ec66b1c5d3bee1798efa953b2a74039526786663daa8e0c2f506020f72831d0631f6a0eac81e5063a0c647047e352618dc21b8c3e5524da80605c2925c2f30606092a924d1f901ea14a21ffc3ff200948f6013928e9da700bc769514982864522218c43125fd48e67ac8110a44b3d6493e4c6b82c631aa59ac2691669488e12f942a88a70fa422946bbad5e1aea21ac23d08693d667ac844c973f1e3c5cf52158876543239ec4c10e79429e1cd92668a3f117428f4b7596ea429a907c02729d502a641280a880bb000402e5203821e55da8ffc02b2b713e7621f8f9ca3ef41f4aa2485d8cc621728a4d0b52a45450e01595aa803b014c00e4b9f8ca22e7a89bc149242906960c781a4a25f1b84a9250fd96c256ea875c0292499436609891488e9b0fa4aa747038a320632363c6c70e061d32844c2f121b11b3618686cca0f303e45da50578db20ba280ac22301f201a20fcc4c926d107ae0f581f900413fce1799136947737e409e8e48947328e451b8793147528a6514961f14593bd622d847a9dd30544b304ed98d4e58da733c4bb027a3c526dbc6872445347699b918495b319cc56c4d198c9639543234b0d8832403a584c6e50dc216fa2eccd191a3a2c343c38b088b8f17642e38b189a3b1e343cf8b249a332c745908789160d34565d883f28e134f5c86884650b1255f426c44b18e121d52252d0fd094a12c457c439987320e5c049469d80c2096c81e45d58d3a17541684d11861a07743664401a7ae3d847fe43298c2a1002073c4ef10c5019619480e700ca046a686c1ef27b506de0db91de85570c8c15583dc86cf0c6c1b383dc9a17130427a4d05886e506a67fd129262933f691c809499e713d408f4b7b864e2dea1a8c3511955192e323821f0c9533262f287f30fd61f7482b87d88b07160c0104cc58762052ca124cc1abd65042593c34f14512bb65768b269953) (ReplayFast.packedGroup 6 0x104485184b70bea02fc03a85e907f24d844688c8b0cf60e2c86194248c23173c18883f90c22097c079494580825702439c547297518462e783110bea02fc20883f918fa428c25b89451d1a01040758f31005a01e420d87eb1b3621bc439861107ee11944108edf23ca470c7d98179087611fc29890688c2318441c548738bd221cc8488c8b0de61bb44b349458b9e10444a289478836366a4a2c5cf0822428c25b85f5017e17a41fc936111a2322c33d87410716185a468c54f0a6a3b7c8f28fb2908b105c81645cf851a17d420883f9017e01d42e784172186018498687f12152211442ac4191b95211685184b7205a17a41c593870c32185c232826b0e2e1d042698547208117162e286168717441c0248037214616444228b75071521162f490a3220e2dc468c870d2562132a2e7c5f5017e01d42f484110cf6105c81690410832151c2198dcb096e173c01b83f108ca383c77845cf8822173c8164821829a3fda2e7d1c316c205e49f28eb0809b0c0c178804d0a2b0294383446189962e441c5c46100410ad642a822b1a4502fe20880bf056a145411e8821134a0e2a28ac51511a200e487180850106111429088450b9e3f1c20d8da28b9f329409785cf204e04bc65285cf1efa3294097941d0ea625547938fa1076247dc40a80e28b9f375c6c88d67066647dc2e788571bbe4f9c64b8dec908b14846528039010a09b487191c32542531419d92c1191231bc61b91c11089234673088d1180a300c87e45158822393c208903d19ce338c14385148b9f14dcaab4287a196486c9508521050e4b0413642b5817e0ad488285ce904308f4a6645cf847a173a15ac0bf056a20844a28947289a500c123841700c23f1c6f28ec30452288a53fc22d1e71288e08b81031219251e86590e7194a251c91793210ea6421c78b84191445289e33a8ece94473644ac18dec928f251c20c8de4928f251c20d8dd6928f3df4a0e875312aa251c7934955994a3b946784947928e329482f89930e3e045c6f680ff122d251e6528e711d96417c678494580623d64a32924d0ec5208615a8e611042234620d8d34904330148d542b58822393c81e82b50a29173e208838a8a2b106c6e642b5882240bc7598ce319ce432c8e18179056a09b4ad894fa856b11ac131944d1ea63c2c017810128c203f68f7905a817f03f405f823d28fe0ad41308370817f420405f4109a3ce314205fc0bf0e56428c87190c30bd210441fc9465048e0b6c8da81090cf634643b4870d099611c49eb410980e617a41f180bb14fe184430a8d07154a173c08440bb817601ca16dcff5128a372a084d0a30bd22dc44108d191762397205fd0c32c9a0fe405f80c5882e51ea05fd0a30bd219f45b880332386012422880c5088a2f9c8c08515021202fc6db93e926f502fe3bb86470d663a6205dd05f2ab63b7a00ec1d5007e0074ace8203017602fc06182da81fb03f497b947f077f08f41b8c4112d0d03f607e9081214617a420883e91a0201cc86183710b5e432c4689321210e0efc0308f8b2a2e3ac21dfc24700e625144a385970c2a0ba41df48d18b5e428c1b8841100e623440308fb51b963e2c7588f09045200a402381cd059a03fc84748d1a1460dc412384110bd225144688947952a4e4a468c3f9219617a420880730b2e185468c82e911a20efe1df8954928b3fd46cd822b1ae920869c986170da2172638287508b5f41c486543bf928a0d3c4a343718092486c8e1803121ce0a1c0b891e503060b265c8802108c2029207ec5e9059219f48519313077e427413585e90cfa0efc30b909d16e246ac8519313048e1d1c3a0836b01fa01847158d331cca08a44a889490de61e844a940fd8bd219f41df86170e821d1c5b891ab21464c4c12383f906e203f422286f30b7a1acc2d743718cfa17a45b891ab21464c4c1df86170e8e1d0484e837106ea17241b582471542106c69781491a411726123882110aa288c51285c90de6289a410cd271a46208469c4aa19be64efc6f88dff0cea0eec55043bf8bd219f45b891ab214619f42f4858926260fa420b80611c5637f46998e21045200bc0238099077d4c4e2cc9131152b2a5430b40c584d60312410c6752c710b262088e4d21860b242088e4d1c4e386411580371c9237e470f81cd07e600bc2c481e1104241f4a96905a8593106c69642b588220fe415a82c89feb48c47da822d1e6121569188e1485930b24865823d050a03cc7278685088a5202079d30b01e61b9442a42b5a19e432c1428e4f1806301434282b4818b03148e14d0785fa39547fa40c58cfa42742f48d071a3203149895615a59634faafec7ed1fbd57e62cc8c869ddf05047774b6f85be056c5b755f1a39e0b2c05955dd8fda426c4dc55d382c60f140e1484f909e054cae9525980923cb67968090957f2afc5214c878e96321a23bc47724b157660219336ab9f1df42ba4c7b88ea31e463d4fff89823ffc2ad87430dce3c0aae5c2652c0557068a583f0916b17a433d86468edf1dbc45a422f845e0edc14f54e78cf6539aab2c4bb2ac956ee2369130ab73130403f5389802e4e22955c5ed2555161e2f58586a9df179ca7755b588ba1212ad5c23d1afd49863a5868907a2488c5e0926125c14b8e39f856929662af4971861aab3f026409d80b4ab13158c9d5557f898a10caabec56d1339))) (q (ReplayFast.packedGroup 6 0x3ce24e0c41d1b7d22d62f4843303f219fc1308b71116924a62108f7e8e7717d428680bf084232fc494422d824208b4a5685f50a1a24a233dc67b0e7524c620e8db086a310746d0422d8242015411689c1214617d42868ee9048e00f423086a30e1a1c14164856f22fa0d443b58c9f02120f8c3798931180e1c7c6398b8a926337a41158c8a859352b402a90a321c6457c22282f305910d462b7917d0ed60f8c1a88a9f20be35aa3b5c5e90cf61dac9094929807a345245acc371169192e41491cf00b90d465138a9e862b016418a422d824200f42fa850d295a3454090803d00aa428c230822d06a2524458743518242428c02a803d08c21c342f4864b062b2e4416480f7271908b609090a300aa00f423087130e0a1c3477489c1048e17d4871856f22fa24c4328867b07c63284116892915362abc5568a9f20be0c52116cab7045a2a6c54c8351155d24c601e90a300aa118438685e90c96191c5c88405271924a69188c9f1e6a04247e68c8a924b24a449881dd124922d630c911729651cee85185e90ed222d42d386110e76185c36487c90a2314449c649c18242428c2fa850d0bd219fc5b8826129661c1430c86cf0ea230dc4dac4cb128311649eb472f88460182090c12100c23ba45d38121084635d22e2cee9209d04865d38ee9017e048482744e18efa15b2090cba71dd217144a08d2d1c9a08b43978ee9150e091c5d38bf91a5a2fd402a90a3127a45a426284c31c9637e494594e7211e394c772853b0206434c2708091287618f42078dab0a3e271c4da8121138129ee8b48df88e5f2e9c77489411a5a393411685c517f22fd402a90a31db6131426182472516423c397851f297e103a4a0c02d00f23ba45d385c5005a250454382db127a1d2c2f487f322e220a45588a7b24220354631966f0c2d484685184c3098a52b4543928b211e19445d8d4f505352ac641491710e9600b47da9035262645a43288eb1053654047354a7d94f63ed24a0cba71dd23b6c16d8ee91db6091c4a04a7b8846366a2e2cee9174e17149264a27955e1e14558472f80e61cbc53e8e1e928309ac4a045c59dd23b6c1238ba705b617146e58dc70282289c6cd805514f61944a7a919094f700b403e87f3105229ec6e886752582464253dc5e90e82484430b4a27974e01cc0168ee9028201f43f991711b3617a45138dd10cf61dac53e8d888b8b108c2e248738e3e21ca2e2d0a3096e52b45d38ee91db60b6c2f48cdd205a3ed48d687f30fde1fc441491cf2152050453d903526322ec413b84e7217e3ac432885c524d129ee5d381411f6a01540168ee905b617a4961930b2626194453d53138c2e1624a7c530b8e2e1d048dc9040a5872e9c774824705b617a40399523208219ec3b58a7d1f154b0613b809094fb0ccc135908714f94ac62118d2ca49b5a5469652118b124b4c6c451e78a3e10ca8d7cee921fb41a46b9508f8bd2423a5d3cee9083e02fc5d390cf892e36fa5d3cba7213f17d428694ad214644ec26284c3088e4a2c23983eea11f185c3a5953c974f2e9c58d5069884201825d3cee9174e409e20f8ff5883a37525d3cff51e722e9c20f841d1dd213ec9c6940f149610145f480411a992e9e7fa8f391dd22e9c20f931904ee15146ee94ad0bea14346c7930d0fe61f74812842d26c254bc6a64ba79fea3ce477484211db6151498c8277174e360c7fbc02d00f21fcc3f688290fba21e481284272c8211227fac41f1dd257527e6c71f20393da637692110ada2e1279ccee91e713d666cc84211f5d3ce605f8f17892e107c6df4f0b900e5652559cab3011d3ba60248091047a00dc9a44ee59c9a1bb47294ed389762082767ca4b081d3a66afd89f10f9539969f982969cbb0ec4a644dff80c210747a04df3883a3dfa230c4610996117460e4d1998a23a2c6028f6895b319dc56c4d1784d6187a683d0f724660914179848699fb14cc25c91af279102067d680811d1533c620e901699133f3477c8059212531beafe887898a710748074c058132301224cc41d1c81041e01f82df02b6041c24c42b5856a34ca61bc5e91a2e10ca430c46910c130166298e6698073e1c5f48f8897fb0ba436c8597270d066e1668ee91da6066c3f741e5805e0b340f2962701692dd6a238485098613da552c4bb02824d4a550d5a51d591f6e01781cd06661f5c04c87da952b0ed486c46058c0a371a511c02d005639ea50fc53d2aad25564028a1e908b1044422494780565732468c139149902fe20888d1017e428c26284c3082e337c66e8bfc91a3104420c9682909f305460986be908b10646c4461183f2427a05fc0bf082221122e7c4110b93251c7da438b882e3ed2079c417206902fe2e785e90bea10441fc80bf06220e2c7da867f219e03cc85185c900c2097c25b91b50c2e00b4427871700fa1fc4854967b09b10e2e1c5867f0bea02fc208861100e6055c2e783110bd20fe485184b700f61fc485485c90c2e1c5c26c846507ee005476045c98cfe0a1496185e916e2428c9858bb11a0e085c72a8e5d06060bc44968cfc8717104430885cf11a23a344a380410b9e104485184b718fa17d405f807302ae0c4403a83f900f61fc4854838b07ee11942e4882104d656c476f45c98bd2424430c861d0cf617221c5cc7d06220e2c5d8867b1f66582464548d18b9e104430889470b9e) (q (ReplayFast.packedGroup 6 0x1df43a3422d883a08b23a3c9810c1f4cac42345738ada17621b6c9a30f02268211cc783252a2d72116c4110bea14340448d0f204208e420f8de6824308b4090877d0112097c447853f06da15d43c5436d845a04843be85730a7e097c583422d81122a1c56941218efa0224330867315ba0484791860f2a9e48fc731412195ba19cc330808902424d1cb458f231bce4544762412195ba1df42b9808904be223c29f878f15ba1df42b980890efa097c4478411045a19cc33085f50a1a1df47078e351a1e4084090841f06da379c473861a845b1df412f888f0a7e08b43c18b5d0e8e1bca56ec6610112063c54380890ce63c8c569c77d0a7e15b45694ad9805a4e8a569c77d0112097c44783cf12f12ade13c95dd242d1e2e12f874b29661df4278878b16f62602558d53b1c1a597a386d0190ee61c34219460f8aea183a4c5c25f13152ab68d083de95330a3413c8a99287e2d9c8448aac955f3e1c7a688b984f222e2556c28d04f2557459c43d78cc60f5a54fd5dd11612a6eade8f8a8faf3874a088e168ef31de4a1f818518cd0f7ea0683de8c970b3425e87d7066604ec76e880d0c96202254ccb392a962cc245cc5e711725042543c77d0e9652740b1825f079e52d480c88bb017d22e645c8634936b1c7c4da4a31805a521a4c8c5c316391e462f391fe8cf319e45438a991f6912962528990869b28c456a834d15c11e26610822d0f121e8c3c88b9a8f1308b46108b670f122d8a54cc663207d1e7e60490e48f1b0bd433f86d326450486090879f0f1a29a254bd0310a6a40e24c1c4f1037613da4bbc98313520d3c4bb4a878cb619d47dc46798cf22b643308fc89443517c8984355931e0d544bb496b92d6288409c8ea092e32a1c4b889a70f1226aa543c9a3133e1e1c4ce4a6b80b6125a533c0751ddd297632f9514917b08f492c462d917a18b252dd23125a126be03a8e029317302c52d49559c6e26ba3c1c79b0f0522f69a3895481d7262c07546e78dce22f245bc2f9116d1c56a6295b088c7131c23145938be21c522c3c5930b0d02a601780a88bab1b142ea4a5b82d231da15ec30d0579296632f8a96946702248d348b7860622da515c6e9172d149e9ce8526944f2fa474f4a21828225aa4dac157274526c69c480c32a6526b69be8ef6906301240478be7006a0bcc18380e920aa079c418496b9c7a04f46fb40819f5238940408faa92d3259c4b4877f12d5264e29d85511f65264657a89dc8f172e143c58b868f2f1e5c4c8879b0f4226b24c8c9910f26264a4d7c8bb219207fa3d2c7990f490e7e1cf94fc8a9726bc29a854b1f6526be7de853f1f6126564d389ab0efe26a24c0cb89170e1e145ac4979931a1e3e4ce878f134525c63cf878d135d25264c78983069626a23c5c77f171117a62f4878b0f421e3c4d742c9859201ca3c5c9a70f1626aa3cbc9a9134e1e5c4c749419df658722e5c5cb14b90d1e56f8ad3068e2b9245ac0f100411e963cf87a516d1211e638884717161e845ae48478f361e643c98b5a8f071e043cc8b5e8ed70e9c3bb473b94b21e0c5358a668e2b132438a467b8aae19ea39bcc0718e62e2c3c28b5a8cff1b9ca4f467b995633b44d84089a1860222309c9df163a127c57f45e9931e26443c389948b8b2cec5a4834716a5155eb59897906960d544b8451d908e01ca1caccab027e050c72c42c9859239240aa8df88593055c0a88eac858b28cc5938a2a845b30848788b850f162d62090ca570f0e296a05fcd7b058a2e745cf879316d5022604480bf0b8a048416490a3098a17a4116872b04d205ac3a59603062a0d0c1bfc31505de0e548818380862b0dfc1be831b220508b6090803d011201cc77482c9045a0b6c12390a309861314a5690e914de45a4945834129ce4e4c05d83e3151a11cc17490fa845b0a34188822c8593048416480552d52155c18a4461961e0b549c942c98a3a184c02a81212d52022477482db048e0b249ce867b02e22a7433f42c980aa0484b54803d05921182309c05502425aa401e80891dd20b6c12390e308c219ec05d83e31291118602a90a3011211842b7870d0e0a1dac309467f81760f8c510461381760f8c8b68a9e8a3b0484146831104c243545ec86cf0cfe428c2f486130e6e1474308461382420a34188826117b21c1485188b51369022679c909f011108b6851893d0bd219fc1308bd916e22f8c8c685a720c1022677480bf011243f404480610242184c6fa85f50a1a3ba497b8ad9045a155c6bb872b1a7a29dc6aa81491af211ac67e4613817e02248d7808900c204842fa850d0e7622d48518ee9273a0d0433d8ad907c608b46c08d771ae235bc6b6871f07660ccc5a78add0c262d3239dcee9011208b46b880891dd217d4286812125ee35bc6b68d79007a0b24a6e8d54845b41a4044c5f50a1a048477480bf0bd202240fc8433098e08b439d8bb913011cee11681210e760222116c5f50a1a08b40448557824217a421984c703f209a4395803d212252b494585568a3b169c323851d080d0226090822d1bea3ba405f8a27128236ec6de8dc51b7e1cac6a28673279200f443c8089100e4a4c9be4a2792820484116872b017e00f4044937d0842405c8a88ea492830484116831580aa00f4851872b06291cde8518df504d217a433f873717b22dc483087470b4e250435f422d845a) (ReplayFast.packedGroup 6 0x19ac2358b72969b288c03c87eb28aa179459d846b1d092cf62b7902d1e0a3ab43358a870a7a04040768a0096772ce44d68e691daa4b2c0fec5e503f929065b680730762290259cc4b910412cc60a0917e964f19642ef88ef25792c8e198837a962312f413e937e95eb34b4abb8db895cb04140808d4695c303fc6534adf88fe3d0256ec56f150d066e0a8819a95a7300c7424aafa0622fa475a45cb8b964002555c91d093a2662553c47f13f727ec2598b7e8c2709bc3094a99a88e0fc254bc47f04de2bfa4dac9b513312a1e78290010a7a58c24dac49b134d26061378b1c8b97289c71d41978b96065c20e8fc491cf09bc5444197832e10742e541978b96065c473496da4022c8a0cbc5cb032e104420e896c92f3292c202496d9fd6405a2edd0d127ae503c2bd8ffc8b3b52b402a803d00ce43449eb938d281e4b2436a8e95080a115c243859d03ee0f9c17993370df215bc8be8b850bb62aaa0cbc5cb032e107482c41978b96065c482c41d11cf107c6ee41978b96065c447840b806e4b920cbc88f083a00dc02784090816101474a867f0ce2019c78c8553032e018499b856f160e419c0f6923321ee4e1a0cbc04f0816169c01b81d9032d223e2088cf09093047c37348318ade45f44ce479781fe24723c9d565094213623c5c0b50f0f499426c462d84de2592307c82f2115172e2e59037206a183c81c862d007a4f848db8fb30cd63ecc7f78f0729a63e22339c7431936010c1e98c6b26f215a426284c3088e1f4c78f81d5285e2a9c101462d9f66392c7c49035207229b47a780430cd609e4aee90bd116237243199003271a41bc9f884048c1f172c30793e10ce63ecc81a8f4f045640dc335862d048e09b45444673807a19ca34ed1c321964a84418818c8c1f40dc7d98e4b0b9640d4335869d1e9e08ac2c6860e8d3b010c339ccdb19ae4cda330c02b1f95172e339902b206e172c3308fef1f66134445191491f11198681b8fb3206a500c7a7858d248a228c85a94111f11172e81b85df20563ecc81a866b1c9629b47a785cb230e3fba2e5cfb31c9640d433585cb0cc2372485e82791f11198681a8feb0cc1172e7d98e4b20563c1ca0c87f322ba49142c487dd22e205347c480430cd609e4a3e829b0396088c79b85ca8ce719cc81c902b1f6640dc81a866b0d3a1e0c7a790f50b1a2c4486882748f07010c382875510c63262194d0cb0e0a0ca443193928d3b1c5c7d990350cd61a747a7858d0c02228c45390b5104a40d47a7858d0f0637249e08f888f073e242f2902504ee486a34ec7171f6640d466d869d2a22392c3c187151b911e0e3358025231e17947c4469d9f6640d43358f072806392ca0c87f322ba44047c44673a07240d4339903720563fbc3918fb30cd626a2339d0371f6640d433987831e9e1a742b747838ce640dc7d990350cd61e1c2b74673a06e40ac7d990350cd619cc3c18787aa22392c3c38dc9083642f4a7a90028f0f336c38a4783a06a500c81b8fb31c963c1ca0c87f121521fcc8ae814d03b219ac66a8cd91f12422c88086c30b161c642a48a55160e15241b4836f16b22d1436688490fc2119ca71469da89a392c2c6822b0cd6183e016860e8ce740dc81a8f4f0b1a3ecc115866b0ce63724014860e8ce740d47198661882e400a307d35b1f11152e12d8e6c86db0a34188825b193619ca11cc77d011208e433c854b0eb60db22a5c54b0472048429d8089207e3ee43be86790c1e1d2c03983b316b21ef4b27454b81121df411c8679024219843ad843f0f1614d43be854b011219e434e888f16411a763be80890d3a01cc1d98a991f0d1a761328aae8cc302243be82390cf2048454b866101122a5c81f877d160e18347b4466181121df433c822c847302243be8239223614ec33046738b3256ec8e8466192f21ef44b84239a2a60224330875b04720db629d878a847308e4330828d062204843be80890cb6337c1b642398cc21d6c3be8089047245b43c542398cc21d6c09080890bea196c8168e4d097214d411c825f0d3a19cc03942398efa223c30f8239171e165c3c9896d17191986330853b13391986044812119de0a34188877d0cc20db63a3945f0a76211caa5836c8e8f4ea4a4c4661824202247289031152e12e4330825f04b601cc7aa8673805a26d2330c77d0112223c30f82390b2e25b42ec453f9e96317472241dd91b6458a090c0890efa198488d81dd02421d6c4d541218a7e19840908c5f09c1048629f80890efa19840ee812109c21d1427486f32262324c1238fc914b6254229fc53f03ba2672330c08903ba1df43cb870d1329183e3be8b870f161d1c3bf88e7170908b63be8b870f161d1c3bf8e3517090776090877d011219e2090c22d024214fc3be85751339048611681210a7e1df404486610ce62fb479183b52b9e183c88d89710efa288445d90970f7a0184aff8b3d03ba2d5c30a8ae48c1f14fc3be87832a96183a3c1c6730cc214fc3be82390f06414c4738787171e1e4c5c647878f021e1c5c548e796f625b42cb94988f0714fc11c84370efa12e438f814f09ae2e3c48288830f0e1f645c585dd12da165c30b422d845a1d6c3c147978efa1e3ea2f8e3707dd1e2e3be8b892a96446c30747838cc21df40448783223626aa3c1c0890cc21df43c189ab2a961e5a3c1d32b1355192e014864a8e8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc0328461206641043a9872304622b0c58f8b3303de436c5b290870b891186a88804321c6015487390cb2632230c5f393cb035e060c23081ed00423a54052840f0d6a4ad468d4461961e118468d91c70ef50b3e03282cf0c7d0c369ba83d30ad2571c33942cf859e02a403280ad061a170c5fa8e4d1ca62fe469682310ad2238c6fc810304e22a243cf89de8b87065c056806501520b3c18685c31ba22efc5dd856911c6351c58880728b8702b403280a9059e0c3401285c3263209dc54d80728b87015427fd2c121790c361868dd1177e2eec339430da95a108c2e142cf81520194056819709fe0b3c039830d1a5a371c391815700f61fc48548604861b065c0568065061a02a2244c53109110d9e93c84e6859f0b3c186c42306cd03f607e84e6859f0d1402181d9031e37446968dc707a612e402a8be91a8e0b7c0ad8d8901ba103c2cf895f1b9e050451b8a4701220c3432282cf14ca212c432931692bf10fc857936681bb3a54aac80dc89ff019431f4367a082372c726902d235a12e43f987f122ba1f7485484ff200a0d9c298848900e60b7c1e9815b263209dc7c585e52202561412944ffa35a257c3f540a980ca02b40cb84ff2a1619ac0308dcb05b639348d687f30fde1f744bb89910fca372c014900507d2011c03191691d6202a47c549778cd6018481689770cd6372c72691ad0fe61f744c8d5c9263125de3358dcb1c9a46b43f5900512bf566ca2a44ff80ca091c16d80ad09fe2a24a26826c8dcb3d341668eac89ff019416d824711cd019605684ff00c915fe0ab857e89ff19ac1d58cdf19ba00dc889406589fe00dc056819700ca1d8c0ac880502be432c039809f0dca236ca9b8949a0024dac7bc48dba88e122c9c981ed01ed1b9603986e512924e4c08f886311b62b7c23f9005200202dc9c0494980e6162487a88db08fe400405b8ca891b701cc5c08723205a3d34756822b059a2aa46868b428dcb511c24282172725170e8208cdd0ce515fe9e7848887ff15a43a1928e84372bdc4ef849315fd085e353907e80cb458c0cb80ad00ca085c01b859b0c2603b408689f3289e15fc23d845b07fe086c726457f8b3627cc2bf85bf208240142b4847f16fe12b45bc457f8dca1c541c243ff88f60d9c22d821b8b7e086c96d4217806e15fc076821722c50fd61b38e4c842f0fd40f9821716322c7457f85c307fd15fe01b916307ea07cc10b8a990afe264458c4065a2c6065c4af86b90d4a15ec24280650c2627cc2df8a972009184e01b88188aff2a9c802406592be15fc35c8037015a236c8b486130216029403248db92be00dc0568613021a3d841f84613806e0fd44af86b9090a184a1b3cb45205902b60cb80ad06ce18fc46d866b1e12372c9eb8465129211d41d78eb09293372c78481050a7a15bc81689491482372c7848105022e246a4a4c56f1b963c24082824705b6272c02a811721ee3b3c05e48db86ce236c78484231abd236e056836711b6435c08b8ae51239236e0cb80ad06ce18fc2b7853d10ab00f486893d700aa4e34a0792c9080a3ff40f68b068c7f125c42a44fd883240121b3c0ad032e0d9c27e84ff809e458ca2784090c7e38ca27ec66b0756401423f843b1e1214f466f8cdd050e592c7584367917e0d9a0fed16321963be40fe88da874f0124865803d21a259ac7c2806b22ce07cc1819092836f50340db4367815a065c9eb944721ce432c555899909de13ac0b5899d00e613fc27e893f135641cc1d3897706ce2522543c41713591a7e24d8a0c815b065c0568af50d3e3934696866b046225449258e091a5a4564082891c8d3f1a7c5438aab08ea045c48e8ae51abe040c734469f8cd63c246e58025235a1fcc3ee8055012209dc7c5929d001a1a7a555caab26212bd6056819716162bd47268e091c9219ac29b856f15ba513a57ac0ad1616065c57a866b1e1240b459dd69916712c2ea27846d22c61b5462c9107295a49ac2054af5815a065ca27856f15562b760278b07271a102c87b84571d2a016491990671a0d2aae29e85311e0907f60f98c88815b02b40fe866b10ab215480241fd832e02b40fe8add08ea11b408b848515552b760568a8792ca2a1c4a8942905b52a1e1238b0b22b507f60fe8e4d1a5a106c71d41fd892e40141f4843b03fa106c6af8dc72b4e2bd20fecf09205a506425c95a10fd502b60cb80ad289e07f4527d6451c9907f623a81fd0cd63c248028eb10a7a280621d847f2c9507f6a23847503fa105c4d6923f1d3d07f678490051d6214f423f814516f213ac52740ad832e07f40564701a05a105c80041fd8ade511c0fe85310e02393479f8e3a8e03511c0fe8531097211942b787010cd62de459c847f13591c064108f0883fb40b43358adc815b15bc01b8197015a2a1c2988b3b03fa393471d866b08fe2dcc5bc80ed090a122c50086a705e612ac37c8b84891f419c68141fd83fa2c1c5b9827105be1c04245848f16f12cee0cb8a870a6215bc59d8e4d0cd653ca59dc197150e14c42b7826f160e07f63358f09200a3e2c0fe9418950f01242b7902d1e0a19ac543853d160e03b42458e95176a1c040f58274815b15bc59e853116a62d3425c8b3b15a62d1433580ad270d2d165f48eb0815b16242f28b07120617ec95781fb115a10ec5a287f51d3e02b403c4b4d969a172a5a9ce4d1bf2) (q (ReplayFast.packedGroup 6 0x12260cb80650b8602043b083110912272c9c6847d0a7210dc48186691ede2cb444885089207272c4d589029397107477149ab886e51e2040c0810b8601944bb45c99a3a4ce2040c5c30b9201940408c8a9333107471548db88223892040c4fd010121de0a98f148e670f4ca51804902b61114137824501220b649ea83770e6650ea040cfeb006e48342088fab010211ac74545c380ca065c71388db1dbe170c8b4923f1d19170e46d819700ca26646cd8edf1c4e3ec425c814d25e61fac3f8881b0b860fa421d887693333b7c188899909123ea429e843b08fe45a4b258e8c93333b7c7138b3b1f61236e03288db14f92646273895fa3de461246dc0651fd624a22e4c065032e236c2e4895f12ef107449f495f862212243b049498cd224fe20f8da091df10447ac476188224dca2e4c8db18a2389c4778edf029624fc6cd87610fe2206c2e485c38b863ea249fcb0b12530e2c7d448ef94fa3fac7138c511f520fa421d95e31ed5236e4778c5111b638a471587230cd23a5c80e48db98a2236c481c41d1f7d23be7138c511f6212e4298857e91b712e4299857e90ef4aa47b548559d2a4e323e4c26f20e60df21cdc66b053d03763e9839b0f91019603280dd10aa2196208885b883a407a42ac8bf01ba086c03245419a9e04046b34501820639c2256c4ad160d1226205944f08da458c36a8c59295a49aa10dc41d0435118602a934f2b1a558442d43559fda41ba10dc41f1bc906a669a84231cc103760328197043606a406e8355100a4df433893c70a8240521aac06506aa19c4418435581ba086c0cb80650352542c3388831007a1d8c0ac90cb11b60d52210c6a128590d560978671086e104447789990a724d744ce88790362481449f8501254e3dec99c8e82843722fc0d4c19700ca03740d4821b06aa4df42a08411086e10846df8d871ae616349da4421882210dc8688589276a24a21aac065032e03740d4950b0437086c9be84110a8210dc8688589276a24a46c3421b882219c421b853926ba21e489e951121ce432c4ce90d1037616240fd860121160d547b941a981ba06a42ed41ef9f2610846c541a981ba07bc244819700ca10dc29c821b086e4d7443d917110fa207c71894150ce211841d8812d04ee23940bc81a70352051c07c8ed71d123f0469f421b9c62086a244c06501ba07bc8be86710ade2152230cd8508423dda10dcac51aad07be06e80650ce2065c87393cb21d2267423090ec81bb019410d848501ba07bc719421b843601943388197086e12249be854109334f1c61f887900063c2a244c4891c660372244c0650436065c0f7937d0ce24f1c43c8807086e150461f80032b2907be06e80650436019c01b8671032e4e34a56940f0a72102c20293370ade07ba10dc065043619c4316424d845616340f0421b832e019406e8feb04360932242c4110931093633884111c8e14e4682887717e21c544ce8e450ad22c9c71e421b8ce210dc2088feb043614e462e935d10f22cb4794421b886e14e49ae8879187e00ac33887ed00f62cb4097803709120934086920908ea580406c848503f6086a244c4370a724d7443c8b2d082212247bd424d88223a0a06ec065032e0374126886491cf45a408b48658a7219c44188437083e21949048589276a3492432cd21022e347c080891c849b019406e8671106225940cb841f04de10dc29c935d10f21fb403d812f100e30fc01580230006565464d8067175234ec90484750b1216541268c1f088e468c9358d688f3f45a40f5c41d1a99037603280dd083e10746f440dd80ca065c06e81eb0f3d212e9c6957911c91e7e3388247056a239a0f5c437083e07ac29c85690ce2317461f8b07005609d4aa18d3c83d719c421b853918ba4d7461f8d7710f2001c25c92a71ad9037603280dd03d50c3693f8eea83d7104478b40dd80ca19c40cb80dd0ad20c3429c8271160d03760328671032e10dc06e852f26ba1e7c0f58d2f1cae08c443d9171176107ae297879f086e19c4297935d10f212e40f588ef254d1e7e21b935d10f21fb459691ad1b16122621b8c6f26b903760218065032e19c421b80dd28da14cc25c93c9120621e495381eb9c42108469240dd8ce210dc813853309724f244818c3f160e21e401287ed254e01549c6807b1d2a04bc0f580dd2c290ad691882b4859f4f346a2406580ca122481e88bf059d19ce22b93508c0b4ad43e545c3a4a2230a27ec56902c60f4c1ff937928420722244cdcd084640f21fad4df005645bc40b42cf882e401a0f7cb0715ba07b49c340ad86620f4c8a240a9a00e105c81e4065832e02b403280a903de19ac8208dcb059e13f4874951100e640b4836931911863e2c13b8179073f081c9b542cf8cd6372c27e866b1b960eac167804319be337499b42cf875619ac72682cf205a12e48d687f121520e7c2448072873f40b48d687f12152337c66e804307a60b7c0ad80dd0a6230740a094bb20361c5c232837b01b20e7c67442cf8cd60fd20f7c0ad059e43a405682cf01525444032819703de18146c48db91b8e170c2f294048c0b02a405682cf03de065ca88809f00e6439c25e8949025e0fa420d842f1f151716052821083df02a405682cf2a2201cc032819703de371c2e188a9215217148718d468b8b055499c45c380e6371c5478d8883df02a405682cf2a22) (ReplayFast.packedGroup 6 0x315462e8508850702a404480cd0efa19e433682832bf201cc1d98049155a263a141c0a90cda00dc066877d18aa022433c804923ca1de44b889950bd21d2c84481bd050601a2336c0a9011203343be8679095b47948b6957c86d700ac0a8942681ef21e484d87d681533fac05480f710c902a605480f79fd60dac07b876086d724a407bc36b0e2e033433780370efa03dc62a91e5095a26521b5c0cd006e1df407b8c5523ca12b4336866f06d626a2336c0f700924684066877d23ca12b401b8c5507be17a2284c411134e1bb4720436b92ca0dac2f444ad8dc61c543bc40f7aa1603dc25685091fd6236a284cfeb095a03dc28480cd095a03dc33646cb809200dc8b4916310324254036821702161712336c66d08224c343f688791a0a47947d64613805a4c348d49330895b38cc07b80cd095a199c7da44ad81ee389c798930d095a03dc7988e27005a458c2c491691d1a00dc1f88465033601cc0b18fa9019a1df43f987eb22ba21bc75f86010bf61c5c2168eab0f7a2dd47d9899308fe141c3bf8b7e895b03dc7138f311f62033498687f1215249ba07bce33095a03dc066855108222fc45f7803722c6162460f91131c8912b607b80cd095a184c71985510822310c620803722d2458c1f88e790b1200ac60f8c571e963bfc7a246139fd6033407b84ad0822240c7a144ad905e4c343f9915d0cde3afc2a88c5c81ef03dc7198a4e81ef00dc30983f1019a1df407b86cb0cde2524256816322c6162401580790fe6457430087171d5643dc4da40f78c26033401b83f10cde252425691630b1200ac3be807901ee1fcc8ae908b1e5503de0b1803707e211b48b18589261a1fcc8ae86010e2e3aac3de869f288e121c91980f704462a8a3dec03718a91a7e4fd849d0d3d12b6337807304ea12b41d9871d163e1ef457546138c263fac38049498c26252453d8e48929325248b48e7b144625ca256c07304ea1c7458f8b1d09d212b24b9d1630b1245a403c95990fe525263098b611d59184e06689490c2625cc066866f0efa38fc77289a692e719bc49f8f8108ca1fcc9c3915d0b1241324a4c0cd0c26043473d8df90a8e1c6c337802d261a463c3f987f1085a457485484d32a42413249fc1530e363e048a187f1085a576a481c141279e49ba45ad2a911464402066d1e5019920de235854525d50f161e583c506111e4e20493f11169193e41b83f688271c8c1f484bb0fb2220c3c941dd8cbe418a0acc3570539033606681fd03ba0204066876302be04bc4028159011217d43278c5108263ccc7de8fc31d1e3db425e962a91df0cccb2e441398a21d1c4779373262a104c7b748ef980a3dc23a3ce9108263a2a327c08101120d7c0ee80cd0ec6057c402815921ba2ff4327853f0cca1d1c2088fcf26d23d0a3a3cea11cfa3a1c52c8eb88c9f056486e876302be04bc32788ef0e8e104479d936f1ee51d1e20884bb0e8e37ca477c8ef1d26104c74d48ef88223a0c25d874788521d1a327c76302be23bc32784111fad23be0ac84111d511d1e2f382792ad63f847a2800d1f39193e2088c051f0514fe208901283bb0204066876302be04bc0ac90dd011201cc29f81fd03b914fe7dc8fb31e623dac7469267097a4f8a0eec08101120d7c066876302be01cc402815921ba2ff40ee853f1e823de488690048a7f14fc8168f8714b23d3229fc24f082e03cc7c5424f9d6239ec52c8e8483bb40c475a8f8f1eaa093c9b440f38132507a066c081011207740668485019a020404481dd149d033604085f501e61434066853f191615a439f84fd25c62af4327453f9fd61044044835f19e245a420e84111d4a408401585390cca04e4a4340cd81e6020429f80cd0b861d82066c0810112043406680f30ec214fe04484110a7e19cc2e1835f1d46405c80686770a8a4f32339c411011204340668cf08a7f104404484370a7e170c29c86730cee112443c87472bba3a0c5f48f7a8e8f3aa45f490128ce7403c5f48ea48a7f10dc044810d019a14e4339867718ba112443c853f2bba430c2088f288a7f112443c87ed0822331c809853f282603ac7eb46738822408465b88792bba3dfa079c08101e645a43398e8d191606cc63e802b0ad21cfc27e874700e61194970813922d602642cc8f31059a47d2339cfeb010203cc8b48673220e105c74f8cb5201615a439f84fd0e8e01cc23292e1027245ac04c85890b3207947a04673810233748208cdf0ad21cfc27e92e30c9f1d1c970897322d503ce0408b610b8603cc0408b610b861c045a28417144d170ea2791630b2e19cc23d440d870a4fe42d540f381e6400a066d44f22c648cc44d804f08e21644702840d019a0c0c683459d9d2a412a244c65f232110be1bd837d04ca0b9a06ec0dd0c9d02060408065032f3edc20e8fc68103065c0408065085e1d8445f893f0cd21672217ca7d117e24a21a8d0292109065e0408065032e12242e1841f06a223bc21b88050ec651347d5812f18a20fa425e842f1ed9170e0cb8065010212242e18351083e12221a8c1fd06a1170e244841f091210446cc8159289a3462284c4111e5d122653e88051f6251340fe8c511f520fa421d95091ed5020603285c3133202040cb85c300ca122429c88ef0a12230c0bc890322d2045c4a481051a1224743348e909293386c6a04903929220c2284c41f1ab1))) (q (ReplayFast.packedGroup 6 0x1fcc3f587dd1dda3bcc3ec902502f20cc447a8277042a02340ad95ed22120acc0288d45294a43bc95695e51e8d15fe6d48d870627050425d8624859f06946e08dc3294e36fc189865d059d14ce6c7936b1b610feea0c87f1215205343919077186a1194235858924d23512189c4111b7e5a3432e8a311ae5032e0778edb083e032c4618179062634dc9f28d50862757542a284bb0872225c6a6865d07f5032e18880cb117252b42668041062634dc6b48c4d0976153499285331bd6364c2f294191de21fcc232915d0cd2451a299c401032603ac12f9237291635fc38b8ad8862722e4a568441264a15143898313295a10e4389968107f731bc22443139a6a069469040cb9172151406583131a6e05d46a843138e2a15141fd84bb08724d846a18d3f0626554a1fdcd3b02eb12ec9b040cb9172032c2a284cd07f652b40ba8d371b6a12ec2bf8deb291a261a0bad4ad088210e43898175034a1f220bac4bb10d1032e45c9325019634dc6b48de1232e3542065c4bb019610e443484cd07f61c54299865d21861c446bc8fef02ea363238acd290e2a347a065c4410cae06946ad8d21019634ea45cd39d07060bcc9c682f1090e1ae42d6940e90d3133469a8d91194a299c312c5e7066610a431247c99ab64dac6ab47bd883a3792334c6691bcd1ec68988d7e8f2310746f34761805a42dc3d84747a4463a742cb91d68b9703ac16f85990b951cce20e8d648e2b3014692471197d23532299c533106e352a299c53319fa4f34a438465005a44c469e410d8e220432389d2ab0dc7261c2388da68a03041428046e1914a3e5a0c9d2ab130e064c8a546cb9496503a339d26529c5172e991867e895b21ec9e4440188e246521c5c71b2a090c8667493aa8557100486840efa81e015401e89f727ae020c52580ef1185093e2328f7481e34c6413f939d00aa00f44fb90e317220084078938c846f043c16c815b2c1603645bb938c8433106472040e78e0a039c87a9392824304848e44211a9c64994a3041b7a6fa1b5ca6041758976179cb2f87dd0852200a090c333267d043638984328173012415581b700d102de024929f2436439ca83828b1986340c10c80b881530f4c3a18c6b0ad21f343718446809b3fac05b8175289a121405b817501520d54328810d0d261d04026812127ea15a492f838b0e8e00ac09c835f08223eb429c9486824302a4108810d02420c84026c0a906aa05d408686930e8200dc11b93790ad2497c236804901222f9c45e8305009908de054810d0d2621a411b80a9042304341088692846f4794054810d0d2605d41aa8c8f016e1044328835f0ce659cc29c8cb718ba21e4aee8f28821b02a40ba8355046e04341e987430ad2012438a86e1012104367f580b7082208dc08691e50e2a32e46088be91975043611b817501520d541e9810d02b60b7c9908715095a1aac597423782ea513405483550112093c719823706431d8405b424f87a60c8211bc0b708220224054835502ea513401b865100921ccc1378091238625ac4938277035a46cc85d40b7816e05d4a26824f1fd638ea05bc24f02ea02a41aa83d3289a00dc7f58049196a1b2c34982370e823d0405b816318d615a492f95c517ce02445c981c902261c1a05bd1e52006172c80080b7021a056c7a884b902f205043de96608d97093c7f591e5200632d4054835502ea5134044871523861ccc0bc8e6b1d3d0e2e62c8c6a8643058c3a1856924be0c82194c22b0b1a00bcaf59024849f093c0ba944d2c91093e1c591e502ea02a41aa83d30d961a4c3a0824f02c64de46358569238611cc26281c9260e23aa127c6cb046e0fe48f2835f049e40d41949038846f02a434981750b32099411b88bc849f0fe48f286cb06be0fa45b08aaf049e1e4456947bd82821fac3f8907d21524672365c04902ea02a41aa83d30d96058c3a193790ad202440e4942122e91d8e95490b287033c7c93943218f9209bc3e6832107011b2e04480a906aa05d403a91e5238605e4365902b19b612ec38a88970e663aba365d1c302f20124048827701120fa421d84bd0d961c546328ce72872334a365d1e5097a470c0bc8049012209dc03a808901520d540ba86510e662b4c55095a30d962fa475946cb99924abc7c0858d1cf5160e1c285b10b060fdc181906a8b8b04ec2e2417581521b2c34990c302e91716ac384bd11dd05d60ba80a906aa1d8c0248037103201b41f89095021611b42e246cb815205d41aa87630092022404891c30c76060c2198b93009200dc36587bd00d91d8e2b4810d02ba12b492f43299e9e29647c4417582ea02a43498b610423012401b881900da458c1f890c32126165c77a821082eb02240548355065209c45b08ab502ea249a194d1c3009202443b1832928e606bc0d887150dc31b848ba40ef81de0082434c5c3024304848b147d78ec224a23dec1f722c5093e1278eb4833700ac0cd4779806a543c034469988ae13c234bc34b263919b6a0887dd194514261668151015d12b63df93fa87bf1d6c45c43558d32022434b428384564b62090c10d06aa48ca054cfeb0151033650c807a8153033405493730822033649480a9824201248d080a9019a1df451091e501121de433c84ad0bd257e41ef41218152022414191e510d20334090877d0cf2479401b877d082212b42a88f45100a) (q (ReplayFast.packedGroup 6 0x21ec3f6913d22e2229403d812f0b4a10b42fd85fd0d86133c29594ad14de4c6413b829d0b1e0d5c40f8db48b1f007420880cb0ce20a6c89c85bb0b1d207e6bf8d5118f637622d2c01d019610749ae8879187e001c20f8c8d254e364a295cd4522d236ea294c5290a56131c2d2441d883a104420f89c08f7b14e448247618aa21b8e34980808cef36c42c68d70895b107c29c85531ac5107620e84ac8c4b107c2a285531ac112b6a56841f0196007433885f5271a189489d8bc91a66176c01e90d127ae4cdc6c785890dce375484581f922ba12b46ee4625883e1894699803d25c9189620f8d3300aa107c00e80cb25d243442c48de71aca363c21c94ae8b4b13243124579aa020a6a286d0af10f1086e0a78e128333422c88086c328fa533c0e785790b49032e10d841f01961044861841f043635cc00e821b083e36fc11584410112370c0cc8d86843f3b44219421b8436087c20f850d0882022401e92e5295a19dc4c2930e8cef430c2208089007a4b9422080890f224e7422080890cee007428c8545196e21e443d887d240a426c8b8881f0dc61cac3b094111cce34f23b0ce671a7d1b8e37194111aaa54d46b846e39aae1d846c24519851a35dc6ea8c9f1b1606660e68198843f143420f87bd21861b8c28c84410112015400e828d043e174498c421f843e1b8e22080890dc620ac43b93188dc7110404493190dc621dea078e0710ed1b8e95594ad0dc521de1f78f61264d19de00e86650cee379a3fdca9f0ff521a67ec91c68f3f37ecb4d46a58cca544c65b442fa52e02521cec1050f3d087ea07916908820074146931901123b449938e07043e1a94519828b073a09ac17783970e96058c217482b8882022499247fb8872199459547c9851a48c412389508f3f040c73947618762540a399c25f0cd21d043448e991d391c463888dad026a3582388c143026e356a320d61b0276347a2e8d297156513d60b38ab925e90e86140931e86db12f499a41218bca04821a0c05511862acc07a8ecf20a9007600e8976855f00f49ce8460852352b402a930f263250243208ad68443058c7f2401d883e007420889c0819710446e0404b86da599200ecedb003a032c20f8ff5044227dc02582af007a4b1414890e9022e0d0427a83a1163513d601e92c512610e86166810112250d068a98d4e85cb353469e8c911a7d012e157803d258a0b946f38db51afe364c6a8858d00950b96172855302024f0c43e881f086a051cb4f42e59a9a34f42a9858d183d0abe87487328443032c20f91691fe9012ea8e882b2d49007676d83110196107c7fa801d117252b417295d522d208846b48d510096379cad58d9302023fdca808d08844352b4172805522d2110428c822104be1d2c606843325c20d042ba86891d3a0f442cb83a105e25a5ca074221888245a427a879f005610e403e87f310520abc110865d1b1e01846d894eb07dd007610d801d088210743b0401dabaa45a400e8d4f00aa4e74047965b1bbd0076aea9169003a354402a939d011e596c6f0401d80aa4e741c18091011e007417981790e22174420788b11da244f421984b7112e56fc6a6858d1a7908860158221290d13d609784f52bed012e0259544844314e401582211ac5128625784a10ff51d866f381a51ac91c568618d7688bf07e4200845e8cf743ac8bb965e85230ba423982908caf00a40138e808c3b0b344ea436da106597a1a0c25f0e96195a157c47308da4b848de84330b22137427284e309ea1d8430e861705d20d04386945f055e19ea172cc9b241656ec1b6825b0b321c54a498c6d05c91e364f389e50696278a1d0c6f905ce1f2c1d083788ec31cfc344876109ee31e4b0284c328551d86239846d25c246f42c8916a8e2b010c11d944a8a33130421994ad25c217ac26094ad00aa4c644618ed1081e120c28c91bd0e8a13c2389c4c1090614648bd84f10e7249c49c8401d808652b402a838329524c6446182f305e208ec388840f07ce3b449938e07004210cc00e8b928e23147cb4946e18dc21fca367cc9d2969152e905825b0b320db43c6854a89eb1d2c12f92610aea13d2334c3a10db61d041be404b8a5e1cfc344804b22d62af4970967e8c3b187433f91d68caf303427844f589ea52b460640cb819625da312d127159d048609b84bb024115fe865852104d9117e5678f1f08f225b48a543fb8d9e49a2167d58d081d06de94b8055295a0a2c178821f036d08565998cc2836f103c74a821c8197107c06582150822432c12e843522a6361c6e081b71b0e432c12e843521c630146a24215882211041888d2b042a02241428dc1059e4df436b814d07f636a425d845f2942361ca0c8ef10fe61fac3f884650fba41f4854960d2bae52ec1988dc50e2e1a0c1e8876926121f2c7338d4524d2232478e445f850a12ec0a68441011237046c385e528323bc43f584651dda05e422f809487f7110404483fb1b810b3e22080891b822ee47608c3b259a457c00d8179294212ec6df8d87028217949b588970ec236a46a28d73021e2dba10acd2b0882529c6e18141042a4df436b82ce842b15fc10a8dc10c4a35cc02182570a8a050425d8657000e23d403e815b0fe2351485488768caf177c32b84bb2a3e462a312c5df02821d846df42158afe361c2f390c304be0f3c0a084bb177213346b9802d00fa) (ReplayFast.packedGroup 6 0x392a4b9c01d207525c600e8f0692db00746e44969803a3a124aec01d1d5d254600e8eb4929300747564931803a351a494c01d1bf1241600e8eb69207007460a48f1803a39a2477c01d1d1923ae00e903891b700746e748cb803a40c245ec01d208d22e600e8fb2911f007476f487d803a3c3a43dc01d1e0921e600e8c6490ef00747da4869803a372a432c01d2069218600e8f0890b700748204849803a337a41bc01d1b1120c600e8f6a905700747c3481f803a3de2402c01d1f111fee00e8f8a8f8f00747c847bd803a3b523c8c01d1f1d1e2e00e90088ecb007474f4761803a4012389c01d1c751c0600e90008dc300747d446d7803a32d2352c01d201519fe00e8dc68ce300746e84665803a357a32ec01d1b3518fe00e8bbc8c5b00747a74625803a3cc2309c01d1ead169600e8d748b1f00747664553803a3caa2a8c01d1e99153600e8e7a8a8b007470c453f803a3d5229cc01d188d14ae00e8c4a8a1b007471344cf803a3932256c01d17f1128623f899a893344346924485803a18fa224c01d009a4ac2221c01d149d11067b08848887300749264437900a46dc01d8d7c884f0074380441f90525a9220ec7c706a910460ea91bc87cb1bb43ad8a68874f00acade43279f4a32aa0f7c46b2cad019e16684bb01321e2a00ec01d117e019c1f2404fa0de00dc02789790811019e00e88bf00cd07ae027867f006e4cdc71940f790c22372033c441003a0c9c026937d074e07bc0f5841118a610742088c6108820074193804d00ce03dc01b9336883b0e9c220801d064e01349be81ef03d610446298441003a0c9c026937d0aa607bc33883a7083a223c21b8498883b110400e80f7011223c498743a7874e12121f2c44101ee022443241ef88220c9c9b940f783de0f9420880f685230124047818b0122330c9ee828a81ef0a44861801d01ee07bc193841d08820134a6a9466883b10746f98b1b005a01e43f987dd28224dca20ece171c4a39048868e1c852307bc42d832703de0a44220801d009a53949be41ef803a03dc01b804f22d21e4a07bc1ef01ee14fc0f780f7083e104400e823d1f56403c21c841d1c7a43742138f428873110400e823d009a466220ec01d047a10747d5441f882203dc0f78441003a08f4026937d1f564044807855308863dea20eccb710f257747bd40f7882203dc0f7967283d719c40f540f7882203dc21c81ef0882007411e804d26fa107420f94790891107e00e841f03de08f420e8441009a02dc220801d009a432c83888308893007420e8441009a1b5c9be8e251c5a32dc1d8887b22e254ac70e441f83de007411e841d01ee10e4220804d26fa0e9ca3c841e874f007411e8441009a0e9a20fc441003a01349be8e251c5a3cf472140f7882207bc00e80f7047a107421c8441003a08f4026947926f903de0f7801d006e03dc2248cad083d112621c8441003a08f402686d70892500c7978f491e5232dc25d850c8893110400e823d009a1b5c7128e431c823874221ccb710f62294332843904f2533c9da85bb0d4903de0f781d90882007411e804d074e110400e804d0dae389407b8cb6884f44347bd441fa186385a20ec6650cba3eba1f2c4112ce50d5e16684bb005e0264235878a864f08f400e42e5847a01320f5d4190fda21e42a68449084a109c0f542918b12458c00e41ef917e00720f5c01d006e50640a69120819742d48c5409f809e1024241906f21a24f5c36a8fed08f6464c06480bd254a38e200ec41f0196007433885f5088210440f781eb05222edc5dc809f29420b946dd8eff06ae08846ae8553064d0d5e5dc8bb72bb10c9e148841f003a10742088bb703d6528422080cb0ce217d404f81ef05ca36ec7ff8dc51aba0eec03a828d098235cc137861312ca257438b863907320f94193896885cb151420f841d082207ac14894a1084e0b940a0807b06ae1fcc00a80430fba56046b98277204a361a172c41f083a10440f58291084a3574a0c814d0fd60d5c83e80150082023c8998d44852307ac21b841f0eca0a4417284ad03dd0a460f58437083e1d9417281ef00ce107403a801d051a032c33885f526320a449878c9b0c7618b2172c1eb0886107c7fa801d083a032c338931904ee20dc20e82e502820d5a172c41f0196010402182e486af07ac2138425003a1074065867126c907ae0f78411083e07ac1ab85390a8a154c2a88dbd1b764df48e98dc486af007420e8411083e07ac0658c3f26ba00ac43c95fd0a5507ae0f781eb06ae12843de84ad830e130446591c72631128620f8ff50a8a07aa1abc52f03de52b402a841d00ea032c2fa8067095a189498c88c309823bfc987829110d217bc64d87130a4907ae00e841d0196107c61f802b03d610741ab801d01964d7443c87ed00f604bc61f802314de19c462e94ad083e04fc5968b1b18f636121abc01d019610749ae88790fda107c5968fdf1b1507be2678357083a104403a841f0b4a07bc29c85451b7a36ec9038d4523b24b2c09c87ef013212820f7c357099e007414680cb0bea11043b0801d083a1fec2d2931904ee163c09c8545083e07bc9038d3e8b4b104420f85a50aa635722d2c41d003a107c3fd931904ee163c0998d568b1f032c370807a899f107c3c8435786ae107c21c879086af007420e84110196107c3388c3f18ba4d74011802b10f2)))) (q (q (ReplayFast.packedGroup 6 0x1e64a94416182c2365a626cd07189924fe337893e9a2b422c6c94d0f84ca5842686d45f1c6e4e4a203c407089d004ea2680730026278a685c4bb0e4611ac04c84d91cea221c47091cf177a36546c783b30a8e1eaa684c02700cd1e1e235878709cd019e23580669a0f194433780809a0b1c7439189849a070104892908a99fb361c20b8d8e99ef16dc4774cf1a27a44045234cef883216dc3b24ced82a611ac8558f8099d70f6488045cf80b6173a673c04d0cb93396026896c99c317948c7437186e21c4a58ccb190e01337e211884899bb108c4324cdba2d224c265ac865082e59a223dc15b265d101e06a90d127ae1b5401e847b0882116465a840699b308ac77045f98e36199c2fc4a1b97f619924d9cc2b14423fe20cec04300c106460c889b3033a286a66bc4230832408266acde719a7105c6e14c499892236a667c423204133262c4915a998f0404965802b197f1fbc8e79460997719ac8cd419d81f2067c0ce4cb9851a1a4c1d5891c991f053c2a4810108d6323a65bc66b0cea37b265ac637086532ce2aa85491bb532c6700844c995f481439194ff184929c641f829a943b1d841158dfe9387272c335885a833b270c538819d143909361268d3c995308a46664ca3a01a10646e94c9d8ade246c64cc53d0a9225e2649c419103d32462ac84c123e2502a647c3b129e111be0b4846f0e722cb2646c58d2781322608081051a3d31f62f28a4698f7179441b4c7787b24a62639c8a92152575a638c1210f2131be6418b9898cb2194211896c98c710643c5473d88ea1cf2610cc21159d318612794e298bf108c75c4c5da22201ea62cc39d0202354262bc41908463eba629d16916193136333887698972b1420b878a9893108c5624c4788322792622cba70cb9310e20c8700988344344304c3f9a8a105c6a64b5b96b628da61bcddd186b105c6de4c2f829a0ec406694190fe61fc48b8881b1cc9077631081dc8703120c1c04c2d820a15248b94c298832108c80b4c218832108c80f4c1f8aaa15244c24c1d80f641ec9224c15828a2c2a609d60308ee36ca608d4ad07de4b84605c4dd086511061f8844107e5302621184191df9301e20c8764980b10646ff4c038846264a5fed1cd05d21b649c94bfb884621825fcc4bb01952fde4f28121103d2fd60f783d9151d2fce2e1844297e34e8480d4bef89ce25725a2cb4500c12fb60af934080cb194488f80648dcb139c3724be38132507c41b4bd982aa2ef25dfc4d10e464ec259ecb3d1b611f4e4f3941113c5104e9b58413103d1f2623587d2833319640cc40b986d202e2083c05b0f9102de9a380b681534dd4054401f820e007a5dec02725b928a60168bfa83d7441c0f5435386a628a22a0c5010a81152eafc854a8b9709942e540f1a1d203c252ec43b257101961468064847313ec11c46a9887a2972351c6a90d4522de17888b6977751fc0444bb7a13a02225dad081011119f633e808895df11cc5774415aa3210524d8c5df1c45116e22d89b0959f2d746f246a38d421a9c3518479159d2ec6a2f8e3722b508165b48de8840308048aa82049753108c50c4ba7884621da5cfd27512612e764988be912d92e5e5f488649727286421189fa9723264c211867e971f11ac2a3871b0fa52e366998b8b882e34aa5c4d3391106221c5c4926c8fb31c8c0aa84d91106221c3ec8b89a39e003c0584b81882e36825bdc00727d91f4e25d84e724ca134a3e8c59708f249a2387c7d10e1e1f4a5bcd12b11052c365bc842316192de66ea8b75882e36ea5b9c423099d2dc65208b0f194215b49f74b6f88d601cc5b782cd0fde473cacf44498892133a5b7c2c92cc12db6164946f00e52dae5a68da096d3105c6e24b678ee220da5b0c7172a612116422881e96bf443441b4b5d882e3702284c02d0a112a1e543886096b7105c3b24b57820a04044984b53820a040469e4b4d882e366252cc43d14b12d16a0887fa968710647d74b3d882e36a230ec1010c392cee9398043067e0fc42ca8457090e015e18185ad00ad2cce05f8ae31955126669184991a6503160628d2b08463902597c4171a652cb62ac8d0a965750445234b2788321c4a58dd10d148d2c6620c867e8b9f173c3704b119a8a361cb168da88dcb561c4b4401d803a1b9228ec01d0a390b2600e82c885b7007416d4a23803a288a05dc01d01752c3e00e8ee484fb007413e484f803a213a54ec01d153928ee00e8a3a96170074a034b07803a41b257bc01d298d2bd600e94b895cb0074a5e4adf803a525a444c01d11112b7600e8ee695b300745dd4ad7803a3392569c01d20852b1600e903e9587007466e4ab9803a2efa55ac01d19cd2ace00e8cd280e700740394aaf803a2fca556c01d1ca12aae00e8bf6955300747274aa7803a32ca551c01d19612a8600e8f0c953f00746094a9b803a33aa54cc01d19c12a5e00e8cae94fb00746224a7b803a30a2534c01d1891299e00e8c2c94cb00746964a4f803a3822523c01d1c3d290600e8e52946f00747584a31803a33da513c01d19b5288600e8c2e9433007481e49fb803a37324f3c01d1ea5279600e900693c700747c649d5803a40da4e5c01d2089270600e8eb2936b00747dc49ab803a3ec24d3c01d18f9266e00e8e48933300748174995803a333a4c9c01d2059261600e903292f300748154977803a) (q (ReplayFast.packedGroup 6 0x15240ba440d80e601d41b8817715ca01ec3f8881b09fe16cc3ec854929be25443b28037146e10342d089328fb301ec3f988a5118116ce08b890b16ae122433244ff80e62b9403a837102ee170c03d87f110361f6408b93ff1216122608188f086e301cc57285b306e219743eb89a703662624955840a86e313fc0398ae500f61fcc3ee84890092229446087f11036152472e8179076200cc8c087eb114e319c95582772b2e03345f1865f168a21241b8913091832a844d687bd0d522182453c07502e615240398ae500f61fc440d81ab0ade12ec52188211df6124c2458a4c89ff01cc57285b311b613fc41b448980e62b9403d87f1103616cc3ec80330912015403d87f11036152472e81790dca23923ecc6650a92230c0bc8e5c8dcb09dc61745b3804a01f43f8881b0b66223c2a48419020a19b6b4f86e08b67009403e87f110364ffc244caa109fe1ef2224c419135a4c6443082770911007e00f804d17210df602087f300bb1f74465882b04f22bd416f80b4803f017400f837d009a5134532437da89a2dca1a5c5df0e26291c25d83e9087a02d4401433989760fa421e956a81f7438c59340b584f219648ae91710fba423414d90990b1231fa033d44d1551007e033805d009a063c00f833913f6197446d893117d225b40c38f810fde473c3f5907d0fe645c45f485df02a619648b0802b22fe11ac25d809926fe416c89580b1016a0e3486780fb11ca060413b881105360a748918d10867333dc19c85b712a10ce66778157235a1fbc8e7865909ce4c6413b90bd146d055e01285b31381007e026801f0cba236c0ad8157106e27ec16f8141055f196413c8ab700f60ea43f987eb22ba50dcac28fda803f007c20c878b136a2b4c98c8277055d007e5d3802502b6055c16f84bb02822f8400f87f30fd61fc43fa915d0fba41f485483390696177c8958fdb24de21d440f87170d4a58341e98b228697279422989e2867300441f489e528fa207a00fd4ad004a056c0ab82df02822f843f9915d22e24c6413b834b0cb242347ed90bb053a162438b8223075250f419c801e8697077485e8a1882af01340ab85a50cba236c0a08b6682af055c29f8ad3235a10643c587f30fba4c6413b93a70f210abe1d590bd1589055e012815b00ea055c31281970bbe46b451487f3191645743ee83d304de20c49d3934506620df438b84bb028217f447a86290ec5055e0ad804d0d260b6c12381dd02822892033c05d00ce055a0dbc1cb1181055e53b844880cf013462490c300ce189401684bb028220c42f3807d0fe61fd43ee8453204a53d43704067809a019c2d2866d106d019e8d687f30fba108c5a2405d809a06dc02e80670cfe055c4cd82af1885055e039804d0cfe46b43f987dd119626acac3882a825704fc0958127069605e47ea80cc80cf01cc0338157136a2ab456982af01a2195e9b5879082af01cc033804d02ae195c2868ce711de065c081846b004e177c15784bb0dc210f43ec465780e6195c39184d1115242a4372893108d60554b0946e580e6134445391cf114642d4372465793820264a0f89e282af438c55490e30a1a01cc26888a32292291a033c073009a019c46d8ad3235a1fac83e87f30fba055c68d87908593177c39186591299019e039815700ce339c012807d0fd64524418406780e6013403389fb0bbe19648c3406780e646b43f9915d09a213fc4f1405d80e6013458c805d16560b2446d853f15a6254432b80669657542c4cd42c980e60b243128ce711de065c014806782aa1c8c03342c9809a542c0398aa90a8a299449484d1020611ac45391cf16d90176039804d00ea288c164805d165614fc5b7895080bb288c4d5867f0aa2252400e807d0452040c3f987ef10521f948e7805d00c52cae03a82c9144601cc03e87f322ba2cac268862516de23ba595ca2300ea27045b789e6963301cc58c90e315521514556899b0a1a134445190b516552c66039804d1632236c46591ad02ae1fac20c878b263209dc5f1d5b30f212c660268b19133226ac33f85510cb208a485f827708324c643804b19809a2c644fd85a50cba196401693c496332c64312804b10612c660ab802500fa1fcc8ae84d113ce1dc44f141b7a18606da44cc7f921364a6c05844ff84f2507c00195bc86e3161c8a541b7809a312403984ff036e15442a2862521c6153404c941f0aa506de0db804d163206dc039804d06e2226432e8be3126122660398c932cbe20cc8e784e7180d0dc60db804d21c60dc20dbc073036e15442a2862521c615340798898836f01cc0db899b273a438c4bc89492c5a20aa0dbc073009a06dc532939d21c63394498962d113106de02a80731aaa355c6ac939d2d5200f40db93189ab30734014850d125208a4a0882cd2905355e871850d221a133a0dbcbe7036d35566aa889980aa4e74ac688051186103c4b4843f0a6205e444c4d55a1c6291a359c055273a4c6446186b30a3e3e8a27fc07309fe355402686250b4a09e401295bc9aab012c03944ff809a211402a804d106e20c43fd865f09fd104620882009a8f196426894d72a6934ee23883f0935324d41ba89a89a5b03fc1dd91729a4737a46d08ac71ba931366268080856b0ad470a4d21a6d6291a68ec33313c5346eb07936a9a3320dc13e85e5107622b42ff47998b1205142f288a10bfe) (ReplayFast.packedGroup 6 0x11ac08080e3136a12ec04c94e304223f8c4418027117244ac32e809f0dc1038e44784ff0a19032e1f49284816f02dc290888f0a92143416484bb026e5a6477840b5803e02dc0aa80cb01c607742a48037016a439c865829106ea1a4c032856f045a020205ac0cb01c607742a480b5155a05d44a840b582aa032c07181dd044a04dc2a48319020211ac01b85490976538c9b088872be202d218cc137063224a2112c549138205d455441dd917e2a1a071c0cb03ba152407188db12a211ac33984e681c702dc0aa80cb03ba2e4c32c8137022e2d5c3cf803d044a098c07142258d26277a0eec155016e032c5508adb0cca045c0ee87bd007a23c432c84bb09ce1ffc3fb915d0fba41f4895876721164264a0889ad11ca16240e5858f00aa085401082631099077647886650206293c0a9969a8197055405b81dd044a14840658aad0f220534569807b0fe242a43f9915d0a92538c23283390a7e0eac664908a867300b4b2194f6819705540ee80b7044a14842a48033068a04dc19c837101960b7c05ac549026e032c25d8a4704f22abc55586590bbe0d2c05a938d281e222c44a918b08fa167c1fe84d729c642d443894372b6e18c438c947d071e074407b40cb8976291c32c85df0a8a032ca084371806601ec3f987f122ba42a484685892312538a19cc1370a922b5c54c8aa913c62174a0c84bb04f21fcc3f587f11de21f74a1b90a908ce11a484c833729760744921431989764d3477887f308ca4574b21908c844b05540ee80b715422b6c2908a4f0f7a05042908a4f00661dc42c782df081a01ea0eec0b70a420772071c54901c627ec41b85a50bbe19645fc941081c7038c1128c050cb20654649422593ce279419c89e281c704142a483710cb2107453e8a690aa612ec2058279102e20fc440941708463e9c07181a305360eb40bd822510a24f5c384938d118a1194390847d063212d220ec6590452102c40b883f0af2068a205d205227a538c35b908c86e3279c4f19411106a42a4a4741dd82aa010405b81dd0a9204dc1b882df08162aa45568a65148e0d2c08280b511862074946440b8a92102c46d810518ba05e44618c628817102c4fd88372832103605a87f28817152408292f30fe61fc440d8419034605e446189e5016a207a1b8c13706e2236c556810508150dc609b81550a920dc45548a650a8a19640828229164e230c98c817904ee068caa6829a86e304dc0aa854906e2102c4fd85a52cc212ec62e87eb02f244ac46190ce8817152497987ef0fe21f9440d8419034605e4461808f1bfe011465443718a9204142d2802d06cf12a455241dd95422b6c3328659008207740b287bd27fa06542c741dd8cb2199452791ad0fe607742c782df016a1ef20eec229217e106413b9319135905560aa81dd06ce170c3eb436782aa223c0ee88ef029211ac2a4865d09760d9a0eec155134e223c0d989b5016e1cac286814d01d6189401682c91062179c03e87eb03ba22e420594550dc10b26447850d029a152432e810525e61fc440d84190cd9055605b815506e20b246808bf285930b240aa80b7022e2d5c3cf826921860b6c12389c486e305541b885c318960dc40aa85c30592430c0a68a23081a01f43f987dd082e2d12206c81f0ee237fa1b8c2c9029a01d40aa816f0b650b2605b82c91a02293a164c15511e23e043f987eb114a41f43b382c90b862302164c6650832230c4d64155816e1cac0aa8aad095a133c0758b1b0a8905560aa81ef8a923dd4a0c87f1215252220aac0b7154228840aa80eb0b1e21840f7840b135a29643de41ef944230ac0eed2ab131105563958a4f1442199407584490b1d02de16481550a1a02dc44789b5032e177c03985492929055605b82c900e607740aa854928ea2aa4556892909a20f640f7415595422b6c478846b02aa12ec5df41dd816e0b24039804106e215241d8840d03ba15fc35190e721961a4c05c86e5083a2d62372d107009215dc2b7912f253e062404787830ef2146c4f987ca83bb01cc16480b706e2152420680730dca0ec40a785490f061a4c0ee88db15a62b141188caf075630e20eec073029e15240ee8b930e46384c48393008dcb152403986e518e22b4a372c5490dca205c9ff89fb1a8e20da372c14f213632bc3e9441d83ba0eac569440d95522ab426888a9215255921b8c073081a228c55091490f7902de16483710a1a223c4da8073083a02dc86e88b910622ac4312441d988a0dc616483710fb21b94a83841c8b5725442a68765146e29644b4441d80e60ec40a78549155a05dc494846b0202226c7b085c30b56133c389865f0b42107244dc9bb128228fa20eca5f148a107452947d980e60dc41d8854905921b9401987d9155a133c523910d113615123ecd0cb016e439c2b780b913191b96624807306e21b9441b88690cbe534a372c07327fe108c40b909b21862d121b8c2c9149e01cc50d8aa1016e25c43de843f27590b260398ae506e21b94164888f032e23bc2a4872319d90b2603982c90a920ec403d87f30fe2457440d94db12a213444e042c9954223c41648ada8dcb01cc372888f032e01042a4807b28021fc42c490a91e211b96039807b0fe61fc48ae881b081a15249ff93d902f21f6401980490a921b9463347d993f6134446d440d9542134456d437186e2103444788ef09ff))) (q (ReplayFast.packedGroup 6 0xdc635c85f315950d2ea268c5086731c6c45a4237864e21bc11b43279106228c42f8f5d166d0c6633194d0844b177c11240d981ae036405095d0862708ac43042c98e0a5882157c07b20f63f6a147c0411a76369a11bc4b91ff5089632a8858843b0c9c7f7404d809a236a0eec6590ca636820c9c9430572314204bcc1f10f9011e26883d92391007e83b83d909a1000600f8001047a2e42009d68513c9000600f8001012e004c0c78a848027007c000809701de454c11e8155289a27dc0398b0700261c8c25d804708d6026426c8883110e41f48e793b917b220da023c9510eca4c544b4401393f627044f289e7008e004a04bc0ef22a65a2c03990e302aa1524b428bf680bb2b4c4f189e709760ccc931965e8003007c000805d02ea025c0aa80fb08321e2c0d289e482eb293c55481a51559025e02a801f00ba08f404b81750a9205340bf8b5703264bca0bac01f0002025c478823d0cca15840ba409780aa017404b8549029a05fc979810503271fc440d9675034505fe11e89fb034a236a04bc05d00022a8456d8041028212ec0ba87f30fd61fc48ae87dd215249bc43e817f00e6230c1e8907d0976010456d85df047a1994012805502f23bb47cc81270662025c00680210f7a4a74314917f0e2e2324365417f8bbe1c8c4bf4175847a19940128be081db08f4242405d80ba03b407d8cef025b5a1438940fb847a05fa076c00100ba37ec11e80ed149e24a45328c890a9211ac013821081db08f4076893109fe1992076c0fb0b6e23c202ec001051a0c4411e805d025a293c2568a650a9204dc08296850e26064c4c384010a2203b43a38b0f1942295c0648a0281db03b4523412d800208f4096815502ea05feb4290ce82eb152497987f1215231820aad685135904b6000805d051a0c4411e94ad025a199425d898708ca2082096c00100ba52b4146831117f6152497987f12152538c232898681f71524082957b18b90176000823d00ba10e2076c07302e6334451e405d847a050402e866511b625b40be9685087e433c41b85e706263bb403987eb0b961694075c02d17c1017658b80e3083201744d640e3ad0a59a205bc105193902d62a4923480bb4bcc8878fba8003000411e805d1252299451d84bb0132139c3fb907d024e05e44618b2680bb08f402e939d090901760a0823d016a05e4461835f108a017449888db12da433c23585e70195017663184bb00ba2fbcb34880108a50176012841900ba1d9205ac0b51262236c41b896d2672179c21f9646816b12ec05a80e3016e17244a840e3897625744af8bee816f179c21f80252cc502d64c88968813f24c41d3883680bb11ac0818b888003017404f8041051a0c4411e80b5000203ec532400182b60f3c053818f051a0c4411e80012212061c0c492e7116e480c1408563061228c44338ab51572195438d85df004a2cc2000c35f0002318c46d4001897602dc4fd8141106e25b486785df0a6211fc1f491bb08a61d8c4358891107200140008403184e141a05bc141188e009425d80b72cd220141f48762816f311c2ef8025051a14c420c8c93152e2a9c3b1807d154a004447b88f911ea1fcc3f584690ada095c41487dd1de63bb43be8dff04a20ef40bf828f03bd02d61c182371185027e039823d0a3a027c884939d04ee02d45548aad0e26291c21e936a816b01cc05a802511b620dc98a90ce816b038cade89e3103e177c21e8412813f01cc04f8aa9155a25dc21f8d20813f01cc11e809f11b620dc05a896c813f009404f835f016e195c56940b78626324a04fc8c3263205e413b80b7013e038eade8790816f56f4402409f887e0c4c4f185df2cc5017602087d100ba027c02e815b079e01041468311095a02dc8848187116e480c1408454816f2ab412f873312ee19a472f8b70813f027c0ad83cf051a0c448848187273a062495588b7240609dc140943b0612343c4338879296e1b5c29584b707d210f4ab4409f84be056c1e7828d06221ccc334916d0ada582c99983830dea03b40a08abf149a25cc23f86a480bb01cc11e851d00ba299404f8977273a2c9a04fca4706662ab411e8a65087e14c459384bb00aa230c98c86b302f210cc0948ed1100e103c448957480bb01cc11e805d11b62ae441b804b0b4a096c6d7405d80e60a341888025013e442413b95bd25d2006c8848281116e06240c38041051a0c4443c821d19d20f540e385630f8e21cc44687f52186017204fc0250a3a01cc04f807d23ee1faa05ac43f0625027e3c88805087e324c43c88c30d6605e421985dd0bda17ac776914b0fd644c402eca472cca154a00fc01f013e01745c881fd084d017643d805d1292040405b80b5135621ec4cd894913324b2c3f791cf11963054015816f013202bc16582af105502d605b80b5006e038a05bc0b500ba170c21340b590f601744a48101022e1e7a02ec9ab10f6266c05a8033016e26649a687f300ba038e4cd887b135626649a687f110361fcc8b888cb0cb204cc039812d04ee038c72e817918cd038e1d8804918ce05e48bc81a0816f21ec4cd813313562acc46580e3016e01ca071c9930cbe534c41540b590f6266c09989ab119619fc08280b501c626641be934c81c7266c4d58ab3016f03ac2a88771105502d603981730762242c708892a813f007c0aa80b5111e065c2a480b711de) (q (ReplayFast.packedGroup 6 0x764a2790570aae0cec9a58c668167513c23a80b282bf4c3c97240b3847a0d140ec944f20ae09ac13e815f0336052c2328049006e441c21e89a711de20c497082cd020228cc0598589083e1ffa21ec46d08e602241a281d920ae09ac13e802d0296119403e843d0fe61fbc5198829239e162497f87930b55066e1a2818f1382066c0cb415f8296057a13ec345031e24a4286819b859a18741d8894115a1057ea278465005a01f43f9915d10521f74417802d0336057c4b44255889227ec41b81cd0bca09f409a825510661f748e787f32cc2299486b8b572ca224c2224c08911b62ae456c8135089219741d8883729b25044627896d0fba0b3426087f3126210cc27a966114c911261a2883704fa33442248a6504c2256a224c08911b6597c3ee87f3026a598221ec08923ae219c43c89a70ee212b2218c14b029e266a0e5d59d00421afc0e595250b25077e1668147005e08a407f84310166077c3ab800b0fce018a218c0ff104e20a43ab87e92c66002466643518a6e4a4c0be8350884f179454784bb26bd05662fa8d0682571f7485a87f3107a056403e400fa0fa12f4ac5800f02551076115865f053d104e29e83f487bf10fc33183de82a7054c5854401982a052449443a3809208f41d18cc300d90ff61fe89db160212ac57943fd87fa276424f8af887fb124c24889e0878b1cfc9d4439f95c647048de43938cf2022415f8a190cde21da15fc6750cce065a14ec29d149e04e4478429d826604c44944283847a1f5a131c7bd135a21842c78a591541078e4579292839319ac141418388d608420afc5e5039a078a05ad2f30fe2206c05a40d981b20ef44fd415b8b4a21a416d92d881b3036433f829d02b62e74532415b92da12e401e90cb21ce056c039815f04c6199441b834115be1794867880f07d210ec43a415ba1ce04bc4b684b90e46056c26c84652726162468c415ba1ce04bc44588830fba41f468d883681b30a744b6867f0002022429889fb01b2299487184010cc9036633f829d00020afc04489fb12da14c402084b9118605e406c86650ade05340ad8c5d00f63bc424987eb0fe221bc40d90a90a16069c26b8fa50eb20ea438b86710d061f3a0adc14d02f201d402a808910422f9c4b08c5d08ca56bc83c827081b305e402a808913f62ae456c8183030a050498c915f088a20dc13b80d9073e01ca06cc10f0082056c1e280d903922ddc20442bfa19e25b4298843b011227ec1f484b9106e4a9c4488a5d02f24aa44518c3b0cba341c68140f780fa10ec23f853109721fac3f8886f28aa42a452e85070bc2178c80d8fa509ae0e4c07b875e853b000433f808913f60afc498846b053a100c32e83fd0ce21c6c2a3866f011227ec873812f106e103667584da88074b3454243fd8ed20afc14e808915722b6487381890806230c1fe85630a52542a1fec67f126211ac332854916ae1994498867f07fa05c2201c67f126211ac0c3866502e215245ab83fda806084401785a4853b19fc4988a6507fa0a7433843fd811227ec185c71b0a8e33b214ec93114ca00ac33f815308d602244fd8ab915b23e043f987eb0fde1f7483e91cf053a09dc41b929d001a44dc05886650ece03e4ac4429da2120a7216cc44505b10afe55c8ad90cfe01041fe8403081a0c8415f42d9850a4c2476d858121990afe3328549088a062425d8a65028202244fd8ab90c7e2b649a688210fe61fac232846708d21f7416c827724b620dc1859437253a00340e781d127a205ec15f42d9812602440bc92550036317416c92ba881b20dc04489fb00e62ae456c83210cca102e2a48120864311140c3856326420c82201c67f21c619942a4808913f6100641b81210a4201ca1fec08913f619fc338854707fa299487186652bae222c8ae88370bca0484039968b1fe219721fec67f0ce2151c04489fb106e1c6ca5d888b22ba4404333886887b3203440587dd0fe21af499643bd811200021d5c1370262252214ec16f1bf616ca128ca0f0efe28320fac9f5094e12a450641b7836e00440fa89ab190246aa0fac23d0021048e6ed867f196614ec6b085271ba50046586867f036e3674008947f1bad00460db8d9d1b16179c98c8277053a374c21f81f5116222943f6909b274e55444fb8d2f04a2094c002801100fa048c401429d8ffa19fa0fac1b71b3a19fc98c8277044a4e6c6ed41b7836e18840008049051a188490d8be705160c148d541b7836e197c6ea41b79baa07d40db805516e907d6226867e836f19fc0db8dd7051a024413b81f5103a22946ea86330c8636ea0fac1f51a5e023c0bc852f053a3524871852121be35848f68dac853b07d4697808f21ce05e4297812f03624fdc6b041f583ea35dc98687f30fba516210ac1011f4d07d60db8dd703ea1fcc8ae9457211907d66ea8d8b137242d44519457248906de0db8d8b04f20a7441f909b28221c520dbcd8b0cfe0eac6d6851904ca07d46b08dd51b6e376c146862104f2256410a83bd1162426c0db9098877b09e42f386a910b236ec9ce8dd283eb19fc1d58dad04ca07642fa8621076e0eec6ed86870e82187c58f8d8b1baa175413c8ad5159a07d470385c715110eae33f83b30762376c6db8d6086370c6c219437d91de27dc2a6431b88620df429242e1a7b60b8418d82ba874f1ad4264837d249214921bec4c92251) (ReplayFast.packedGroup 6 0x100499c888b22ba183a050c0891552033c523804f125204042569107289e3bfc4cd8549289e1194a7182111116220c00287dd20fa4a74943905a809f033ca278465009208f40378073031e03ec08880890a4211d42388479095a1434554899b0a92013c52394e3111645743ee80f929c2133c019c5e50066460433582412202162405040f9a89e11d42b780f90885013e07d80cf00de01cc0c7811101121484a27847513361524238823d0a8a291c13781470ade25dc02792830e25051e0e68089019e01bc039852115521794a27847508f20124019918108e212b4900899b047a143423294e3111645743ee8ff1253a290413b92410ca2422c2c684ce82230444a2740fb81f6033ca2784750002033ca27847108ea012401991810a923264559814702d707e478f83f2828f02244cc823d135615440168993039220aa088c475000103ee067944f08ca11d408880fa81431c5c0e580a12a1e116a088cab309764e5a07dc0cf031e01240199181022103e6a27847908e202240198049047a41bc9c6804f080a121c6d58a3501ea48cc37c809503ce18f432285d90101033e06c80f900de01cc9a18a6522d224c403b87eb20fa2b7c037807301b203e49a18a65019e27ec0bf9169126201dc3f8881b0fe645745ab8ab915b23ffc77f867107de1e6441b40f98cba05ac33883bb019e27ec07d8a6501b201bc03981470aaa01ec3f987f122e2206c88e8fa7034e09dc07c8b5702f202340b48475008251da0b5c18f01b2051c473816b22d22d5a0b5c06f00e603643a180fb14ca242c03d81690fd61fbc498907d239e00ac56f94610982156c8a0414781f6299406c814519b503ee06780d900de01cca0a85db0909033e06c806f00e61d2c07d80cf282a05ac3958269166a13dc18a837f098a0d0a067c0fb019e19745328133106e022446d87712262169207dc06f00e60364067865d0112236c55c8ad901f620dc434910d0b4a4b84ae541198daa16a207dc6d515722b642d480d8819f2ae4037807301b202240c780fb00aa097c3a58ad922d23034219886925c213c4067867116ae045c37689e11186308ca93840e819f036403780730e96097c56c8ab9181a02240c7843325c213c42978837019e16948b4893111b61a249cc8b57022e25b456f89df087e2034b1487dd0c4e48ea067c06f00e6097c06c874b15722b6489892e12a8d01be06680cf00de169406c8ab915b25762067c06f019a169402180d919362ae456c8345019e27dc0bf91312b76482c2cc825b0821033e06680d900de169455c8ad90cba033c89886bb25c2482c532930f1262052c209896c819f033432e83b111b601bc2d2804301b2326c55c8ad913f6196406783f70b1216542238119107e44f430087170e3a13c4338855b0dc5046632e88db2aaa20da067c0cd0cba236c4fd83b101b2119423a8b571262051c41b80cf107e5552067c2790bbe426c9d98898819b01bc1a2944f047a033406794c5006a05dc0cf83b1045a11d412a84430296046413681d507ea2d6a0eac46d08ea14bc2aa86e3261e0e9c13885f31e3e0754100426d83fa105c4244119a89e063c23a823d04da0c1c17a91c112060464138810113ad09b6a6295d884ab01240f58792845b430c06741fda95a1b5a0cfc177047a1434a27846508ea23bc0158101197e251a0bbc035047a513c0c790d721ce437427584ef03fa067c0bb8282833f439c27594c52a1a1a720bbc23d031e1a4c148808100ca155411640cf809208f41a286250aa6033c86b854d026a432c199809904da022429f82790bce59d4a8d40cf847a18942a983b10a7214aca278545029611d42a68a2307ea104c03e852f0c5a1fcca8695b922e214fcaaa89e6819b01bc06780cd0aa2513c23281770a8a50643f890a900021524044907713cd05de11e83bd0afd033606780330092513c23c8471019a439c86580c10192123a066c3bd289e11942188177019a266c52384cf15521c8c33585490819033602483bd02ee0ec42188001289e067c5598993133219ac03d8cc5019a1fcc3f8822304ee45743ee881b012a05e4a648c99105619ac8c085e5048244042c4871708b6072a0cfd4190fe242a4a278465033715249774177847a26ac418840b032d033e1a2818f019e10c40bb823d068a0ef446640cf868a02e60c79474816701f4a0c802b129101be1a2818f03b202cc06c8001289e08f4024808900de047c82b886304da2f9c865833d086205dc162406f80de07640008089047a0d1405c82750862513c0279447031e15bc64c8a2f15f6032424e89dc817308f42bf406f831e0004044823d03b20d14037857f28e901be000818f033615dc3b48089006e012411e944f03b20d1413a819f00de1b443df88630962047c2f8864702e6292c1a480c3004101be04481d9047a0d1413a8049031e00dca2780b908f205cc1a980cf23b601ba0cfc04929c200dc11e8345033d066e000804929c2063c01b823d068a066c0cfc3dd23be44fa0cdc18f00020224883823d289e07641a2819f0da2218c25886ab023e0a1c54e827502e628bc516819b0691067e0c78089047a513c0ec80b90afe0d140c78a9d03b209d40b98353145a28bc0cdc0cf033e26da05cc23d289e07641a2905728ea05dc13a83528167063c12a944f047a02cc86b90e7006213bc04280b9068a))))) (q (q (q (ReplayFast.packedGroup 6 0xc8656191b510921624826832110b50f5e64b8526875f1794ad4422190a6157449e84c125d2014402a818723f2449c3538221222a13c21cfc86307f61d520abc15715510de6571837900e50ca64c289050b6e2902134c71b04d10bf651d813902822522068caa307d2338c18891eb289a26540398b0701a2557a147c77d07260d5454441e38846216a0f0c5e5065105de11480ff004e0514b3087f30fde20a43f291cf00c605dc005846528a2078201dc03b13ee1182098c671009e0b9443e4057809e17d422683a3176a013c34380cd00ae332c0cf818f05fa4aac0628b6b097614bc027868701aa04c49b083bb17be0a3c6a94131897614bc86180d50ca20e7c9b08bad051e34f202bc18f0ae245a4098804f03c6015c02743a3809e063c6f2844d05fa2d721cfc133005a4a2403e437f90ba364217ec05511864e345f380f50e050b9ea4a842d0e110b564d28a84826304c409790e6826304cc0988d1e80af015c0758267032230fa0f1cbb51b3e37840758267019a34c409980cd1a62430c6bc87711b1906460be81e2831b11fc0808d4480af2ed40758267019a0154a0790c3271a015c8b4844f01aa1a2c343818d18220fbc239846d00fe43dc24384c50a3e139427182f31fe602541738191287a1904b0d8d2880af2ed4a56938d05aa10cc22785eb0bda0354301894507de115c02b42d5976a4e34a0780eb08ba06341f783f30082015e2438f6100ad06362c88e0700ae16b447282fd0319047e08f82d486a7377459c8dd481d703ac6db8527067b37741c38c34862b00ac13c95bc81d7420492383871b6e03ac18a819f167a0cf4228852f040a12e438f95231116220c43f886f19aa10fc3ad850708fe1e9c6df433d8d16194410285310e3e548c445887f067a36946f383b30f550cf63ad87a916d50aee97684f081d703ac15d947f2102369215dc62101d613ec6db870d070e0aec27d830d08fe2e0431088b704be1a2c2d88afd1606188c57f42bb870e188427d8db70e1a37146cc833d0eb622dc12f83cf0d160aec6df824906561bb4592433d8c4213ec59d8bb11b7e37146cc865b0dda1d6c3458b9a81d70a3484080eb06a6067c25c8db7062a10cc0a085dd0c860dfc21f83a3073e44c423280cb067a36fa065c14101950e8eb3087710fd647546c3439f9b0235cc1eb8d6c86ff05046e183e90876475494287eb08ca59843d843538ace3252075d081062a13ec6db870d096e0e1c186833d1bce37a46df843f0eb611fc29d850716fa22442b387ed218606dc0758060867b42041c38db719a6105c6e290c31ae60f7c6c34315819a0b3e699838717150b162f28c731fe10a468fe9291036247a2141c53b112509f60c594b084eb148401c89a526c509b63be871b0cce1bb43798c6e84d3460c88042679aca105c6ae83870cc9072e3ba818b0395098e8d8850684b712e4895832684ab03fc8b9422d99ca08f44b642018d0a0ae20f5c43b26d5077e199842682cf5764220412580aa010c3c9406f80de1992067c05b022d03360928089000243a48a9819321ce4f5c27284eb019a1aec4d38a2110f2469450f8a26819b064c09280890002439c0b393d708e611b423280cd0ca2454c0f5806f019e080411681de8403079c47741eb824a022400090e702ce4f5c06680d521d2064c55088f10b1e1ef451092e12c5a4c3c4b840cd824a022400090e922a6064c0f582670402016c06688bf04c508060c9812501120004873816703d6099c9eb847308da139423290e922a6080403f825504c601bc067825b03bf077c4da42638112098c447425ba2a60494044800121ce059c9eb81eb04ce064c874820109ca01fc12a847308da119411680ce84ab02242d588ee845b01bc0ef867b1061080629c8a9f15b230ac54d867b17d507ae092808900024f5c239846d21ce13bc0b390e922a6064c1a2861f0c3616442cc91cd2a8207ac1cf407fa95a01fa092d0d1024a432a0c9c03d195a064a0f5c311153614e4561910d17d5064e03981eb032632ac343844e83d700f48e1921b176a0e8a0c9d0cb20e207ac03990dd007a454c08482470efa020c2289135032634342f483a50eed07ae03990dd007a454c08482470efa020c95585271a1a0f8c2d784512892064c0b887d10ea202fc28b8be50a3614b20f3c54d12d206544a841d58ba202420e5c3a50125069e02a82ce833f06dc6ec417fa4622a0a0bbc02f045203fc95b921881f300f41f9870927ae16243288465245203e20afd4e3110a3eea0a3cb8517321c149c141118cfa4bf207dd45f2882494a07cc8ab09a5033e027852b0a9a14e48eb83af261e18b2059ce7f2935028663b95de809f033c02780a101f2513c232811101f6513c23280b31da62522059c18f00ea0a74a278465020200ac65f80b28223331c48140fb811207ac883944f1dfe063c03a829d289e119403d87eb0fde21bc8e786610eca48544ae40f9819e063c0508075009e0a7407d810101f103ee01b80490f262d6a07cc02b289e119465f807c814301bc03980a100024f84067944f0142000401b8bab095a03e455492e102be110a07cc0cf006e0284000804f0bea593412a87128143033c0508037009208f42229094814301bc0399403019e022402789291552291c05089770a7a03e40f58a010e2503e64bb823d0a1a0564494818f1336) (q (ReplayFast.packedGroup 6 0xb409d80f903b22ed40cf8de71bde296c0a0807d0fe645c40758fd104cd04ee07c81d9000a04ec1338bb502c2007c0be8d371bce296c016897b1bde3f4441f87ed026601f20bec0f912f6058400f813b04ce05f4016813300fa04863b887f322e204841dd8d9482fb05f40b0801f000a34e40fa860703d507d6002806f1a5205840ec82b5174605f406a8247003e04ec13381f50c06304c6448117138907d60028d3903d74c3c69881bb87be34920bec44f01f104260ec824702122a220b0d47f01f104ee07580f9800a03645329169126204e4027826700de01cc06c808911b621a456c8ab901f2097c5af801e81f30344116874b02c602246068c6b09ee04c436d945f07c901be07c883701f201bc068822d0112236c06c91692c5a24c2090c41d1b1d03e6a3f80eb00ad03cea3f801e80af113c02b826681e30344073c13704cd00ee38290a480731a7ca2381f4803f19743218b6a800b001401d8039003e03346d14039807603344fd401f81ce26944fb801f032642845dd868b04c24a441488345033e512434d82e1002a334401c83e1011d007e4fb89a501ce00ec0028dd71afa353c6c893432bea2c540e6801f1bda04ec13382cd076a0ccc190835b085a4d52073c4cd01b227dc4d2803b000a033418890cb21ce35f45ea8d4f04ba039c00f8bfd059a0e1c0788deb0d0a30ec2018451067606c42b881170a820f1c3c640f18076033400290cb04ba007c6c893151b8100ee1d280d901f2269454283a501e6067c00280d9219603e412e801f0e4626944fb803d010604bc06880f1007612ec0908d7f06ae3542090c5df0ca617f4451912b1ae62c446de40f9874a03cc0cf803d01b2020c09780051b4a177c0908d9f09720584133834b0e4603e20b0c3a501e6067c00281211b3e369421f85df007a020c097817d1dda220c5aa90c0824303cc0028da5074a067c06c84bb0242220c89583871b3104860688267074a03cc0cf80050a925594a71801f08d614846a040f3874a036400280f30ca21a1434086431b3236746c18c8b0bca1c6c2fe88a3115251548548d9f01a2575c13340f3874a113c06c4047859251aa01cc08709da2b8a00fc43518a100160668005003e43a406c401f800a034419490e3003e48bc01c8d4f1afa10dc6ef8ded2a22365c6eb8531194a04bc6c8846b23ee1c7cb474039800a007c917803902c2365ca018cd10ea6011c6ed81231b1636b4199871d07662d440dd8b4e808f00e40028161003e48bca018d97025e438c068838b080e00ec65b8047220222a485481df0439011e69f8d0b1b0900ee6df8ddd087614ca01cc005051a542a00fc005051a542c00290e301a254440b08d970076067c09784bb003e00e46da8d431fde36a45bc9338807312ec01c8de11b2607ac6e14039977e196423581df1a7d007e6a78ca51b2203cc6f5400584ce0e8c133804f0652001429083710072007c2a484bb0422086c1468047058a0c3c2308b3c808f12ec09080471b25086e6be8d71008e35fa108c26706e20014290801f0746099c25d85490e2208441c584d7111621fc16281211b2a19bcaa4821b0dda14ca162cd85058a32aa108c2671efa013a00fc267009e0a340cf8dad076233446c583331efa36b46eb83e30ea6376c38e8b4e800b0dc4002801f02e2365a00fc371000a0f5c133804f065235f46bb8d3d1ae21524235801f1afe325c658400587ae0dc4133804f0652500c6bb8d3d16a615242358d6d04220264a7180051fc6222c6bc87dd192e42646bf43d786e2099c19483d7280635f46bb8d3d1b020524235866f0e364a64445915d220235b21ebc37128e90ca619483a5a1d20dc67538267089a013a194c3290a4203340ec82aa865303340ec828d28e50b9e391814f05cd0c8609d8333257e30f2163c279058d0bde25d8786830303840c042c7abba29c2110c4c106360e9c1b88220851f13048d287b508ae45ea110d1f919220bfc3ba41879db21a62068d1e101a1055e78f826f051d03460c3815701a20884260885308661c2c3ba82ff28e2005402a912707e1061e06882c70001055e0ab8311051a0bdc1904157830e158c9ce81892212055c3b683a523f5055e2b181872ade4dc49d5910901a20ca40ab828a86b348c453f4329a5d200549ce93a507e10c86884818726e20344145422181a200020abc563030e4bec0688b95000103460c392e9002a015402883f1224e0f7406881570442033487192e9002a0154966950b07e210848af8f6100a2449c8848187064227f41ac91570c221b5436c922c81a3055c1eb80cd25d201540688bea8643055c87381b903764ba40668015259a542c1f8822121c61084042915f1a1a0fcc0fd81f3065d055e11092e900aa4b348f2832107f6149c06c80891886055c0cb850d19160c2c477415782ae0ca44948b8f14810ca617e802506521004649428f86aa0b6c123828f1512270c64543fba5d2014402a81870b450c861eb8321086617bca5b91e5044207e49748055002a0fea200c66f075d0fee06c83f122960fd6551841b15850c8611092e900aa4b348f280d90b9e479411080d90112131c0fc8321155212b45d591b5099e162478f82310cd61514014935b148d0c868f2822101b24ba402a8c4323ca4ba402a8497011228648f2822101b200945f087f322ba0c821eec56325ad) (ReplayFast.packedGroup 6 0x345204dc0d104ce013c6a88c5900564b2c0a287ef0fe2473c40d8fa71bde02647e5913708ca067c3a19252801703441338057001604cc60e858901364824934819f08ca3b4a04dc0d104ce015c32c800b026601ec3f99171045e1fc485487ef239e229460e858b055e1b0c2c4871701420d14027809b033e494c232866100ae29b469f8d3d024a1aa46a2409b81a2099c02b8a6d0bbe1c6425d809b10422f0c69e409b805605342a4913708d6040426a82c1013647cc21282d10dba0f02005c0d104ce04845e58bc700ae19642ef80d104ce13ec2fe85fb0d8604cc03d87f30fd61fc445287dd20fa363c55b82c70ee24c7484c8337066a0eec1db800b001a07440e7823301ee20b444e87e110a2083c25f848102f6027407240a181a2099c02b804f01425124328930f0bba04341d8814b198a01ec3f9915d22e217ec2e98de72aaa363a086c0a101a2099c027930f0bba512432880571b6236d45368d71021a048645687f52699043602b80e7a8ae17ea050c0d104ce015c0cf95f328321fcc8ae9171014236c46da8c1d0b1249cc33b40a180ae034413384d10762379c335839b0ba655b202bc0111b2200440688267009e015c05086811bd61df46f286510096368c0028d3517a62f3c27d827901ce503c2cf813328460a6c11380f711621fb484d8b2900f903de55b83ad076e09e42f394cf0c62109403d87f30fd61f7483e943721320e3c00688dd024e05ec17540e780223082050c01100ae012c3488c2100e344eca07938d265218dc03888e4813f0bcc17f830319fe521202bc01101a2099c02794491bae001469a80571bd6012c6d1844b0abe0dfc6f6405780222f545e8804b1b460344133804f000a37940fc8c21192e4e3465b8ded0f1e0e043768980809700440258de50022012c4fd8417070e3702025c04b01b20e1c02580d900ae44140cf40578142027c02b80e7024204345ed8bd71b8656ac01680f68243027c0028d37021b012c88280d881cf00140a08d3701ce012c06c8ec1002a006c1428093116e1a14a40800517422e8c008916504e60f5409e82011a3e4cf423d405780ae028425c809f009603640219105089e0fcc6e186510b120fa421d92ae8143027c02580d9014244146f04109805a16343939660813f028461b804b01b210fc0db85df013e36fc329844f0d1a37143ad8327046e21c40bc91c50c69027e20b804b01b206dc227825b0d1a37a2025c09f050a012c008810d0d1e113404f828500960044086868f0212015c15482a50ca202843c7943f04ee04846f48ddd044a2bb44588717286904862b3943f070e45a41868117082e0ff46e284e915d9042604f810d054a0a140258def1bce1bb44b3804b0f1d027e086809f04ce013c342931919aa4c640508c372632012c102809f04ce013c98c810d021236fc3ad80a100961a14386809100a2005423f848b18aa2e0c8b484b3022e27fa084c09f04ce1d6c050804b009e043498c86850e1a024402880150dda122c62a8b8322d2045c0c68a12813f4c64923810d0ca202840028a6512da433c25e83e90876027c46d8c3b00ae05e49578897173d027e050896d08760fa425e804b0262177c3ad912b0e9a228c44895e100e6058c1e7850f02f207142978108809757d4434804b2632105c867404babea013c1338569021a1a0c46d80d504ee09fc14082a500ae0584179804b00e61d0c9bc81630d9e467a025c04f04ce2ae40028a650096027c47185a4821b02840088005089e299455c804f15b225b4133810d0ad20f6c09088db0bbe04ec13b827f05021c3c0b0832d09fa4a04039815d013d0586027826715b22ae422a413b800a299498c90cf07d247fc66d412187b6457c142892d09fa0adc11d8272821b02840868edb18760a14222876b0c9904362278131014225b446d85df087e1d6c32a810d219e4c6438682771212559c112410d889e04c446d8655014225b43ad843f0bbe0fa425e8803114a18bc2d08868821311fc13140eb821a0d0a050c0d104ce013c0758387014103e638d8ceb2bad03ce06882672892013a075c0d104ce441402740a1889e0044037805718421a34328819f01420014597865101d6105c6f440eb828209a2050c0d104ce00146958dc31b8a04dc1d78299014101beafa806e80af015c67e406fa8921564342822080af0e1c41b40118022099c02780570022099ca3f804e803f2bac566839711b25572008c0eb0022430c2d2401181f200449cf80f900221a1c03781d9000a058400f8bb501e636c46da865f04d60422079c0f3027603e40b08bb5033e00b400f814100fa1fac43787f5002236dc13381d9048e1a1c3a081211b2636346c7843f097214dc115865f11fe42ec43a82770bba18ac4258617070a2aea090c0f3027603e40b08bb5033e007c0a080111b6e099c3b88de11bce2ce47ae8cd881e703e4008868700de07640028d331a522ed43a0812101e6097c91183d12bf622dca6185ed04920cac7ee40f3800a2ed469b80f31a49048600280f9002234945da8d371a66157c5ca80f3a21a007a008c0f9002203cc00287fd018903ce07c947f000a004469c8d31176a34dc0dd801e802303e407981eb01a204ec0be80110282099c090966083d704ec0be801102c2007c0a087710c420764123870d1b2a36346c7875b0456255a0bec0f901e6))) (q (ReplayFast.packedGroup 6 0x27ec2ef800514ca1974005815912da47fc09c83e911f64f2c86740038016004400180070136027c1f4800d13f625b446d85df08ea47fc498400d8006004400680232ae637aa011c00d0bba10b4005809f07f2001ca2384750136133400184650bbe178c2f08de117b62f5c6a8843308fe00ac01184dd09ca138c3f587ef0fe204e45268a5120fa473c04c94311dba14ec1f5946880474b2c04d400d800e11d404d8465001600346a592470056099c03b87ef239e3f2a006c00d0016027c1fc8007288e11d4008924708fe045c2a08918801b001c00680030046194432c866f0d3637ba011c00b013e0fe4003944708ea000c011924708fe099c08b8c591231008e04d800d000e11d401185890bf6228c45690b50fea4b2c4dc8d3e8047026c04f83f3004601e48ea87ea813f026c003800b014236f404f826708ea48fc6a2409f8142027c86740a1800e11b4001800b009601549c6848701ea10ba04dc00514ca001c04d8070813f491c003409b80160014698853d031e000c69b843f000e11d468f8c89022e026c695938d08fa592a04dc007000a29940018d37001634c41fc847f288e27e42b28d390e1a1d6c4ff4007800e036400282ce800f000c0cf81410006067c232800b0022001c6ef901b111a1fd4b308d7d16762b3a003c003033e0364232800700fa1fc4854901b00160cf2003c09b0006067c06c800b000e0cf42ef8465087e4a1204dc00301b20e1c66a400d800611940258da5001a067c005804b1b3e10fc0088da30bbe00146938141000a012c693800b1b3e4a140038bf0801b012c32e800d00e3491c133400d809611d46a0865d000636940028d270016367c0c78101028a045c006856509d61c344df8c8a801b11d40c7811700963504080800b1b3e14f40088da3000636942ef88f3218d000e232800b009600fc04f82670006367c5d981b30a7a003423a8a8d14f2045c0998d41020226f2006c09b04cd000e0388003013e11d408b8267007e002c0088bd117aa377c6a78541151a29e429e81451379000e0388475007e012c00182ed05f22f245d78ba5049619ac09c86b11141000e01f8071013e099c001813300f61fac43795d9001652b45dc92151789000e0388475013e099c01f8465001604cc03d87f30fd61fbc414907d239e000c3308d4a80075654949800d000609346a64071813e099c01f8465001601c41a9866b01422ce405380ab0fe645748458d8a815700fc04f93ba814f027c133803f08ca002c1a980710b1a515c6bb40a184ce01c40058dd31042506421687f3259e45740738d78813f00fc04f8ad91572036405095d908ea288c2d2801113f621a40e48836813f027c050c00b009619746cf8bb30366457c17990ff245e517c6d0838719161bb42508d98813f48bc1c3803f0016027c6f18bdd17be457c17980a10ace11d45468d532cb60702050cdc5007e11946ed8d950016378c21d80111bda1794065409f8022027c3378cb71bc9027e0058387288e4c843bb945f007e1194008809f263611440508ddf1ba63774136893f08f2352a050c52f00220284376814717362dfc38b8d7b0a0606d453a40a1802237946df8dd51b1e0fa421d84b90671027e0058387288e4c843bb945f00220354050809f1bca36fc6ee83e9087611fc0538dd509721c6c45a8d8e814f2f3401f856708ea2a344688d4c814300fc005852f0a8e14ec0918bc508ea11cc2368a8d1a96480409c843309c61cea04fc00b070e00fc2329247186a00445868c2117d22a4c2c4858d28ae0fcc0208d3c8137002c0258d9f16723672038c00b0022377c59c8dd680af19bca65403f800a0314002838714c9002e00280d104ce013c0058ba100e234bc2ac803f2a1a00fc0688267009e001400580711a5e15649298d33013634e489694410aaa1bb408b8c89140500fe002804b0016349c69b8d2504f2015c04f865901a2099c02780711a5e4c3c2ee8ba11746028401f94d31a5205a423782df165a15f42c282030e2e088c4a785fc8143002c002809f024a2e3204fc0050096002c69384991a6d01c6002800b01a2099c2a480f1099a012c6938057009e13ec699866b013e34e42af899d125e02844d087210e4634a403880a701e626341db80e5133e50bc3d9897513460b4c055838881e70da44b040e5800a002c69986e901a2099c26680f1009e027c69c855f0a92012c64b80571a4e19ac4ce80a107521f34002800b0096105c69588c30a46069a050c92f01a213ec3dc87c10f5e267c4c689a30dde1bac1d8807102e6029c1b2837312fa25d41c780ab05a5027e002804b0016349c02b8d330cd60344133871b0dda5524470913d2ac501c60b78117191226f2005c07101a2099c0278387161a015c0688267014201c4027800b192e027c1c38ac716d102860688267009e01c40058c97013e0e1c0258b4c813f015c06882670096348a038c00b01a2099c0278559013e01c4225409f80160344133804f261e17bc04d80fb0982156400880f301aa18e404f852519220a3c893818702d2045c2ac925306ea129204dc0d104ce453c027400b8096015c0058da503ba177c6d080d104ce026c6a081452c4a4584a2b8d6e813745a4068826703de067a005c05701a2099c02780a10016379c335809b026601ec3f987f122ba42a439e819f0a924bbc23292690b12) (q (ReplayFast.packedGroup 6 0x37fa071c04b162e038a025c04b02ee0674039417793ee012c02e81770b1e154c2f29685026a37fc461931902f209dc9c282070a9a4dac86b855082ef03bc0ab815582aa08f400181cd06664cb441991cf21d65a143b290d70001017611e800300262b4c4f18adb13ce230c09a867b02f2270402e90d7133105ce1ae885720fa42d4af7414b90fa272c56e87c70d4a184c09a83e9039a1f6c9968905106a435c4058f991309012e45b814b051a0c44142825902ee01cc16c823d0006012c4e58add0f8e184c42d81cd28363232025c8b702960a34188827d03120c24142825902ee3b0400a801b05b23b6c61d804b1ff22a12025c76f0eba0e7c8da8e55042e1924a2992010d920b7423c804b02e505de11e825d290104b611e843880ff022400080cd025a0a34066807f01a225dc25e8089155a0c4402a83832952291c1ea85e702ee581c520875b05060a34066807f06220e0c1ea808901a20154a5481772c0e2904556865b099d05de3bd870b2afd01fe14680cd062204b40bb8a4103160ef4260807f2731062e0668177148202240008a4712ee1a240968a4f095a2ab42a58545156201cc4c58929053a06420bbc089019a04b45278aad02ee25dc0c68543087e1d6c328953f112a22945238f95272905de0cf818b01121df4066812d00024aac3ba930f01d6293c2aa84c1034e05dc976860706f222ec39b95272719069e0668089155a133c32d877d161e293c11e8003020a0004987812d281e5a5c17892570df628320cfc0cd118604b20c6c77d031906769a18000831b25dc2ba8238830f2704482895d1f4a25220c1d1e315a6196c50c417d847a001a0bbc2a9263105ce42387a502e61e743ca8b6282e71e945b287a3173102ce01280b282e3000c242842311ca05e4005416182f205820b4cb5709110586211800b9326133c005886082bb326443d853112e1056e50c81a51589055eb42881e82975a140fe4085811e024c00a82a5010904ee15c82b726ae09ca091c13b0246273c2e68a06828f3a94720901717d2403a09dca0b13a216ec50441238b6a17044e641218e3e1c6c652410d80aa487420740fb847a000c07bc4190846408a07ac23d000903ce3fe806e81e31664123408788a20a9c15693eb0121020e0418b13010d039e068816e81cb073c15e40db8156439c068817101560d140c994030555032e48e8917052a2432055c0d1014e032c07280db0155032e065811681cb03443cf40db820a040c6f840a7814e02ae0658002814f034405380ab08463c4a055c0a701a21bc405540d9870e3022055c0d118d21fbc8e7842309ce39ba053c07501a2029c0b780cb00060534068805b020a489a053c07501a21bc40b780a7020202ac11e9226815702ac64091ab229902ae05580cb806e4892055c0030846029c67c8b0d00aa10240bb819d0881029e60b91ab18be000a050c18923f1027e52784cf0137108c0274071a63205e413b938480974e2c06d403f826601f488792768047458c00340118b1a4d64646400f8a92060a006c777017d002e0a680b4800f106400140058846000e0078005007e002c6a480030fe64b2a001c03f000a002c6a4802b000e362c2f2804b1b3a000c8ae800d1aee456c65d8dd4801b012c0088d9c801700fc003804b0016350469f800d1a7a00b40e48d4c801b000ca14400b807e002c0068be91b19003601f8f810fe6457401580070006002c02585e5001a367c0118d7922b632ec6ee40238016012c6cf801180065144a7b400d97d200fa003c005007e002c0088ddf1bae2fa46a740058046003c006803f000e099c0058d4b00963504002934d0fe2206c36f914f1aa500360118011001a45a46a7400d801a008c0078d3e801b01c402581dd007e008c0028003248e099c04d8da11a9a2adc1d883bb1b6200346f4409b8046012c04d91691a81026e002924704ce00fc16385d302663072038c023001e3542011c005004601c491f803e8047002c0258d9f0022377c0118de10cb2177c01f8d8d000604e43b89161199235e2011c00500e2026c011803f0056051403e87f1103648fc00582151bc5026e01f800b0096367c003923f04cd008e8a78004801f000c7ba400d8aca4dda003d247000b00145328007126200ac02580110cba27ec0058159000620dc006915b02b500360258011000a29944fd8007126219740058159106e17942c4813922c1001e06c8011009e099c0068569000e236c0258ad91572000c00292690082057463c8157014608d48af400d802227ec63d800301b2012c008804f04ce0014532865d13f6002c0ac896d001a433c1f4843b23aa4c0c3f5815d259624c2006c00301b200440278267000e236c0028a6515b22ae4005805510d2003445687f5259624c4ad688e324d20104938859d26d9003602580110cba27ec005815915b22ae406c80030bf64c142c685a4800f03640258011000a299432e89fb009e099c005815912da000c2ef8007001a24c48ff813925960fa43f590cf129a1c5cac9800f00e50036003800b12da10fc00889fb0bbe0364025865d009e099c0ac8ad91572000c934815d11c6162498185a505b62dea003c00b12da10fc31080d90096004432e89fb009e099c0ac80030ad21a54098875b097a001c49892690b1242b43868908800f012c008862101b2013c13385690d2a) (ReplayFast.packedGroup 6 0x174006823d00960a140018025026601f43f8881b0fde1f943f987dd00ea06940be81fd007e0a341888105002e59a45538a9700fe1c04aec930f1bfe177440f81cd204a48ac19980731ffe1a942aa8c5d035605e40bd83b9012a09ec022820b00c501fe02e800d047a000c012813300fa1fc4854854919de01be12792ee802f08f402e800d050a01d40b8800d009608f40018025026601f43f8881b020a0a144728179034614bc02e87f322ba05f40fe828d062201d403f84c1261e3bfc0378f0309e617bc00b804108c61ce40b6407f807e017411e8c6480df13049878eff0bba193a01fc23d0006106403f806f00ba00fc4d6407f80ba05f403780830eca026403f823d0006040c00681390f16000425e804b004a4b2c9bf87f30fde0cc48ae91cf177a02bc23282cb285237fc2848073079e058c9bc837b16c21a92041c05d010601fe03784bd051a0174188800d009608f40018ec11876006c00a817900fe011c7358073083207f43b2915f021e11ea03fc06f00ba055a037c07f118605e4146805d06220e0c1798edb00aa13ec006804b047a000c042885500de10cc28f840f07ce00840218e6b12a228dc4b4854d0ca60042037c8b700dd021602e8edb010501fe02e823d00062fec01fc23d00060034012803e80df5a5c086405d80de0e841468311116e570c0428ca100ba115467482f307aa01fc9ab957080ff01bc1d0828d06220344042805d116e33a4075845507aa570c650807f220a1c34043801b01460244053926908f2030c0608c83065e0dec15082a71665029e87996532bcd021e03780d100fe22dc1468311010a01741d08ce901d611541ea95c319420104882870d001a01d423d875304e62bb41ca8cab15c6249c06983f080bb01bc03f910501a20172042c44d00fe01bcae183870096021c04280fa810f0e1c882823d19ae000a042c52f070e034411e800301de021438d80870836003403a823d014e000a077c6550bbe14bc1c3800d00ea08f4001875b083225ac07784bb1f4a224c445801522ba449442f40ef847a2c32053cea312d60bda043c23d00061f2475d408581a208f4651407fa48e01be0378387047a3024001406fa20a0e1c11e800300de05f4667406f8096177c1c3800d047a000c0be8423089e3dfc328868d00fe408c61480f900de314c053407f847a000c0068025237d012e025838700fd020e8b4800080ff03d450c40678ab2130418d404b847a3082023c13f06660f640944013897612f44bc400d80264414009844d001a019c023808303620212023c44f00250036006801305aa019a006c01300ce01fc8a989f7134a003411e80032bea4d0c58a8ca50a02012c0238ec91e4a2a548324047801a019c0098b15134a27dc8a9807f26863294025823d022e000c28095f5008e3b2c7938f670cf63e82023ccd1194a1c349c7875b140a27ac0238ae7142a0ed41a789ef13d20e64858407fa2a6269407980da80cf0034033823d035101c65158a631c162982033d47f0025012e11e80031d7a3e6c82e8f5f0cf63c6a006c04b002608f41c380c50bea0e841468311116e26944fb8b1517da570c01e90e7219634345fe800d00ce0a9415082a308a206e419784550d421ab4210967c80cf570c4fb83a1051a0c4445b823d0006024c0d781b1035a11440438651065e11546898c750022316a006d5c317da2c543a989a507420a3418880d1116e0034048809300a206bc0d881ad010e0cbc22a86af08421232006c2a50546003202ec6ab0d5a1abc26595e88097004c1c3804b047a0312025c0131eca0b52009c07f002619440ba812d009601740338071150a5a2c0398a9d031a048498c81550d0630ec7608d0502f201140a58143066603bc43d40718ca2154c2a8814300e65a2c542406780ba0a349a190d700e6019c2c7855306fa04d42f2818b00e2230a077c3b502e5019e02e806701de0636b42881f2632048615290ca81df4d0c03980ef02a9019e9a1807300ba435c328868318763b0476d8179002a0114910814b0e3a3f9c30088a320fa42d403395ef0f79019e38e83b506c225a4199817280bb08f40018067268601cc02e8edb188d019e4f389e3039a2b6c4cc813709762a14b45807300ba0ccc34193b71396215c0909618809704b40ba807f21d20634025806700e5063609690e9002605f40c641438286077a0c6c65121ce432ca26812f054a01cc98c870103be207a0bac9f702ea064476d871282eb27dc11e8003164e01fc00989f7031a01cc0ba8a4715522ab40688977087e0ccc4d888c326320cec13b82a512020db20c6c01313ee0a34188818d03221c4c98c8383056241d20c8c9f7077d06360c6807f002627dc5548175148e179426786831482293c12b823d0006266c09b95d71116221c8ae91cf0bf21624a4982cb05be493c494418d80fe27dc0ba84ad051a0c44aec4177850a095c76082b3142e0f0cac8401d956621e40ef8ab4802704b44fb807f025a004c01e91b727be01cc02580d1047a000c87390e3025e2ff400e84bb0e46038c2a98d0912d1038e39185e5066620ec456888d0bfe1adc26c401d92f220ac2a8801d129223b4325404b81a208f400189e313aa279c4cc84290c96438c4e040138096004c4fb803d0681004e4fb801301c6432c12e80732d0a05da0c5d6851bfd05de4d6881f1eb6)))) (q (q (ReplayFast.packedGroup 6 0x6c001805d00c203fc0a2805f0132076a03bc01b0006015c041805d01fe051491880230b1210ac1f485ff22c203b438b8651281e112c78e852f034606ac0bc83a90f360254302813a80af017400d8003004a008c2c480570166001408e814501fe01dc3f787e5239e018c004921908ca0fc402180bd00c1029e05381248167001402b806f80de45a407a406f80820c4402e801b0006008c0a68419016a03b40bc8055281e0fc4964809508ca1b547688e071ec602cc308812880af01bc8b480230036000c02e806f000a066c2c4805700c2069c7618c191836227caec8ec480af008c00d800300ba01bc002819b0b122b84761889f00ae3b148a78ec6833716242cc85910b2e01845708c191836111c08c84330c12428cb028e891d8a04bc3b840f78e7e13e2057c4c12b6901be002802300de166402e801b00061624057806080df01bc07b801b0006108c8288ec301b62fa482c406f81ee017400d8003004a001482892f10a921fc4854806e81ef017400d8003004616248d6889f00ae1fbc3f887e5215206a4211804100ba006c0018025004616240828419194e018c030804507e211940cd900f01ee40840598c97202d066e02083f108e211948c080230b2a017400d8003020a52b4a07938d128a06bc0fc819b20a506be6d58e95080a07dc0f689c48353006c00180230b12227c02e81a7000a3b140828419194e3a940538060800b006c00241a78036000c8d687ef239e1f9402e8025004616240a280ff15c2018c004921908ca0fc4021872e80af46b485c8056801b00340ea4159801a056200fc00d003d06960068f2c833f003415f419d801a1b8a0cbc00d18990136006804c83230034683418d801a339a0c5c00d2ab905f60068d1681030034040417b801a0e4a05dc00d017505de006828682eb00344d74173801a3cd20b8c00d1df5059e006909282b700347f94157801a510a0aac00d193d052e0068c50828700348ef413b801a322a09ac00d2b1d04ce0069296825b00340cb4129801a3f12091c00d06a9048600689aa823f0034642411d801a3a42087c00d0d2504360068694821300344474107801a0a2a07dc00d07c503e6006887681eb00347df40f3801a09c2078c00d04d503be006883081db00347d740eb801a1b82074c00d0489038e006824a81b3003412140d3801a091a064c00d1c490316006850c8187003471540c1a71a017400d8003020a063c01181170882274c1f684a7139100a6014883f1082208ca2d40bd8fe653a43f740af820a329a055c00d261a01dc73b40a3a01e3f4c7bf80878976038a02ec00d010e017487490e321ce0334068844d089e4f5c2b581b1023e2ba4348405d8036000c02e838701890286050830c810f006c06c800280d7113401186d5089e23a421984dd08b2033487984cb04ea036a00dc049288a00dc00d806c80bb021c02e800d01a2016c0118387061a491c035859901e236dc918894b1c6e126c4a9406b870e016c011858918422c3422691ad0ad61fcca7680f680bb0174582800d00463024a07857b295a021c02d859901e2165c91880a322d2045c2118c3100d6111c99d89c48147021c0118599004a162421180611e26329c257836680bb02ac04380a3181217d40118589281e169c02e8ffd00c23dd40358ca68157009401180430b2a028c2118c0907e230cc61880a708ca2bbc22f8f131e3214c455240a7808652b49c68a6f02cd028e0118589010e227c791841b00ba3c02043c387001a315a02ed38d004a008c2c4866b00f21fcc85e915d04ee090447285dd23cd008e939844f001a008c8b1824700ba0e1c043844d00060fbc053945f0145029e0068247010e000c3e180a38b722d0a011c00d22c6091c02e8387010e113401180a307de16e43e1945e814700340119163000648c4123805d070e021c22685bd01462f9c048828b05e217dc37d92690ad6045c091839d0cbe041a051c00d00ba0e1c04385bd089a005402983f70bee258c177828b1285021eacb85b100a60242011c00d22c6000c9188247070e018401180871dfa0414486811701d20474904926921c2032418f900f1c820534492408780ba0e1c810844d01a215ac3869017181e408a042c00d019a542a041c00d24620d647e3407f80a6084c048405d80ba1132035c105020639ba02ec05d089e0fcc1f780150082024431d843309ba047a02ed0d100ba46d42ac80aa80bb43441f983ef0896010406a950d0155012e79090511cc22ce482c4047801a09ba00dc00d220e00dc024923922c6513c17a830500d642540f480bd1521003600d947f001900fe3c08250803703b400bd38d281e4c64461851f043d0036025803f00ba005c068801b11d621943298001051a0c4411e8003100a0044316800d00e60f3c12b8163008e01541c194a905ae03ac1bb4047807e005c068805d1969003601f805d002e0344006823d00060094ade82772632106cb34401b80ba00fc00b80d1144e012c006828d062208f40018ec1264230ec2228051100a21940bc801b002218b4aec935702ee004c02380728037005c146805d062200fc0688a2722be0f5443288051d82014400a801b088a4c84142804b001a01d411e86510cce0ae409d8973044608ec99e84fd0c5a11ec17e8108802f017400b80f510c1005e00b805d001a01d407a815a802f) (q (ReplayFast.packedGroup 6 0x21043fc87e500c600249eb84652479003e0c7804f000e003c016814f060e0bd4182805b01c627b20a7c007031e013c008866b005a053c0fc803d02a61ae486893d70dce4e345354153800e063c02780110cd600b40b5814f85f60bb417c80d500b6038c4e8400f90922b0c0278027001e57644c9409b8136020a08bc005009e0414002818f009e001c0678116829b0414027414b82b60c9402d4147809e063c00380cf2395048676894aa80d304840344035806a044c001414383e6011a03fc07f034905060688005025203440038011149e01cc444802102da0ec4005412d9516128c5404129809e293a005c0d11216002c495412585e20bbc083411588764aca02dc05b0229046e02d811a81c7016c07140d980b60362069c05b01a5000e40c800280db01b4001406980d2000a089c1130005048611f80028217042c0014037806e000a018c031000500d601a800280930124001411fa822066208ec00703cd045e65c80108047008c0084109800e061a080c0070b5503e60668d1c801f0404007403f8e2e00fa07acb45002103be717801081db22fc00140eb899a054a06dca1d002103260c78c14818b0614ae940c3800e213a060c7ad0d8d02f600383aa8173001c14e406580ca004205ac00705f902cea628842815b001c57b406d809201b2034c04900d102ae0ac8010814f034411640a38efa05ea04fc0071445020e0038a3680f7001c4e04077800e25a2037c00712b901ae003895080bf001c4a4405d800e24a202cc0071209015e00388f08097001c3b24041800e153201dc007153d00b611880108043001c02d81688037013c56d40158a26146c90f4011800a004408480f908460632008c005009e108c07c400b8732050a003c007002a45a400d802d001600440108161118500463b080eb0cd62792005c02d000e002c3b0809b1359002e0169169002200540109319118609dc0bc803b008242f40054041824205d405a403b821242f44304021805a0044001804f004100ce3288197143219440cf8080805b01040168a6f002a45a4000801b01a2001c0fe940f271a44ec02c840526323a540eb82890c7a1914282808101e61df44aa8572805b0b942424011802a001c3899319002a0314267802d05ca000c118801b155219ac8b4899b04ee291c14d85e5002220fc2a2913d21362a3c8808ff104a601cc38b80ad148100b600a809e803745a41de4015a2d20ef40038015003605949fe802d0bb603aa016c015003605949fe8007005a176c4f2402d802a006c0b293fd000e00b42ed8760805b005400d816527fa001c01685db103d00b600a801b02ca4ff4001866b000e00442ed8dfe802b001c0fe91070029006e868807321c6006c0848121025a1524a6080ee8037162403990e300062fec0018ba9000601bc6014007800e006c20c804e80470b94001802501a206448c7400785ca001a00dc0070036293c010c861289e11d4000808915b6288443d80210b1e1ef4084847108f211940248141097601ec77887f302ba45743ee94e1006500860448adb021200b40e487bc8037288461584190006435c00ac0cd02ee0002002c015019a0e1c002805d0036015c227844d280619442978ea7161a3084173814a802b006c0018005002a0e1c064841b01850016002805f0036000c025923101a6005402e802317fe300403b8e41281e4e342bd8021090648dc01d90f31e3a3ff49298945018100869c6940f00aa018491885891cb63a5452580210082483c6fe405f8096015e01e806b07e1012e00d80030846008c2cc805d0036000c0c7805f020a012c865940303f61e0c66880571fd23e4c2ab83330732050c48a40578096500c011859900ba006c00180571f3e32948fb881527fd015e02590e7025e0e1ca01805f0036000c20c80a28097015c02f80230b32017400d8003002a063c2c48bff1cc2300472b85491c1e020c8468e6300963dd422f846502be396a041c4bb00ba152439888a880df15240a7872327fe309440b405780be008c2cc805d002a015c0378dfd1cc2323c72b406f868a02e402e40578036000c02b9403070e01ba03bc01b000d017e00d8003002a45a4053805f0432029c00d8003280601be20c8fd280bf01740c7801b22d2045c001810500460d141d880572196245c0fd8cd101f6244c48a869b069e1f044904057814e012e00d80030432005600a91690096008c02b801b0006017c9188599002a08c402e802500ea063c2c48cf920a233ec03c889f0fe2414c40d8419201e117c8248e0f24ed012e01180570036000c02f92310b3216542cd80150462010402e80250b1205349788419185a02d43f9829502f24574037940f14de3dd447284651ec6381c7688611009501be80f908b1efd012e2668075031e012ca2e882080bf001403780158036000c2118023002a16642ca80430036000c012805f014e01dc2ac930f09820e9c2ee91a50832407c65e807925be41ec3274077802a029c02e801b0006106480b923f1d49017e00a801b000601d405380db0832051a00ac01500ae006c0aa80032462001408e80db17d205ca00ac0570036000c9188005023e008c00a85970b220c4422384330c06113a00ac01b0006108c02e801b0006015c91880ab0fe2206c3f791cf0fe645743f58025023a00542329462802b0fc400a807700ae) (ReplayFast.packedGroup 6 0x2f0430b82651c6e162405f8031026100f6068801d01121c3201dc019003a1d2ca2f80bf003d00c652088bd0f8e184c918809f1981007604480190e96007401880d107fe4de46358569284213143e780c50ef500c601d803d00320d140c98a4f00ae00ac3de95f90062163a01ec01d0032013c0448007020a033c01e8265121d00ee00e80890032321c01d803d8022013c0038147020a033c065891d05262444092821301b100ee00c8c87005f00bc2c7403181122a8400882790bce409441988250b120c4c969401d80320f4c00e802f2bf2163a017c08915421ef46208010803b00641e983450326013c0038105019e02e44858369121d00662fa84cd003200740c78005000e0044039804f076200bc018877d007605c408280cf1242247401e87c50f6e247c49186c10dfa1c9446988cf118e235c2eb8391121a2444191807e807b063c0278007019e041406680f7123643fc24a891880770074002801100e60ec40a34031803a063c002801100e60ec407d8146805f001c06680b902da4b1c07d892a803b001400e802f01a200c2017c073019a0224008802f003a0064527805712e22a84430802b261e197c30587bd163e09e41b5812b0d2d00be00e801902220014066807300762884017403b802203444bb806f11d60c54402401d800a01cc00380cd003a13ec00c90c302fa47342cb8591007a212443084cf010601842b48151059a216c71b8a3909d600ea01ec007019a0064861817d0b22165c8e680730112007427d803f010a00f42b48e370b7e00ec4598118810b430c0668019007e034c024803723020fc497080f10c3500fe17a830501d22c2201dc089002215a400f80a30766026c01f82cd0076021c041403f96822cfc5a38b49010a06f4255803e8137028c29c8061010f111c376898316c5021659f90a7169500f6008886100ae2a842c7865f045629ca017c0190c2e05f4042915a803b112c11c8073019a022400e84fb0032007c55e803d005e185c0be808581664b82017c4fb011200f423280070b1216642c883ed25ca00bc2628cf3025e01a420b80111bfe02640f24069882e012a017c473157a00bc96f403d957a13c4a4c83c5098a165c017c2ed0df2037200ec44b002202240668073158a133c04183150ff5006600c873f003a00bc07d80d1003e08e4018ccdd014d00be00e808900321cfc39a80732882007c00883b301461e245ac8b630ee6155437680d110c1007622580198e7e137c276802f003a32ac00f931b0866182407d860d00321eec37b886d0691007e0f18130803b00bc26f873f003a4c6c219860901f61834a208018803b007c39a873f09be428c017877309da13a43a28007019a01cc89882e901e200749de80a3069900760088073076600745788ac9145a2bac313815100d500be276873f01a2156498780fb017603343068141015a28b200fc277003e137c85184ed0e7e00bc98d84330c1203ec306812524ba0062017c7450e7e1d3c26f84ed09d201cc2ba80cd2262428c051802f006e029c02683f70eb61854590402f8146510400880d324622b04512813f161d007e26f90a30e7e03442ac930f0176028c306801e80331d1439f8bb70e1a00c400c84ed09de00bc01e812500fe07fc06384a4807b00c40348090803300c4034873f176e1d1439a803d010a0244092813300310216386802f089e15d200cd2a300fe07fc06f884d0da600640e9810701ae5804180841480ff084c071406980a601249918a49063a038a01ed31b000e01cc87c83490da60c740928a49012100c639f8bb70e1a18643a280312636001c03982e9007a43e41a4403da63601cc00884ed09de5504017834701a648c409640318e7e2edc3868031007a1e24017813b02fe48c403484ef025901a639f8cab25f2186427990f906920b0c171874905ea11da01ec73f000a15d2018c0d3009201fa017c78908a204c200ec07300220ecc5568141063225da009c031236d003e28f8eea801300140048013010a015c2c7802f0f7a003c00881c910c1004e00480050022004c00090e9282a015c3de8aa100e600742e28970803b00240028013000243a4510803d000e4c3c508801d009206945f3809103120bc428a401d800243a45fd4013801e0024002801301a2015c3de806910f604f4043801c80d303444d940138012001400990e9144230acaec4013800a003c05580090026015c3de887b02ba2fd400ed40300e5004e0078005289a01cc3c1801d0efa004c06a8080803b02ac8b68d050ada048c5c34013800a365c097800f01565134039801d22be0bcc3c184450792004c0d681b9065a45d40494013a2be51340398d97025e026c66890cb007a01a493d8012813701dc043805e8027004c402882b0a621c8c3e44013810e264c01683330206271a007c009000a004467189e3156a01ec56d803d01a251348748085002601cc4cc80f9013254e4a0f880915a6473c8af84e7022601a2004c00500122ea40274009800a026c004804f01a60044918818f000e033c4f64009800a013c08b809b029a003c004802d10ca02f4a0a8351132502f6008807307624362004c0ab009e00440a78073282a004c05e80ab009e009c00893d708ca054c3f1883f00c60a6c022800904ee02c404a87f702f241f40934153809e009c3fc9460829f009c1d8829f107e))) (q (q (ReplayFast.packedGroup 6 0x31f4862400f801a00540078993002e230c380841b0092023a00bc00d00be0344b2d8978801f005400780a701da2fa40348082801f00540688cdd17d2003a00ac00d000a21ec02b801f0012293c7c087eb20fa1d9c3f890a90fde473c3f987dd0056001c0758adb14ce024c3de827708d612ec04c8897274e4a7426c9431016203840724013803a293a001c005001a0ef400680131332055c001877d02462592009c0090022004c554807b002e006c00a8ada802f004c03d80091552034400c40138012004438d801300ba2b1c02b80230bca01da009c0110cde00240038013002e293c01580eb075e1ef200bc71b002219bc0a4854f158e013c1dd80ff035633c440b4013801a1c6c008866f00120344009853509723d1c05a8028802703440538977100a009c6704003803a1df400b80030146004a00bc00d016900562a78d2c8027048c49a4003801a000c003812f003a005c009899b12f231a43f988a5005e03cc0068013000600744cd8007002e25e40978c690fe62294017877d02460052017c00d002202244658663087e1d6ca77882a802700341de8012803f00341de40138026001c00e8017025e007c014c011155225dc523866f19d646e200fc00d002600740038017025e000c3be91ad0fe242a408491b906162752009c007003a005c009871b00f600665f489d4802b0da409780190029000e001801d819a0022001c00d009e01243be80030052007a001c049000e007400b802d011e06b401b8002805b003402789710252015c5f4887a803b00340278049003a00a6068808f0252015ca19887a803b00343be8029077a1df4091800d003a02d452a4029801a45b200fc00d0ad9007601b8049230200440c1866f156a006c023803522bd006600680190e2e0dd44d4892b12761e840608936803300240038019002e24d4495879b1271006600684e0802f003407340158146263c4d4879d1339004e006899b0e362aa2006c005002e004c00380cf0042243c0098019002e00840068007019e0044266801d003e0764079834506ea0da41b1836f1242245c48a89130d8a1bfc36687df11aa1ca4396877d0cde1e143ce891d1246246c08680150ae9007e0068046803b00640068047002e004c0108007019e00740f8890c803b005c009802d10c2004c01680830026005c00c8007019e0084485802d028a133a00cc00d0011005e0688013000a001c00c801d003e005c23681250266121c08d8121001a019408785f70071005ea148016803f005ca14801f09ca10ca00fcc0b08da007c0098005003a337c00c8007002e010c092813302360294383910b030a070a00fc005002e50a400c808b00a6014400e80070026062c092811b038e13ac0df401d800a005c009801f00aa0fd400e401f802e010c00280132302007666f95d880334c648748005002e004c00880d107ea337caec800506be004c59384190026001400689e50f1646b43f9915d114a1f74211811f103d005e00280d1002e02ac87480130022006402e8041045242fc13b84192632012a00cc013002248c40098103004e00140688017015643a40088019235a04e43f790bb0fca09dc03180450121006600280d1015600442a28b27271a230c98c93af04ee0fbc14d85890051005e00680051752004e01b801901a20034002803300260fc41f9801700da000c23693a513e200740a18aff09362c7200ec019021600140038049001a043c22280a503ee059a00cc00d00120014027812900ae00ac03c8005009e21843f9915d001a001400d804f0f7a179401b8011224a0902006c0050019003e2118082801b00342118419002e1d82006c00d248e006433e81350092003405380190cfa013400e8011019a003c00f809f020204e403e87f30fba105c07a401f803219f400680a700920134091801d08fe00dc00385830022034401a91311936161c2fb94470152265c03985a1010617143fd401d80220334007801901aa19440fe804b027200742cc95bb1936207c63685c500e5007602580111bfe036cb308e6b0fe605e48b891190119003600c867d026a012400c800d009e2a1a006c687003219f4047800d003a019a007c005001d007600c93d3015e028422b82ba801f110c00e81290032048c2b480d10cfa0cfc461800f275e4b5200ec423000a133a00cc00500320044044801d003e00bc0988059117a1f1c01d865f10b500be044801f002200bc02b806b009e198c01e811c805f022400e801f0022001c01787bd0f22013c1dd80ff0cc6263c0a5891c805f00641a281930112007400f8031002200bc550804f0776051407f8c690fe2206c0d581a10a5e150c0bc88eb23ba4aac0e5402f8022006400f8663005e00ec027402f803e00bc01ed5f9003100ee00882790112001c0ca896f12ca0494099826500b61e5c2c740318022001c5208aad00ba293c0948a470cc609e407f896f123a0494099805a803f00740448019068a064c068801f2bf200ea00fc01d003e006401883cb0112034400e954b02c61d2c37d8071007a260cb0284c50986185c09c85970b22030a01ec08901a20074018954b0032058c3a583cb0df601c4afc801108da11cc01e861707da4b9409c8100807b17b42f58139018500ee0088a4112ee2ab452383df0a8900c601e801902c600740448011068a064c3a5803b2c0a) (ReplayFast.packedGroup 4 0x3400780d1000e01d40b740018012000c006800f01a2002c027804910f6015c00380eb005601f43f5907d0ece1fcc8b88011012a09dc14b831714ce29ec09884fb013212ec9bf9185013a0e340c0881110260bac46f820d04120e3c3ea80010ed223f2005c003001a01d400780d1000e005443d887d01d605bc010800a802b003c0688021001a001c064800f01a201d400a801782de002a00ac009001a000c012800f01a2001c064807d0fe2206c04b81aa80170024495800f03120344003800b12160f3402d400f801a0ef40018081033a005400b8b730006002400c80170102194400780ef10c2020c432853704a900660018009002e0204328800f003203bc5cb8082802f0034007801d009203b4048808f04ee05e401680a7097202d400b8be90031005e03d807700960fa408a400f801a264c0008089001200344cc8011003a266c93e8049009e21ec00b808e8013003400283bd001200340078005009e001c0c78105019e006c07380b51215006e006800f031e0014003804f019e02da007c005001d005633e8008801f0054007800d077a006600180d1033a00742678003001a266c55484ad00ba034404080d50022457c00c8277148e07842a28035164e230c0bc80fc803300340688aa912ee017498c80930e2605e41f4843b016a)) (q (ReplayFast.packedGroup 1 0x13c005801d1336290409b801680170534004c001001e03440094001801a003c06880070016013c43d805701d600ac03e87ef239e00240008cf48013) (ReplayFast.packedGroup 0 0x14001800d000e003c06880010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41950 : (runProg 6 (evenMask 217) (s41950,get4 s41950 0) p41950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h22 h36 h38 h44 h71 h72 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u77 := (R u13 Z618 13)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s41950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,Z7770,(R u1 Z3 1)⟩,⟨Z932,Z5038,Z932,Z932⟩,⟨Z1782,(R Z6088 u116 116),Z1782,Z1782⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6933 u85 85),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3726,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u71 Z1182 71),(R Z5318 u22 22),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2185,Z6472,Z2185,Z2185⟩,⟨Z2893,Z7213,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z578 44),(R Z4323 u22 22),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1389 91),(R Z5485 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2395,Z6670,Z2395,Z2395⟩,⟨(R u57 Z3118 57),Z7459,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z749 u7 7),(R (R Z4844 u8 8) u72 72),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1552,Z5833,Z1552,Z1552⟩,⟨(R u121 Z2525 121),Z6805,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,(R Z7602 u85 85),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3488,(R Z7792 u116 116),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z982 91),Z5077,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1837 36),Z6226,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2806,(R (R Z6967 u85 85) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3787,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1228,Z5369,Z1228,Z1228⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6516,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2930 121),Z7259,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u13 Z621 13),(R (R Z4749 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u91 Z1424 91),(R Z5505 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,Z6716,Z2424,Z2424⟩,⟨Z3175,(R Z7483 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4887 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z5954,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,(R Z6825 u116 116),Z2600,Z2600⟩,⟨Z3282,(R Z7631 u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3547,(R Z7814 u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1032,Z5140,Z1032,Z1032⟩,⟨Z2011,Z6366,Z2011,Z2011⟩,⟨Z2845,(R Z7005 u116 116),Z2845,Z2845⟩⟩,⟨⟨Z492,Z3841,Z492,Z492⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5412,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),Z6590,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),Z7286,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u13 Z680 13),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R Z1498 u77 77) u85 85),Z5621,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2444,Z6752,Z2444,Z2444⟩,⟨Z3199,Z7531,Z3199,Z3199⟩⟩,⟨⟨(R Z825 u72 72),Z4921,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1631,Z6006,Z1631,Z1631⟩,⟨Z2654,Z6853,Z2654,Z2654⟩,⟨Z3305,Z7675,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3613,Z7848,(R u36 Z161 36)⟩,⟨Z1137,Z5187,Z1137,Z1137⟩,⟨(R u121 Z2109 121),(R Z6416 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2867,(R Z7031 u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u27 Z518 27),Z3888,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1354,(R Z5450 u22 22),Z1354,Z1354⟩,⟨Z2359,Z6617,Z2359,Z2359⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7428,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z712,(R (R (R Z4806 u8 8) u22 22) u72 72),Z712,Z712⟩,⟨(R Z1526 u22 22),Z5745,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2470,Z6787,Z2470,Z2470⟩,⟨Z3234,(R Z7561 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z906 u22 22),(R Z4963 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1655,Z6034,Z1655,Z1655⟩,⟨(R u37 Z2706 37),Z6876,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3341,Z7709,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,Z7774,(R u1 Z9 1)⟩,⟨(R u27 Z938 27),Z5043,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6098,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2784,Z6938,Z2784,Z2784⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3746,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u71 Z1194 71),(R Z5323 u22 22),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2220 u108 108),Z6484,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2900,(R (R Z7223 u85 85) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z593,Z4719,Z593,Z593⟩,⟨(R u91 Z1393 91),(R Z5491 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2404,Z6686,Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R Z7464 u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4848 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1560 27),Z5849,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,(R Z6810 u85 85),Z2541,Z2541⟩,⟨Z3270,(R Z7607 u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7796,(R u1 Z38 1)⟩,⟨Z1001,(R Z5089 u22 22),Z1001,Z1001⟩,⟨(R u37 Z1882 37),Z6317,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2816,Z6976,Z2816,Z2816⟩⟩,⟨⟨Z462,Z3814,Z462,Z462⟩,⟨Z1236,Z5393,Z1236,Z1236⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6526,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2934 121),Z7263,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z4755 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u91 Z1428 91),Z5510,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2432 u103 103),Z6720,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3181,(R Z7492 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4899 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,Z5972,Z1606,Z1606⟩,⟨Z2639,Z6830,Z2639,Z2639⟩,⟨Z3288,Z7652,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3563,(R Z7833 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1039 u116 116),Z5145,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6371,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2855 u103 103),Z7010,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5420 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),Z6598,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),Z7290,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z684,(R (R Z4788 u8 8) u72 72),Z684,Z684⟩,⟨Z1503,Z5648,Z1503,Z1503⟩,⟨(R u44 Z2448 44),Z6758,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3203,Z7536,Z3203,Z3203⟩⟩,⟨⟨(R Z829 u72 72),Z4943,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1642,(R Z6014 u116 116),Z1642,Z1642⟩,⟨Z2658,Z6858,Z2658,Z2658⟩,⟨Z3311,(R Z7683 u116 116),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3620,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨(R u44 Z2129 44),(R Z6430 u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2871,Z7194,Z2871,Z2871⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3979 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1358,(R Z5459 u22 22),Z1358,Z1358⟩,⟨Z2367,Z6621,Z2367,Z2367⟩,⟨Z3052,Z7436,Z3052,Z3052⟩⟩,⟨⟨Z716,(R (R (R Z4811 u8 8) u22 22) u72 72),Z716,Z716⟩,⟨Z1540,Z5750,Z1540,Z1540⟩,⟨Z2477,Z6791,Z2477,Z2477⟩,⟨Z3245,(R Z7569 u85 85),Z3245,Z3245⟩⟩,⟨⟨Z913,Z4990,Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6052 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),(R Z6880 u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3357,(R Z7719 u116 116),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3463,Z7784,(R u1 Z17 1)⟩,⟨(R u91 Z964 91),Z5053,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6200,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2792,Z6944,Z2792,Z2792⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3752,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1208,Z5340,Z1208,Z1208⟩,⟨(R u44 Z2226 44),Z6500,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2907 u116 116),(R Z7234 u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z605,(R (R Z4737 u8 8) u72 72),Z605,Z605⟩,⟨(R u27 Z1398 27),(R Z5495 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2409,(R Z6698 u116 116),Z2409,Z2409⟩,⟨(R u121 Z3149 121),Z7474,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z778,(R (R Z4856 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1571 27),Z5853,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2573 98),(R Z6815 u85 85),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3274,(R Z7611 u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,Z7806,(R u65 Z62 65)⟩,⟨Z1008,(R Z5098 u22 22),Z1008,Z1008⟩,⟨(R u101 Z1901 101),(R Z6334 u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2828,Z6986,Z2828,Z2828⟩⟩,⟨⟨Z481,Z3820,Z481,Z481⟩,⟨Z1245,Z5402,Z1245,Z1245⟩,⟨(R u44 Z2242 44),Z6570,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2938 121),(R Z7268 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z4762 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1447,Z5538,Z1447,Z1447⟩,⟨(R u44 Z2436 44),Z6726,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3187,Z7504,Z3187,Z3187⟩⟩,⟨⟨Z807,(R (R Z4903 u8 8) u72 72),Z807,Z807⟩,⟨Z1620,Z5982,Z1620,Z1620⟩,⟨(R Z2645 u116 116),(R Z6835 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3293,Z7661,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R Z7837 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1065 u5 5) u22 22),Z5170,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6386 u116 116),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2859,Z7014,Z2859,Z2859⟩⟩,⟨⟨Z503,Z3875,Z503,Z503⟩,⟨Z1329,(R Z5432 u22 22),Z1329,Z1329⟩,⟨Z2341,Z6607,Z2341,Z2341⟩,⟨(R u121 Z2978 121),(R Z7407 u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z688,(R (R Z4795 u8 8) u72 72),Z688,Z688⟩,⟨Z1510,Z5691,Z1510,Z1510⟩,⟨(R u44 Z2452 44),Z6762,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3207,(R Z7542 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u1 Z849 1),Z4948,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1647,Z6018,Z1647,Z1647⟩,⟨Z2662,Z6862,Z2662,Z2662⟩,⟨Z3315,Z7700,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3666,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1145 u85 85),Z5261,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 Z2152 98),(R Z6442 u85 85),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2875,Z7199,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4043 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z5463 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),Z6625,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3074,Z7441,Z3074,Z3074⟩⟩,⟨⟨(R Z720 u77 77),(R (R Z4826 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1544,Z5793,Z1544,Z1544⟩,⟨(R Z2484 u108 108),Z6795,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3257,(R Z7576 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z921,Z5021,Z921,Z921⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6068,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u101 Z2740 101),Z6902,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3376,Z7724,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z7788,(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z5061,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6218 u116 116),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R Z2802 u102 102),Z6951,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3757,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R Z1223 u22 22),Z5352,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u44 Z2230 44),Z6504,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2911 u116 116),Z7243,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4743 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1403 27),(R Z5499 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,Z6706,Z2415,Z2415⟩,⟨Z3166,(R Z7479 u116 116),Z3166,Z3166⟩⟩,⟨⟨Z784,(R (R Z4879 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1585 91),Z5869,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2586 98),Z6820,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3278,(R (R Z7623 u85 85) u116 116),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,Z7810,(R u65 Z66 65)⟩,⟨Z1021,Z5124,Z1021,Z1021⟩,⟨(R u37 Z1961 37),Z6346,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,Z6991,Z2834,Z2834⟩⟩,⟨⟨Z486,Z3825,Z486,Z486⟩,⟨(R Z1252 u72 72),Z5407,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2278 37),Z6580,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),(R Z7279 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u13 Z676 13),(R (R Z4766 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1477,Z5583,Z1477,Z1477⟩,⟨(R u44 Z2440 44),Z6730,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3194,Z7509,Z3194,Z3194⟩⟩,⟨⟨Z816,Z4910,Z816,Z816⟩,⟨Z1625,Z5996,Z1625,Z1625⟩,⟨(R u36 Z2650 36),Z6848,(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3301,Z7665,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,(R Z7843 u116 116),(R u65 Z130 65)⟩,⟨Z1133,Z5176,Z1133,Z1133⟩,⟨(R u121 Z2096 121),Z6398,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2863,Z7026,Z2863,Z2863⟩⟩,⟨⟨Z508,Z3881,Z508,Z508⟩,⟨Z1345,(R Z5441 u22 22),Z1345,Z1345⟩,⟨(R Z2354 u38 38),Z6611,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7419 u85 85) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z708,(R (R (R Z4799 u8 8) u22 22) u72 72),Z708,Z708⟩,⟨Z1519,Z5734,Z1519,Z1519⟩,⟨Z2463,Z6781,Z2463,Z2463⟩,⟨Z3211,(R Z7553 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z883,(R Z4957 u22 22),Z883,Z883⟩,⟨Z1651,Z6022,Z1651,Z1651⟩,⟨(R u36 Z2666 36),Z6872,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3323,Z7704,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3690,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1152,(R Z5313 u22 22),Z1152,Z1152⟩,⟨(R u98 Z2163 98),Z6458,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2879,Z7206,Z2879,Z2879⟩⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,⟨(R u91 Z1384 91),(R Z5478 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2381 u102 102),(R Z6658 u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7455,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z724,(R (R Z4836 u8 8) u72 72),Z724,Z724⟩,⟨Z1548,Z5819,Z1548,Z1548⟩,⟨(R u57 Z2490 57),Z6801,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R Z7597 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z926,Z5029,Z926,Z926⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R Z2774 u38 38),Z6909,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3413,(R Z7728 u116 116),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z7771,(R u1 Z5 1)⟩,⟨Z933,Z5039,Z933,Z933⟩,⟨Z1791,Z6090,Z1791,Z1791⟩,⟨Z2780,Z6934,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3742,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1183,(R Z5320 u22 22),Z1183,Z1183⟩,⟨Z2207,(R Z6478 u116 116),Z2207,Z2207⟩,⟨Z2894,(R Z7218 u85 85),Z2894,Z2894⟩⟩,⟨⟨(R u44 Z580 44),Z4659,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1390 91),(R Z5487 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6671,Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z7460,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u71 Z755 71),(R (R Z4845 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1554 27),Z5836,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),(R Z6806 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,(R Z7603 u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7793 u116 116),Z35⟩,⟨Z989,Z5082,Z989,Z989⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6294,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2811,(R Z6969 u85 85),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1229,Z5370,Z1229,Z1229⟩,⟨(R u44 Z2235 44),(R Z6518 u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2931 121),Z7260,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u13 Z628 13),(R (R Z4750 u8 8) u72 72),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u91 Z1425 91),(R Z5506 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,Z6717,Z2427,Z2427⟩,⟨Z3178,(R Z7484 u116 116),Z3178,Z3178⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4888 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z5956,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2616,Z6826,Z2616,Z2616⟩,⟨Z3283,Z7634,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3548,Z7815,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1036,Z5141,Z1036,Z1036⟩,⟨(R u36 Z2016 36),Z6368,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2847,Z7006,Z2847,Z2847⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5413,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),Z6592,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),(R Z7287 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u13 Z681 13),(R (R Z4785 u8 8) u72 72),(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R (R Z1499 u77 77) u85 85),Z5628,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2445,Z6753,Z2445,Z2445⟩,⟨Z3200,Z7533,Z3200,Z3200⟩⟩,⟨⟨Z826,Z4930,Z826,Z826⟩,⟨Z1634,Z6010,Z1634,Z1634⟩,⟨(R u36 Z2655 36),Z6854,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3307,Z7676,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3614,(R Z7849 u116 116),(R Z162 u8 8)⟩,⟨Z1138,Z5188,Z1138,Z1138⟩,⟨(R Z2112 u97 97),(R Z6418 u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2868,(R Z7032 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u27 Z524 27),Z3890,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1355,(R Z5452 u22 22),Z1355,Z1355⟩,⟨Z2361,Z6618,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7430 u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z713,(R (R (R Z4807 u8 8) u22 22) u72 72),Z713,Z713⟩,⟨Z1534,Z5747,Z1534,Z1534⟩,⟨Z2471,Z6788,Z2471,Z2471⟩,⟨Z3236,(R Z7562 u116 116),Z3236,Z3236⟩⟩,⟨⟨(R Z908 u22 22),Z4979,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1656,Z6042,Z1656,Z1656⟩,⟨(R u37 Z2708 37),Z6877,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3352,Z7710,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,Z7775,(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z5047,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6182 u85 85),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2786,Z6940,Z2786,Z2786⟩⟩,⟨⟨(R u71 Z343 71),Z3747,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1196 u85 85),(R Z5324 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2221 u108 108),Z6490,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2901,Z7229,Z2901,Z2901⟩⟩,⟨⟨Z596,(R (R Z4733 u8 8) u72 72),Z596,Z596⟩,⟨Z1394,(R Z5492 u22 22),Z1394,Z1394⟩,⟨Z2405,(R Z6690 u116 116),Z2405,Z2405⟩,⟨(R u121 Z3142 121),Z7465,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4850 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1564 27),Z5850,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2542,(R Z6812 u85 85),Z2542,Z2542⟩,⟨Z3271,(R (R Z7608 u85 85) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z7803,(R u1 Z40 1)⟩,⟨Z1002,(R Z5090 u22 22),Z1002,Z1002⟩,⟨(R u37 Z1883 37),Z6318,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2819,(R Z6978 u116 116),Z2819,Z2819⟩⟩,⟨⟨Z475,Z3816,Z475,Z475⟩,⟨Z1238,Z5399,Z1238,Z1238⟩,⟨(R u44 Z2239 44),Z6530,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2935 121),Z7264,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z4757 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u91 Z1429 91),Z5533,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2433 u103 103),Z6722,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3182,(R Z7493 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4900 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1608,Z5974,Z1608,Z1608⟩,⟨(R Z2641 u116 116),Z6831,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3290,Z7654,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z7834,(R u65 Z116 65)⟩,⟨(R Z1040 u116 116),Z5146,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z6372,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨(R Z2856 u103 103),Z7011,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z499,Z3866,Z499,Z499⟩,⟨Z1307,(R Z5424 u22 22),Z1307,Z1307⟩,⟨(R Z2325 u77 77),Z6600,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2975 121),Z7291,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z685,(R (R Z4791 u8 8) u72 72),Z685,Z685⟩,⟨Z1504,Z5649,Z1504,Z1504⟩,⟨Z2449,Z6759,Z2449,Z2449⟩,⟨Z3204,Z7537,Z3204,Z3204⟩⟩,⟨⟨Z830,Z4945,Z830,Z830⟩,⟨Z1644,(R Z6015 u116 116),Z1644,Z1644⟩,⟨(R u36 Z2659 36),(R Z6859 u116 116),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3312,(R Z7684 u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3644,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1142 u85 85),Z5192,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2130 44),(R (R Z6434 u85 85) u116 116),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2872,Z7196,Z2872,Z2872⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z5460 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,Z6622,Z2368,Z2368⟩,⟨(R u44 Z3066 44),Z7438,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z717,(R (R (R Z4812 u8 8) u22 22) u72 72),Z717,Z717⟩,⟨Z1541,Z5751,Z1541,Z1541⟩,⟨Z2481,Z6792,Z2481,Z2481⟩,⟨Z3246,(R Z7570 u85 85),Z3246,Z3246⟩⟩,⟨⟨Z914,Z5001,Z914,Z914⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6054,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),Z6881,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3372,Z7721,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3467,Z7785,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z967 91),Z5055,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1824 36),Z6202,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2794,Z6945,Z2794,Z2794⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3754,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1210,Z5341,Z1210,Z1210⟩,⟨(R u44 Z2227 44),Z6501,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2908 u116 116),Z7239,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z608,(R (R Z4738 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1399 27),(R Z5496 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2411,(R Z6700 u116 116),Z2411,Z2411⟩,⟨(R u121 Z3150 121),(R Z7475 u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z780,(R (R Z4857 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1572 27),Z5854,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R Z6816 u85 85),Z2574,Z2574⟩,⟨Z3275,(R (R Z7619 u85 85) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7807,(R u65 Z63 65)⟩,⟨Z1013,(R Z5100 u22 22),Z1013,Z1013⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6336 u116 116),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2829,Z6987,Z2829,Z2829⟩⟩,⟨⟨Z482,Z3822,Z482,Z482⟩,⟨(R Z1248 u72 72),Z5403,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6571,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2939 121),Z7269,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u13 Z673 13),(R (R Z4763 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u13 Z1455 13),Z5572,(R u13 Z1455 13),(R u13 Z1455 13)⟩,⟨Z2437,(R Z6727 u116 116),Z2437,Z2437⟩,⟨Z3188,Z7506,Z3188,Z3188⟩⟩,⟨⟨Z810,Z4904,Z810,Z810⟩,⟨Z1621,Z5984,Z1621,Z1621⟩,⟨Z2646,Z6836,Z2646,Z2646⟩,⟨Z3295,Z7662,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R Z7838 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1066 u5 5) u22 22),Z5173,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),(R Z6388 u116 116),(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨Z2860,Z7015,Z2860,Z2860⟩⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,⟨Z1330,(R Z5436 u22 22),Z1330,Z1330⟩,⟨(R Z2350 u38 38),Z6608,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2979 121),(R Z7414 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z689,(R (R Z4796 u8 8) u72 72),Z689,Z689⟩,⟨Z1512,Z5703,Z1512,Z1512⟩,⟨(R u44 Z2453 44),Z6763,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3208,Z7543,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z859 65),Z4949,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1648,Z6019,Z1648,Z1648⟩,⟨(R u36 Z2663 36),Z6869,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3316,(R Z7701 u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3668,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1146 u85 85),Z5294,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u98 Z2160 98),(R Z6446 u85 85),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2876,Z7200,Z2876,Z2876⟩⟩,⟨⟨(R u91 Z555 91),Z4095,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z5473 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),Z6626,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7442,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z721 u77 77),(R (R Z4827 u8 8) u72 72),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1545,Z5798,Z1545,Z1545⟩,⟨Z2485,Z6797,Z2485,Z2485⟩,⟨Z3258,(R Z7579 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z922,Z5022,Z922,Z922⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6069,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2748 u85 85),Z6905,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3378,Z7725,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,Z7789,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z5062,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1828 36),(R Z6220 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2803 u102 102),(R Z6955 u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3776,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5356,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6510,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2914 57),(R Z7244 u116 116),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4744 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),(R Z5500 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,Z6708,Z2418,Z2418⟩,⟨Z3172,Z7480,Z3172,Z3172⟩⟩,⟨⟨Z787,(R (R Z4880 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1586 91),Z5870,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2587 98),Z6821,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3279,(R Z7624 u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3539,Z7811,(R u65 Z67 65)⟩,⟨Z1026,Z5125,Z1026,Z1026⟩,⟨(R u37 Z1969 37),Z6348,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2836,Z7001,Z2836,Z2836⟩⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,⟨(R Z1253 u72 72),Z5408,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 (R u13 Z2285 13) 37),Z6584,(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,⟨(R u121 Z2943 121),(R Z7283 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u13 Z677 13),(R (R Z4767 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R (R Z1494 u77 77) u85 85),Z5594,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u44 Z2441 44),Z6749,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3195,Z7513,Z3195,Z3195⟩⟩,⟨⟨Z819,Z4912,Z819,Z819⟩,⟨Z1626,Z5998,Z1626,Z1626⟩,⟨Z2651,Z6850,Z2651,Z2651⟩,⟨Z3302,Z7666,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z141,Z3602,(R Z7845 u116 116),Z141⟩,⟨Z1134,Z5177,Z1134,Z1134⟩,⟨(R u121 Z2100 121),Z6400,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2864,(R Z7027 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z509,Z3882,Z509,Z509⟩,⟨Z1347,(R Z5442 u22 22),Z1347,Z1347⟩,⟨(R Z2355 u38 38),Z6612,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7420 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z709,(R (R (R Z4801 u8 8) u22 22) u72 72),Z709,Z709⟩,⟨(R Z1521 u22 22),Z5735,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2464,Z6782,Z2464,Z2464⟩,⟨Z3219,Z7554,Z3219,Z3219⟩⟩,⟨⟨Z885,(R Z4958 u22 22),Z885,Z885⟩,⟨Z1652,Z6023,Z1652,Z1652⟩,⟨(R u36 Z2667 36),Z6873,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3325,Z7706,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3694,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1173 u7 7),(R Z5314 u22 22),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z2166 u108 108),Z6462,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2887,Z7207,Z2887,Z2887⟩⟩,⟨⟨(R u44 Z569 44),Z4175,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u91 Z1385 91),(R Z5481 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,(R Z6660 u116 116),Z2382,Z2382⟩,⟨(R (R Z3103 u108 108) u116 116),Z7456,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u13 Z725 13),(R (R Z4838 u8 8) u72 72),(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1549,Z5820,Z1549,Z1549⟩,⟨(R u121 Z2516 121),(R Z6802 u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,(R Z7599 u85 85),Z3263,Z3263⟩⟩,⟨⟨Z927,Z5032,Z927,Z927⟩,⟨(R u36 Z1770 36),Z6078,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6911,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3415,(R Z7729 u116 116),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R Z7772 u116 116),(R u1 Z6 1)⟩,⟨Z934,Z5041,Z934,Z934⟩,⟨Z1811,Z6092,Z1811,Z1811⟩,⟨Z2781,Z6935,Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3743,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1184 71),(R Z5321 u22 22),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2217 u108 108),(R Z6480 u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2895,(R Z7219 u85 85),Z2895,Z2895⟩⟩,⟨⟨(R u44 Z583 44),Z4667,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),(R Z5488 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2402,(R Z6674 u116 116),Z2402,Z2402⟩,⟨(R u121 Z3136 121),Z7462,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z758 71),(R (R Z4846 u8 8) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1558 27),Z5847,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2532 121),(R Z6807 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,(R Z7604 u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7794,(R u1 Z36 1)⟩,⟨Z995,Z5084,Z995,Z995⟩,⟨(R u37 Z1879 37),Z6314,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2813,Z6973,Z2813,Z2813⟩⟩,⟨⟨(R Z455 u77 77),Z3811,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1231,Z5371,Z1231,Z1231⟩,⟨(R u44 Z2236 44),Z6522,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2932 121),(R Z7261 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z4752 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u91 Z1426 91),(R Z5507 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2429 u103 103),(R Z6718 u85 85),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3179,Z7486,Z3179,Z3179⟩⟩,⟨⟨Z800,(R (R Z4892 u8 8) u72 72),Z800,Z800⟩,⟨(R u91 Z1597 91),Z5962,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2618,Z6827,Z2618,Z2618⟩,⟨Z3284,(R Z7639 u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z7816,Z88⟩,⟨(R Z1037 u116 116),Z5143,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u36 Z2017 36),Z6369,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨Z2850,Z7007,Z2850,Z2850⟩⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5415,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),Z6594,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),(R Z7288 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z682,(R (R Z4786 u8 8) u72 72),Z682,Z682⟩,⟨Z1500,Z5634,Z1500,Z1500⟩,⟨(R u44 Z2446 44),Z6755,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3201,Z7534,Z3201,Z3201⟩⟩,⟨⟨(R Z827 u72 72),(R Z4937 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1635,Z6012,Z1635,Z1635⟩,⟨Z2656,Z6855,Z2656,Z2656⟩,⟨Z3309,(R Z7678 u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z175,Z3615,Z7852,Z175⟩,⟨Z1139,Z5189,Z1139,Z1139⟩,⟨Z2117,(R Z6420 u85 85),Z2117,Z2117⟩,⟨Z2869,(R Z7033 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z534,Z3891,Z534,Z534⟩,⟨Z1356,(R Z5457 u22 22),Z1356,Z1356⟩,⟨Z2362,Z6619,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7431,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z714,(R (R (R Z4809 u8 8) u22 22) u72 72),Z714,Z714⟩,⟨Z1536,Z5748,Z1536,Z1536⟩,⟨Z2475,(R Z6789 u116 116),Z2475,Z2475⟩,⟨Z3240,(R Z7563 u116 116),Z3240,Z3240⟩⟩,⟨⟨(R Z909 u22 22),Z4980,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1657,Z6046,Z1657,Z1657⟩,⟨(R u37 Z2710 37),(R Z6878 u116 116),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3353,Z7711,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3447,Z7782,(R u1 Z15 1)⟩,⟨(R u27 Z944 27),Z5051,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6190,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2788,Z6941,Z2788,Z2788⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3749,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1201,(R Z5326 u22 22),Z1201,Z1201⟩,⟨(R u44 Z2224 44),Z6492,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2905,Z7230,Z2905,Z2905⟩⟩,⟨⟨Z602,(R (R Z4735 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1395 27),(R Z5493 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,(R Z6694 u116 116),Z2406,Z2406⟩,⟨(R u121 Z3143 121),Z7466,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4852 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1565 27),Z5851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2554,(R Z6813 u85 85),Z2554,Z2554⟩,⟨Z3272,(R Z7609 u85 85),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3508,(R Z7804 u116 116),(R u1 Z41 1)⟩,⟨Z1005,(R Z5091 u22 22),Z1005,Z1005⟩,⟨(R u37 Z1885 37),Z6319,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z6983,Z2824,Z2824⟩⟩,⟨⟨Z479,Z3817,Z479,Z479⟩,⟨Z1240,Z5400,Z1240,Z1240⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6532,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2936 121),Z7266,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),(R (R Z4759 u8 8) u72 72),(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u91 Z1430 91),Z5535,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2434 u103 103),Z6723,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3183,(R (R Z7497 u85 85) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z804,(R (R Z4901 u8 8) u72 72),Z804,Z804⟩,⟨Z1614,Z5976,Z1614,Z1614⟩,⟨(R Z2642 u116 116),Z6833,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3291,Z7655,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7835,(R u65 Z117 65)⟩,⟨(R Z1041 u116 116),Z5165,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),Z6378,(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z2857 u103 103),(R Z7012 u116 116),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z500,Z3868,Z500,Z500⟩,⟨Z1324,(R Z5427 u22 22),Z1324,Z1324⟩,⟨Z2329,Z6605,Z2329,Z2329⟩,⟨(R u121 Z2976 121),Z7403,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z686,(R (R Z4793 u8 8) u72 72),Z686,Z686⟩,⟨Z1506,Z5659,Z1506,Z1506⟩,⟨Z2450,(R Z6760 u116 116),Z2450,Z2450⟩,⟨Z3205,Z7540,Z3205,Z3205⟩⟩,⟨⟨(R u1 Z836 1),Z4946,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1645,(R Z6016 u116 116),Z1645,Z1645⟩,⟨Z2660,Z6860,Z2660,Z2660⟩,⟨Z3313,Z7697,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3661,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1143 u85 85),Z5228,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u98 Z2148 98),(R (R Z6436 u85 85) u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2873,Z7197,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3999 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z5461 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,Z6623,Z2371,Z2371⟩,⟨(R u44 Z3069 44),Z7439,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z718 u77 77),(R (R Z4814 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1542,Z5752,Z1542,Z1542⟩,⟨(R Z2482 u108 108),(R Z6793 u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3247,(R Z7572 u85 85),Z3247,Z3247⟩⟩,⟨⟨Z916,Z5005,Z916,Z916⟩,⟨(R u98 Z1758 98),Z6058,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u101 Z2734 101),Z6882,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3373,Z7722,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,Z7786,(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z5056,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u36 Z1825 36),Z6204,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2797,Z6947,Z2797,Z2797⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3755,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1219,Z5348,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6502,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2909,Z7240,Z2909,Z2909⟩⟩,⟨⟨Z612,(R (R Z4739 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1401 27),(R Z5497 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2412,Z6702,Z2412,Z2412⟩,⟨Z3155,Z7476,Z3155,Z3155⟩⟩,⟨⟨Z781,(R (R Z4858 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1580 91),Z5857,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2577 98),(R Z6817 u85 85),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3276,(R Z7620 u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R Z7808 u116 116),(R u65 Z64 65)⟩,⟨Z1016,(R Z5101 u22 22),Z1016,Z1016⟩,⟨(R u37 Z1959 37),Z6338,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2830,Z6989,Z2830,Z2830⟩⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨(R Z1250 u72 72),Z5404,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2246 44),Z6572,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2940 121),Z7270,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u13 Z674 13),(R (R Z4764 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u13 Z1461 13),Z5574,(R u13 Z1461 13),(R u13 Z1461 13)⟩,⟨Z2438,Z6728,Z2438,Z2438⟩,⟨Z3192,Z7507,Z3192,Z3192⟩⟩,⟨⟨Z813,Z4905,Z813,Z813⟩,⟨Z1622,Z5986,Z1622,Z1622⟩,⟨Z2648,Z6837,Z2648,Z2648⟩,⟨Z3299,(R Z7663 u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R Z7839 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1067 u5 5) u22 22),Z5174,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨Z2086,Z6390,Z2086,Z2086⟩,⟨Z2861,Z7022,Z2861,Z2861⟩⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,⟨Z1331,(R Z5439 u22 22),Z1331,Z1331⟩,⟨(R Z2351 u38 38),Z6609,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2980 121),(R Z7415 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z690,(R (R Z4797 u8 8) u72 72),Z690,Z690⟩,⟨Z1513,Z5730,Z1513,Z1513⟩,⟨(R u44 Z2454 44),Z6779,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3209,Z7544,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z866 65),(R Z4953 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,Z6020,Z1649,Z1649⟩,⟨(R u36 Z2664 36),(R Z6870 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3317,Z7702,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z1147,Z5307,Z1147,Z1147⟩,⟨(R u98 Z2161 98),(R Z6448 u85 85),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2877,Z7201,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z557 91),(R Z4131 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z5474 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u102 102),Z6627,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3100 u116 116),Z7443,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4831 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1546,Z5799,Z1546,Z1546⟩,⟨(R Z2486 u108 108),Z6798,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3259,(R Z7580 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z924,Z5025,Z924,Z924⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6070,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2753,Z6906,Z2753,Z2753⟩,⟨Z3380,Z7726,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3473,Z7790,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z5066,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6222,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2804 u102 102),(R Z6962 u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3784,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5361,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6512,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2915 57),Z7247,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4747 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),(R Z5503 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,Z6710,Z2420,Z2420⟩,⟨Z3173,Z7481,Z3173,Z3173⟩⟩,⟨⟨Z789,(R (R Z4885 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1590 91),Z5871,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2589 u116 116),Z6823,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3280,(R Z7626 u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3545,(R Z7812 u116 116),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1027,Z5131,Z1027,Z1027⟩,⟨(R u37 Z1970 37),(R Z6350 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,Z7003,Z2839,Z2839⟩⟩,⟨⟨Z489,Z3835,Z489,Z489⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5409,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 (R u13 Z2291 13) 37),(R Z6586 u116 116),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R u121 Z2944 121),Z7284,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u13 Z678 13),(R (R Z4770 u8 8) u72 72),(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R Z1495 u85 85),Z5601,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2442 44),Z6750,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3196,Z7514,Z3196,Z3196⟩⟩,⟨⟨Z822,Z4914,Z822,Z822⟩,⟨Z1628,Z5999,Z1628,Z1628⟩,⟨Z2652,Z6851,Z2652,Z2652⟩,⟨Z3303,Z7673,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z149,Z3603,Z7846,Z149⟩,⟨Z1135,Z5179,Z1135,Z1135⟩,⟨(R u121 Z2102 121),(R Z6402 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2865,Z7029,Z2865,Z2865⟩⟩,⟨⟨Z510,Z3883,Z510,Z510⟩,⟨Z1349,(R Z5443 u22 22),Z1349,Z1349⟩,⟨Z2356,(R Z6614 u116 116),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7422 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z710,(R (R (R Z4802 u8 8) u22 22) u72 72),Z710,Z710⟩,⟨(R Z1524 u22 22),Z5736,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2465,Z6784,Z2465,Z2465⟩,⟨Z3232,(R Z7557 u116 116),Z3232,Z3232⟩⟩,⟨⟨Z898,(R Z4959 u22 22),Z898,Z898⟩,⟨Z1653,Z6026,Z1653,Z1653⟩,⟨Z2700,(R Z6874 u116 116),Z2700,Z2700⟩,⟨Z3326,Z7707,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3696,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1174 u7 7),(R Z5315 u22 22),(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2170,Z6464,Z2170,Z2170⟩,⟨Z2888,Z7209,Z2888,Z2888⟩⟩,⟨⟨Z570,Z4187,Z570,Z570⟩,⟨(R u91 Z1387 91),(R Z5483 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,Z6666,Z2388,Z2388⟩,⟨(R u57 Z3106 57),(R Z7457 u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z4842 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1550,Z5822,Z1550,Z1550⟩,⟨(R u121 Z2519 121),Z6803,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R Z7600 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z930,Z5033,Z930,Z930⟩,⟨(R u36 Z1771 36),Z6082,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6913 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3417,Z7730,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,Z7773,(R u1 Z7 1)⟩,⟨Z935,Z5042,Z935,Z935⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6094,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2783,Z6937,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3745,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1193 71),(R Z5322 u22 22),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2219 u108 108),Z6482,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2899,(R Z7221 u85 85),Z2899,Z2899⟩⟩,⟨⟨Z592,Z4715,Z592,Z592⟩,⟨(R u91 Z1392 91),(R Z5490 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2403,Z6682,Z2403,Z2403⟩,⟨(R u121 Z3137 121),Z7463,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u71 Z759 71),(R (R Z4847 u8 8) u72 72),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1559 27),Z5848,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2537 u97 97),(R Z6809 u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3269,(R Z7606 u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z7795,(R u1 Z37 1)⟩,⟨Z996,Z5085,Z996,Z996⟩,⟨(R u37 Z1880 37),Z6316,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2815,Z6974,Z2815,Z2815⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1234,Z5372,Z1234,Z1234⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6524,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2933 121),Z7262,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u91 Z1427 91),(R Z5508 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2430 u103 103),Z6719,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3180,Z7487,Z3180,Z3180⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4898 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z5970,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,Z6828,Z2632,Z2632⟩,⟨Z3285,Z7640,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,Z7817,(R u1 Z92 1)⟩,⟨(R Z1038 u116 116),Z5144,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2019,Z6370,Z2019,Z2019⟩,⟨(R Z2853 u103 103),Z7008,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5417,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),Z6596,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R Z7289 u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z683,(R (R Z4787 u8 8) u72 72),Z683,Z683⟩,⟨Z1501,Z5647,Z1501,Z1501⟩,⟨(R u44 Z2447 44),Z6756,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3202,(R Z7535 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R Z828 u72 72),Z4940,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,(R Z6013 u116 116),Z1641,Z1641⟩,⟨(R u36 Z2657 36),Z6857,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3310,(R Z7682 u116 116),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z181,Z3619,Z181,Z181⟩,⟨Z1140,Z5190,Z1140,Z1140⟩,⟨(R u44 Z2118 44),(R Z6426 u85 85),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2870,Z7193,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3975 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1357,(R Z5458 u22 22),Z1357,Z1357⟩,⟨Z2365,Z6620,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7435,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z715,(R (R (R Z4810 u8 8) u22 22) u72 72),Z715,Z715⟩,⟨Z1537,Z5749,Z1537,Z1537⟩,⟨Z2476,Z6790,Z2476,Z2476⟩,⟨Z3241,Z7565,Z3241,Z3241⟩⟩,⟨⟨Z910,Z4989,Z910,Z910⟩,⟨Z1658,(R Z6050 u85 85),Z1658,Z1658⟩,⟨(R u37 Z2716 37),(R Z6879 u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3355,Z7718,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,(R Z7783 u116 116),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z5052,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6198,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2790,(R Z6942 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3750,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1206,Z5334,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6498,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R Z2906 u116 116),Z7232,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z603,(R (R (R Z4736 u8 8) u22 22) u72 72),Z603,Z603⟩,⟨(R u27 Z1396 27),(R Z5494 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2407,(R Z6696 u116 116),Z2407,Z2407⟩,⟨(R u121 Z3144 121),Z7467,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R (R Z4855 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1566 27),Z5852,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2565 u34 34),(R (R Z6814 u85 85) u116 116),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3273,(R Z7610 u85 85),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z7805,(R u1 Z43 1)⟩,⟨Z1007,(R Z5095 u22 22),Z1007,Z1007⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6320,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2827,Z6984,Z2827,Z2827⟩⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨Z1242,Z5401,Z1242,Z1242⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6569,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2937 121),Z7267,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,(R (R Z4761 u8 8) u72 72),Z671,Z671⟩,⟨Z1446,Z5536,Z1446,Z1446⟩,⟨Z2435,Z6725,Z2435,Z2435⟩,⟨Z3184,Z7503,Z3184,Z3184⟩⟩,⟨⟨Z806,(R (R Z4902 u8 8) u72 72),Z806,Z806⟩,⟨Z1617,(R Z5978 u85 85),Z1617,Z1617⟩,⟨(R Z2644 u116 116),Z6834,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3292,(R Z7656 u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,Z7836,(R u65 Z118 65)⟩,⟨(R (R Z1063 u5 5) u22 22),Z5168,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),Z6382,(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z2858 u103 103),Z7013,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z501,Z3873,Z501,Z501⟩,⟨Z1328,(R Z5431 u22 22),Z1328,Z1328⟩,⟨Z2339,Z6606,Z2339,Z2339⟩,⟨(R u121 Z2977 121),Z7406,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z687,(R (R Z4794 u8 8) u72 72),Z687,Z687⟩,⟨Z1507,Z5661,Z1507,Z1507⟩,⟨Z2451,Z6761,Z2451,Z2451⟩,⟨Z3206,Z7541,Z3206,Z3206⟩⟩,⟨⟨(R u1 Z842 1),Z4947,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1646,Z6017,Z1646,Z1646⟩,⟨(R u36 Z2661 36),Z6861,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3314,Z7699,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3663,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1144 u85 85),Z5243,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2150,(R Z6440 u85 85),Z2150,Z2150⟩,⟨Z2874,(R Z7198 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4035 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R Z5462 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,Z6624,Z2374,Z2374⟩,⟨(R u44 Z3072 44),(R Z7440 u116 116),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z719 u77 77),(R (R Z4822 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1543,Z5789,Z1543,Z1543⟩,⟨(R Z2483 u108 108),Z6794,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3251,(R (R Z7574 u85 85) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z920,Z5011,Z920,Z920⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6066,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u101 Z2738 101),Z6883,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3375,(R Z7723 u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R Z7787 u116 116),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),(R Z5058 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6212,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2800 u102 102),Z6950,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,⟨(R (R Z1222 u8 8) u22 22),Z5350,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 Z2229 44),Z6503,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2910 u116 116),Z7242,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4740 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1402 27),(R Z5498 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,Z6704,Z2414,Z2414⟩,⟨Z3158,Z7478,Z3158,Z3158⟩⟩,⟨⟨Z783,(R (R Z4878 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1584 91),Z5863,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2584 98),Z6818,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3277,(R Z7622 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3524,Z7809,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1018,Z5123,Z1018,Z1018⟩,⟨(R u37 Z1960 37),Z6340,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2833,Z6990,Z2833,Z2833⟩⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,⟨(R Z1251 u72 72),Z5405,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2276,Z6578,Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z7271,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u13 Z675 13),(R (R Z4765 u8 8) u72 72),(R u13 Z675 13),(R u13 Z675 13)⟩,⟨(R u13 Z1467 13),Z5576,(R u13 Z1467 13),(R u13 Z1467 13)⟩,⟨Z2439,Z6729,Z2439,Z2439⟩,⟨Z3193,(R Z7508 u116 116),Z3193,Z3193⟩⟩,⟨⟨Z815,(R Z4906 u22 22),Z815,Z815⟩,⟨Z1623,Z5994,Z1623,Z1623⟩,⟨Z2649,Z6838,Z2649,Z2649⟩,⟨Z3300,Z7664,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,Z7840,(R u65 Z129 65)⟩,⟨Z1132,Z5175,Z1132,Z1132⟩,⟨(R u121 Z2093 121),Z6394,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2862,(R Z7023 u116 116),Z2862,Z2862⟩⟩,⟨⟨Z507,Z3880,Z507,Z507⟩,⟨Z1344,(R Z5440 u22 22),Z1344,Z1344⟩,⟨(R Z2353 u38 38),Z6610,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2981 121),(R Z7418 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z691,(R (R Z4798 u8 8) u72 72),Z691,Z691⟩,⟨Z1516,Z5732,Z1516,Z1516⟩,⟨Z2455,(R Z6780 u85 85),Z2455,Z2455⟩,⟨Z3210,Z7545,Z3210,Z3210⟩⟩,⟨⟨(R Z878 u85 85),(R Z4955 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,Z6021,Z1650,Z1650⟩,⟨Z2665,Z6871,Z2665,Z2665⟩,⟨Z3321,Z7703,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3689,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1148,Z5308,Z1148,Z1148⟩,⟨Z2162,Z6450,Z2162,Z2162⟩,⟨Z2878,Z7203,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z558 91),Z4147,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R Z5477 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u102 102),Z6628,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3101 u108 108),Z7453,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z723,(R (R Z4834 u8 8) u72 72),Z723,Z723⟩,⟨Z1547,Z5811,Z1547,Z1547⟩,⟨(R Z2487 u108 108),Z6800,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3260,(R (R Z7584 u85 85) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z925,Z5026,Z925,Z925⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6071,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2758,Z6908,Z2758,Z2758⟩,⟨Z3412,(R Z7727 u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3475,(R Z7791 u116 116),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z5069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6224,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2805 u102 102),(R Z6963 u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3786,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5366,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 Z2233 44),Z6514,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2929 57),Z7257,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4748 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5504 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,Z6714,Z2421,Z2421⟩,⟨Z3174,Z7482,Z3174,Z3174⟩⟩,⟨⟨Z796,(R (R Z4886 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1591 91),Z5872,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6824,Z2594,Z2594⟩,⟨Z3281,(R (R Z7627 u85 85) u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R Z7813 u116 116),(R u65 Z69 65)⟩,⟨Z1029,Z5139,Z1029,Z1029⟩,⟨(R u37 Z1972 37),Z6354,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,Z7004,Z2841,Z2841⟩⟩,⟨⟨Z491,Z3837,Z491,Z491⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5410,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 (R u13 Z2294 13) 37),(R Z6588 u116 116),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨(R u121 Z2945 121),Z7285,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u13 Z679 13),(R (R Z4780 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R Z1496 u77 77),Z5604,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2443,(R Z6751 u85 85),Z2443,Z2443⟩,⟨Z3198,(R Z7518 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z824 u72 72),Z4920,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1629,Z6000,Z1629,Z1629⟩,⟨(R u36 Z2653 36),(R Z6852 u116 116),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3304,(R Z7674 u116 116),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3604,Z7847,(R u36 Z151 36)⟩,⟨Z1136,Z5183,Z1136,Z1136⟩,⟨(R u121 Z2106 121),(R Z6414 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2866,Z7030,Z2866,Z2866⟩⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,⟨Z1350,(R Z5447 u22 22),Z1350,Z1350⟩,⟨Z2358,(R Z6616 u116 116),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7426,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z711,(R (R (R Z4804 u8 8) u22 22) u72 72),Z711,Z711⟩,⟨(R Z1525 u22 22),Z5737,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2469,Z6785,Z2469,Z2469⟩,⟨Z3233,Z7558,Z3233,Z3233⟩⟩,⟨⟨(R Z904 u22 22),(R Z4962 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1654,Z6028,Z1654,Z1654⟩,⟨(R u37 Z2703 37),Z6875,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3339,(R Z7708 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z290,Z3703,Z290,Z290⟩,⟨(R u71 Z1180 71),(R Z5316 u22 22),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2175 44),Z6470,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2889,(R Z7211 u116 116),Z2889,Z2889⟩⟩,⟨⟨Z576,Z4299,Z576,Z576⟩,⟨(R u91 Z1388 91),(R Z5484 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,Z6669,Z2389,Z2389⟩,⟨(R u57 Z3112 57),Z7458,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u13 Z737 13),(R (R Z4843 u8 8) u72 72),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1551,Z5832,Z1551,Z1551⟩,⟨(R u121 Z2523 121),Z6804,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,(R (R Z7601 u85 85) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z931,Z5035,Z931,Z931⟩,⟨(R u36 Z1773 36),(R Z6086 u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6916,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3418,Z7732,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41950 ok41950)
