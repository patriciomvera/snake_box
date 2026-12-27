import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s31338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 11342766243) (lf 9372081002112122585152) (lf 11342766243) (lf 11342766243)) (node (lf 7449731087) (lf 990869992474640398) (lf 7449731087) (lf 7449731087)) (node (lf 17248952557) (lf 738675004505620506) (lf 17248952557) (lf 17248952557))) (node (node (lf 95668115988614) (lf 7822203197156533583896) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060943) (lf 135804585312350) (lf 61026184060943) (lf 61026184060943)) (node (lf 16846151899) (lf 1071978766232567902) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 990882084149395492) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349909) (lf 1035923582276649006) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 846758097833058324) (lf 1368215) (lf 1368215)) (node (lf 1153045214564941984) (lf 9445579719443640451084) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590897) (lf 1071984269562069086) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122608365609119) (lf 8264925063722461151272) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 103366105989168) (lf 139101174472861) (lf 139101174472861)) (node (lf 1958123) (lf 8707854072781503954958) (lf 1958123) (lf 1958123)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3473779) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 9150666047623862812768) (lf 128104447402149) (lf 128104447402149)) (node (lf 696341) (lf 1153002877595156500) (lf 696341) (lf 696341)) (node (lf 2056371) (lf 8191345245313766752282) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 8855401009271242670104) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 140754065358976) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103322218709) (lf 1044913188270882828) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419804) (lf 1153049058962571300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 102815008792731) (lf 1008911880117026880) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 846761400327438362) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382426148) (lf 6051198666989325418510) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304358969537)) (node (node (lf 53330676293663) (lf 8265006130714777223212) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 140754065293360) (lf 8523341871) (lf 8523341871)) (node (lf 132507057873069) (lf 8191048004439824875540) (lf 132507057873069) (lf 132507057873069)) (lf 3473719))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 15772115107) (lf 78074452795406) (lf 15772115107) (lf 15772115107)) (node (lf 5839167513) (lf 127554087354400) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 8191093047033168429088) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136283283) (lf 1080950782457413662) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 1062947927746248716) (lf 1482805) (lf 1482805)) (node (lf 140202833862875) (lf 8191048000041778364428) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664395965) (lf 1062971565098647600) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 1144037461124431968) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845856923) (lf 135800423841824) (lf 16845856923) (lf 16845856923)) (node (lf 131407277777123) (lf 9445426598155821203470) (lf 131407277777123) (lf 131407277777123)) (lf 3162371)) (node (node (lf 123708011454617) (lf 9298023799943902789678) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010401) (lf 1071977669606621276) (lf 35738222010401) (lf 35738222010401)) (node (lf 110621361578709332567834670) (lf 846758097833033748) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3293509))) (node (node (node (lf 1155085) (lf 810733705034629144) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 98417297653796) (lf 59927477723149) (lf 59927477723149)) (node (lf 991257) (lf 129751499767856) (lf 991257) (lf 991257)) (node (lf 2039929) (lf 9445579730438756728864) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 837764099160358956) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 1112510063769780238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8657838175) (lf 8191093036038052151308) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106334) (lf 8781650081564498575420) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414157133615890572) (lf 8855193846986918133790) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11658900736126696767532) (lf 1071955128343183392) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1117024664621465828) (lf 9445471634152094990350) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227925)) (node (node (lf 88255274414894044026257412) (lf 8855392024062220468288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620096901280) (lf 720652915320291340) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1974385) (lf 8707863083279293595668) (lf 1974385) (lf 1974385)) (lf 3293533)))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 8855446078252865290324) (lf 11745419427) (lf 11745419427)) (node (lf 12470404365078758055954) (lf 1071934785767456782) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1007667) (lf 846761396367917082) (lf 1007667) (lf 1007667))) (node (node (lf 1155209) (lf 7822257240352062128152) (lf 1155209) (lf 1155209)) (node (lf 12819226767) (lf 16577790088) (lf 12819226767) (lf 12819226767)) (node (lf 9224371956933029675162) (lf 140753058726016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 1071946878650023972) (lf 17114816699) (lf 17114816699))) (node (node (lf 720660063086346376) (lf 1144009973333737518) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515577) (lf 1062930883168067604) (lf 1515577) (lf 1515577)) (node (lf 15504023779) (lf 8781641047976964751372) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 1071986469256413292) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122606218076303) (lf 8265096200508301541416) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 135804450734128) (lf 139100905906333) (lf 139100905906333)) (node (lf 68726792478821) (lf 8707863079980758712334) (lf 68726792478821) (lf 68726792478821)) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 9372063005305799114848) (lf 128104447385737) (lf 128104447385737)) (node (lf 134155184283858) (lf 846761401468289050) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056518695862450) (lf 9445723842328297963546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801122323) (lf 9298167903037351002136) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333678124) (lf 1112473779751305228) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1008927827197329564) (lf 5903624713299868942348) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224768189) (lf 990895278289027120) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 120409073901723) (lf 1135012669683630144) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 1062934181702950938) (lf 16711622825) (lf 16711622825)) (node (lf 134706081112293) (lf 8191020979543525720078) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751841)) (node (node (lf 1297089473536073758) (lf 9371810775139363586092) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953575583) (lf 1112511166368432188) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399416036) (lf 9445426601454356086804) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 128655344107682) (lf 98416223911956) (lf 128655344107682) (lf 128655344107682)) (node (lf 991319) (lf 90169080676388) (lf 991319) (lf 991319)) (node (lf 16980549813) (lf 9445471644047699640352) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190661) (lf 774711505353801768) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568007182266614972436) (lf 666610813599121422) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610245099679) (lf 6051252709085342334988) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345000124) (lf 130857453862960) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 1135032460892930148) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026797) (lf 990879885126164512) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911075) (lf 8117288046444081840142) (lf 16040911075) (lf 16040911075)) (lf 3195149)) (node (node (lf 11208532131) (lf 8264979113515059462196) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 129757942800492) (lf 70922862469153) (lf 70922862469153)) (node (lf 110621361574202983892762670) (lf 1062930883168043028) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3244363))) (node (node (node (lf 1206988890263601156) (lf 1008892088639291416) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992653) (lf 12013600816) (lf 12684992653) (lf 12684992653)) (node (lf 6241869907) (lf 999902480496836668) (lf 6241869907) (lf 6241869907)) (node (lf 141303956185273) (lf 8781641058972081029152) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642899) (lf 1026915283510263852) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 1071955127135223822) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510321697) (lf 846753699786522636) (lf 6510321697) (lf 6510321697)) (node (lf 9408965512754617893054) (lf 1153049060573184060) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022421519) (lf 8412490003615593103390) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 98417296932900) (lf 106115557187741) (lf 106115557187741)) (node (lf 1117024664621465768) (lf 127552878673934) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162395)) (node (node (lf 99517413531813) (lf 8265105220901695832128) (lf 99517413531813) (lf 99517413531813)) (node (lf 1884374) (lf 990868892963012620) (lf 1884374) (lf 1884374)) (node (lf 70926084186161) (lf 1153049057888829460) (lf 70926084186161) (lf 70926084186161)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 9150666041026793046100) (lf 15503515783) (lf 15503515783)) (node (lf 14698602707) (lf 738671711876317204) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 1062934181702926362) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 9298023787849274884120) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 135805524836460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567305453124927572) (lf 5460875833932270125068) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 2072701) (lf 9445579732637779984420) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635262088) (lf 864793393506025530) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639541) (lf 1112519959777230868) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 1062977064804384780) (lf 15504007331) (lf 15504007331)) (lf 116061638510497148122693696)) (node (node (lf 7010483411371519295630) (lf 9150368781461153497132) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808193998979228) (lf 15570722864) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68727060930605) (lf 1071984264193359886) (lf 68727060930605) (lf 68727060930605)) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 9372081032898448162936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134155184283796) (lf 1062934183582466074) (lf 134155184283796) (lf 134155184283796)) (node (lf 8121131061) (lf 1071984264998666266) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981044251920580612) (lf 9372026936926361485336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 434227) (lf 1112479277309526028) (lf 434227) (lf 434227)) (node (lf 1826911) (lf 1044916486805815308) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 1071960072789655600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 981886983818403986) (lf 1080980469271363668) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665754) (lf 1071941381091909658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008067021611234) (lf 9445399576558056931342) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956250817)) (node (node (lf 12953329823) (lf 8855446056262632734764) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 1071960072789655603) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399366828) (lf 8191075026037589147668) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3309953) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 98416626565146) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120967253) (lf 127554355789860) (lf 8120967253) (lf 8120967253)) (node (lf 9298276040562678857908) (lf 127554086633504) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136283269) (lf 1008898685977493544) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 1112477078420455438) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008928926708973726) (lf 8191075021639542636556) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 2089087) (lf 1153052355081388080) (lf 2089087) (lf 2089087))) (node (node (lf 121506572181645) (lf 1135039057962696816) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 999887084515123232) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904835916005) (lf 8781370833098833657870) (lf 136904835916005) (lf 136904835916005)) (lf 3326221)) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744801) (lf 1071986461069115443) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203907735727) (lf 8707709960891962720276) (lf 140203907735727) (lf 140203907735727)) (lf 3227987))) (node (node (node (lf 43433863667727) (lf 7084261376612771282968) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 103363220791356) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376087579) (lf 1153024867827712060) (lf 6376087579) (lf 6376087579)) (node (lf 1121531563521933496) (lf 8781650066171335786528) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7895918115861830975622) (lf 1135001674567352364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 1153057303823384590) (lf 1515671) (lf 1515671)) (node (lf 123710025212065) (lf 1062926485121531916) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841377) (lf 1044957174105358428) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 34636696870927) (lf 8265006123018195828766) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 999889283538378788) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449960547) (lf 8117414147233648443406) (lf 7449960547) (lf 7449960547)) (lf 3326235)) (node (node (lf 8412526040113757855906) (lf 9150593972437638709312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 1071933686255829004) (lf 745551) (lf 745551)) (node (lf 132507192107241) (lf 6051252716781923729434) (lf 132507192107241) (lf 132507192107241)) (lf 3391845)))) (node (node (node (node (lf 89070240841860) (lf 3482023) (lf 89070240841860) (lf 89070240841860)) (node (lf 31339370061861) (lf 8855446079352376918102) (lf 31339370061861) (lf 31339370061861)) (node (lf 1744981) (lf 999880490264281108) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8191201130125690634266) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 9150539907251877609496) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 135805659054190) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890978005) (lf 639588116121894924) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492541) (lf 1044957170347261988) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10404368998033136959498) (lf 1080966175620202554) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 738675004706947098) (lf 12953526453) (lf 12953526453)) (node (lf 6778806309) (lf 9445795892225754628108) (lf 6778806309) (lf 6778806309)) (lf 141304359002353)) (node (node (lf 8191210140627843072142) (lf 9297969755648862617644) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 130853897093168) (lf 8523358271) (lf 8523358271)) (node (lf 13429788193594314407980) (lf 9445804900524521013262) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 12550774947) (lf 16577790003) (lf 12550774947) (lf 12550774947)) (node (lf 14967038103) (lf 87970057420832) (lf 14967038103) (lf 14967038103)) (node (lf 7852564565) (lf 9445804907121590779930) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657363) (lf 864778000343236638) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482931) (lf 1112510063635562508) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664186958) (lf 6051225687487578062860) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653501) (lf 1062970465587003440) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506840682651) (lf 1026943870812586080) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107355) (lf 806234503990509600) (lf 12685107355) (lf 12685107355)) (node (lf 1099008067021611172) (lf 8117261024846317568014) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506747171700928)) (node (node (lf 12953329821) (lf 9298239971626505338924) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 127558113525811) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 9445453623052120358932) (lf 69826572574767) (lf 69826572574767)) (lf 3547567))) (node (node (node (lf 756688309476966532) (lf 711654513232298008) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 98417029218336) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120868889) (lf 103363220308016) (lf 8120868889) (lf 8120868889)) (node (lf 2040055) (lf 8191201133424225517600) (lf 2040055) (lf 2040055))) (node (node (lf 7822230218758660702340) (lf 1134999475544096808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 135799215882254) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 9445453618654073847820) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 8781641074365243818044) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8117288054694580748428) (lf 1144052854287220860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810925) (lf 135805256597536) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835915945) (lf 8117306060842591354894) (lf 136904835915945) (lf 136904835915945)) (lf 3293455)) (node (node (lf 55528894308389) (lf 9298023806540972556346) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151800) (lf 1153052358504087662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1144046262788374758) (lf 1044956069761875988) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3178845))) (node (node (node (lf 9961593105864873598986) (lf 6420241640352802766872) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 135804451094620) (lf 1433647) (lf 1433647)) (node (lf 14832853203) (lf 1071977666720940124) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 8781713116566119088160) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954929301) (lf 954858788983832622) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466519) (lf 738671706172063764) (lf 1466519) (lf 1466519)) (node (lf 17248821469) (lf 8191201122429109239820) (lf 17248821469) (lf 17248821469)) (node (lf 70927023808577) (lf 1071984269427851356) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521357615255) (lf 8265096195010743402526) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 1062947929356861476) (lf 106115557138605) (lf 106115557138605)) (node (lf 16846266603) (lf 8781496933888400261134) (lf 16846266603) (lf 16846266603)) (lf 3211553)) (node (node (lf 8412526040113757855876) (lf 9298239982621621616704) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925339) (lf 720654014831919118) (lf 1925339) (lf 1925339)) (node (lf 16175194345) (lf 1044923084815204378) (lf 16175194345) (lf 16175194345)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 8265105231896812109908) (lf 11745435815) (lf 11745435815)) (node (lf 1974497) (lf 999877191729397774) (lf 1974497) (lf 1974497)) (node (lf 17248952553) (lf 6936714446720102334490) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171597) (lf 7822230218754297856024) (lf 1171597) (lf 1171597)) (node (lf 61027123585039) (lf 15570370611) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967070875) (lf 1153043559525384286) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 999889283538354212) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094446217) (lf 1080959578550435886) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023591) (lf 990873288056397844) (lf 2023591) (lf 2023591)) (node (lf 6913040483) (lf 8191345237617185357836) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 8781713150650979549278) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 87421577519247) (lf 7822284270745919422504) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 135802302988336) (lf 103915996946589) (lf 103915996946589)) (node (lf 1925347) (lf 8781641049076476379150) (lf 1925347) (lf 1925347)) (lf 3309861))) (node (node (node (lf 172037) (lf 3506547) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 9298240000213807661152) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241820693) (lf 720660611901685786) (lf 6241820693) (lf 6241820693)) (node (lf 1859795) (lf 1044956070164529178) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 9150548914451132366872) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 806222408020246540) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709890928797) (lf 8707502790911056789516) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 8781713118765142343716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120407194837147) (lf 1026926278626541632) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 990876586591281178) (lf 12953526425) (lf 12953526425)) (node (lf 130307766132963) (lf 666610813397794830) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904001)) (node (node (lf 53330676293657) (lf 8412580083304722071596) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 990895278289027123) (lf 8523341855) (lf 8523341855)) (node (lf 139104127639781) (lf 1044919785877618708) (lf 139104127639781) (lf 139104127639781)) (lf 3522871))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 102266259734690) (lf 98415821258766) (lf 102266259734690) (lf 102266259734690)) (node (lf 794711) (lf 1062937482117349408) (lf 794711) (lf 794711)) (node (lf 16712114357) (lf 1044925284241145888) (lf 16712114357) (lf 16712114357))) (node (node (lf 86321931657349) (lf 1116979579476443166) (lf 86321931657349) (lf 86321931657349)) (node (lf 33538661720085) (lf 1112518859728715788) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202833862871) (lf 1044919785340747788) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 1071978764487606320) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230797) (lf 1035953269090599012) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 846764694902824992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257891) (lf 6051252710184853962766) (lf 15638257891) (lf 15638257891)) (lf 3227907)) (node (node (lf 15101075617) (lf 8265096203806836424750) (lf 15101075617) (lf 15101075617)) (node (lf 35738221944865) (lf 1112519964609069148) (lf 35738221944865) (lf 35738221944865)) (node (lf 110620845065368920025317422) (lf 990873288056373268) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342661))) (node (node (node (lf 147335430619140) (lf 864776900563173400) (lf 147335430619140) (lf 147335430619140)) (node (lf 12684992677) (lf 90169081258020) (lf 12684992677) (lf 12684992677)) (node (lf 12691900407449786155032) (lf 130851011412016) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 13872528070710259515448) (lf 8191345248612301635616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893319) (lf 864785696924631084) (lf 10268893319) (lf 10268893319)) (node (lf 9002857884217955877012) (lf 999877188910473230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338081) (lf 1044925282898968588) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106302) (lf 9445732868219250393148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 6420241643651337650206) (lf 1302559) (lf 1302559)) (node (lf 11658900734477227950124) (lf 1112519960582537248) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9150666052579048063144) (lf 846754799298150414) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277077)) (node (node (lf 99517145063587) (lf 9150539929242110165056) (lf 99517145063587) (lf 99517145063587)) (node (lf 827477) (lf 738667313829806092) (lf 827477) (lf 827477)) (node (lf 70926084202605) (lf 8781650059574266019860) (lf 70926084202605) (lf 70926084202605)) (lf 3342685)))) (node (node (node (node (lf 9518673074317735018500) (lf 3211631) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15503515811) (lf 9150593983432754987092) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 1152999579060273166) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 990876586591256602) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319053) (lf 7822284261949826400280) (lf 1319053) (lf 1319053)) (node (lf 16040583343) (lf 129751499767859) (lf 16040583343) (lf 16040583343)) (node (lf 1810525) (lf 1071986462813962348) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 1153011673150652452) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635278484) (lf 837768497206870068) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543157) (lf 1062947928283119636) (lf 4362543157) (lf 4362543157)) (node (lf 15772459235) (lf 1044957168736649228) (lf 15772459235) (lf 15772459235)) (node (lf 70926621089857) (lf 1153051262549229676) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122608365592731) (lf 7084333445201925619756) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697964) (lf 122052099334192) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930565189677) (lf 8781650056275731136526) (lf 59930565189677) (lf 59930565189677)) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 9298276037806919712880) (lf 128105521160329) (lf 128105521160329)) (node (lf 120960574963860) (lf 990876589544407066) (lf 120960574963860) (lf 120960574963860)) (node (lf 2007157) (lf 1044957169676173338) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 9371954879332323426328) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678120) (lf 806232303625043980) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1135030266232520860) (lf 6051198665889813790732) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 999902477677985840) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 837756402579759250) (lf 1144019868938387520) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 1062947928685772826) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132901) (lf 1044916486940033038) (lf 130307766132901) (lf 130307766132901)) (lf 141304224751809)) (node (node (lf 10625756967207516225560) (lf 8265096202707324796972) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 127555965780019) (lf 17114341567) (lf 17114341567)) (node (lf 1080994218402152620) (lf 6051252713483388846100) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3277117))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 128655344124066) (lf 81372988235796) (lf 128655344124066) (lf 128655344124066)) (node (lf 712729) (lf 846766899026427940) (lf 712729) (lf 712729)) (node (lf 16443547861) (lf 846764694902800416) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 783718704608559144) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447589) (lf 693632411363393550) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612319) (lf 720652909414711308) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513899808129212) (lf 140753058660400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 1144039660147687524) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 990890335050367008) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 8191075022739054264334) (lf 16040911015) (lf 16040911015)) (lf 3244301)) (node (node (lf 1351843) (lf 9297996781644673400884) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 130857453862963) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507192090855) (lf 1071938082557001748) (lf 132507192090855) (lf 132507192090855)) (lf 3260747))) (node (node (node (lf 11611119757) (lf 1080949682677350424) (lf 11611119757) (lf 11611119757)) (node (lf 15906349229) (lf 16577003568) (lf 15906349229) (lf 15906349229)) (node (lf 8255152219) (lf 127555966402620) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315284712) (lf 9445723845626832846880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671546503) (lf 1035922482765021228) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 1152999578522771470) (lf 1515699) (lf 1515699)) (node (lf 70925010313249) (lf 990868890009862156) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105473) (lf 8781713131959281877052) (lf 2105473) (lf 2105473))) (node (node (lf 34636831121423) (lf 7084333437505344225310) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 846766893926080548) (lf 139101174472891) (lf 139101174472891)) (node (lf 1117024664621449384) (lf 1062927584633159694) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195163)) (node (node (lf 125906229502117) (lf 9150548936441364922432) (lf 125906229502117) (lf 125906229502117)) (node (lf 1753222) (lf 999876092217769996) (lf 1753222) (lf 1753222)) (node (lf 1657395039200723052) (lf 8781713109969049321492) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9298239993616737894484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134419) (lf 81372987654164) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1071941381091885082) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 7896161310237346398232) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 130851011412019) (lf 26941189365801) (lf 26941189365801)) (node (lf 1567320846489067610) (lf 5682236762817187397644) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889607277) (lf 1044956070835617828) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1269787) (lf 954865386053599290) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 1153002877057654804) (lf 4362543145) (lf 4362543145)) (node (lf 1053968771944571042) (lf 1071984264059142156) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 116061638510494949099438144)) (node (node (lf 8191075032088930599054) (lf 6862999537914772619308) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 129754385449008) (lf 1564735) (lf 1564735)) (node (lf 68726792429613) (lf 1153049057486176270) (lf 68726792429613) (lf 68726792429613)) (lf 3326257))) (node (node (node (lf 738671712145571973) (lf 3187075) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11745468579) (lf 135800423866400) (lf 11745468579) (lf 11745468579)) (node (lf 1761367) (lf 1071941382837223450) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 1153049058291482650) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981059645284720658) (lf 756691609286148126) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 483379) (lf 98415686320140) (lf 483379) (lf 483379)) (node (lf 69825498701903) (lf 8707529812508821061644) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224719069) (lf 1153024867290284080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 981886983952621714) (lf 1117009266290393172) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751532957909018) (lf 1071955127940530202) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1062977070778040484) (lf 5903651735997144842254) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141303956119745)) (node (node (lf 15100813471) (lf 9298167914032467279916) (lf 15100813471) (lf 15100813471)) (node (lf 12819226783) (lf 1071960077420576828) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 1044923084412551188) (lf 1957999) (lf 1957999)) (lf 3375425))) (node (node (node (lf 10268778629) (lf 116558702215179) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416805) (lf 84671523119130) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510256153) (lf 1062939681140604964) (lf 6510256153) (lf 6510256153)) (node (lf 991351) (lf 1062937480237809696) (lf 991351) (lf 991351))) (node (node (lf 6641530511650192507012) (lf 1026913084487008296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 738668407637180430) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144037465621479582) (lf 1044923083875680268) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023726687) (lf 8191345264005464424508) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121508719730837) (lf 1144046257217454192) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221977645) (lf 127554086658080) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108608659625) (lf 9445453619753585475598) (lf 128108608659625) (lf 128108608659625)) (lf 3162383)) (node (node (lf 1859747) (lf 8855446060660679245876) (lf 1859747) (lf 1859747)) (node (lf 141300197728417) (lf 1071986465699643500) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203773485287) (lf 8781496937186935144468) (lf 140203773485287) (lf 140203773485287)) (lf 3342675))) (node (node (node (lf 9961448981879698046982) (lf 7822131139562495524888) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130303739076749) (lf 120955406614579) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586587) (lf 999920072682881116) (lf 6107586587) (lf 6107586587)) (node (lf 1153058410315186360) (lf 1062977066146562080) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253401) (lf 1144008873822109740) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 693635709898276884) (lf 2023609) (lf 2023609)) (node (lf 17248821471) (lf 1071933684510490636) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841345) (lf 8707863122861712195676) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52228882915343) (lf 8412580075608140677150) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 999889285216452644) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255299691) (lf 8191201123528620867598) (lf 8255299691) (lf 8255299691)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 9298167925027583557696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 1152998479548645388) (lf 876623) (lf 876623)) (node (lf 141303419363565) (lf 720660605996105754) (lf 141303419363565) (lf 141303419363565)) (lf 3457381)))) (node (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 1333096278779019300) (lf 9150593984532266614870) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 761941) (lf 127553282048020) (lf 761941) (lf 761941)) (node (lf 2023603) (lf 8707709964190497603610) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 9298113859841822457880) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 140746616209459) (lf 62125695688745) (lf 62125695688745)) (node (lf 139103322218715) (lf 6936615359831718608908) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889361469) (lf 8781650068370359042084) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10404369013426501148682) (lf 1116994972639232058) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416622761) (lf 738675009270349850) (lf 12416622761) (lf 12416622761)) (node (lf 7852630117) (lf 9445804899425009385484) (lf 7852630117) (lf 7852630117)) (lf 141304359002337)) (node (node (lf 8191210140077751713934) (lf 7084387488397454164012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 135805658841136) (lf 4228341807) (lf 4228341807)) (node (lf 13429788191944845590572) (lf 693635709696950292) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 15772000419) (lf 135805658841139) (lf 15772000419) (lf 15772000419)) (node (lf 1108007568553951382) (lf 846764700003172384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 738678303040503840) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190675) (lf 954849992890810398) (lf 99516071190675) (lf 99516071190675)) (node (lf 1532083) (lf 999897532962947084) (lf 1532083) (lf 1532083)) (node (lf 105784551419033653416149022) (lf 693631311650439180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224522429) (lf 1071977664975962160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 1080987066341130336) (lf 86322065875085) (lf 86322065875085)) (node (lf 16845873339) (lf 738678307805233184) (lf 16845873339) (lf 16845873339)) (node (lf 1892455) (lf 1044919785474965518) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944)) (node (node (lf 15100813469) (lf 9372026947921477763116) (lf 15100813469) (lf 15100813469)) (node (lf 35738356260913) (lf 1062970470351863900) (lf 35738356260913) (lf 35738356260913)) (node (lf 69826438324271) (lf 738671705970737172) (lf 69826438324271) (lf 69826438324271)) (lf 3178821))) (node (node (node (lf 106507) (lf 756690509506084888) (lf 106507) (lf 106507)) (node (lf 33538124849165) (lf 87970058002464) (lf 33538124849165) (lf 33538124849165)) (node (lf 991329) (lf 120955406614576) (lf 991329) (lf 991329)) (node (lf 2089207) (lf 1044938478380875808) (lf 2089207) (lf 2089207))) (node (node (lf 7822230220957683957892) (lf 1144006674798854184) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 846754799298174990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338141) (lf 738667307924226060) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887647) (lf 9445723861019995635772) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8117414157133615939732) (lf 6420223629252828135454) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11658630518499585720364) (lf 1062947929088426016) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 136905372803301) (lf 8191093037137563779086) (lf 136905372803301) (lf 136905372803301)) (lf 3326223)) (node (node (lf 55528894341157) (lf 8265096210403906191418) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 639588122027474956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080995317913796782) (lf 8707854076080038838292) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3195229))) (node (node (node (lf 81605370723245044522893318) (lf 7084324427007554584600) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060967) (lf 122054918258739) (lf 61026184060967) (lf 61026184060967)) (node (lf 16846135515) (lf 1153042460013756508) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 9445795903220870905888) (lf 8523833403) (lf 8523833403))) (node (node (lf 84122774184073) (lf 963865988238589998) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564839) (lf 738671710735466516) (lf 1564839) (lf 1564839)) (node (lf 15101304993) (lf 1044938477038698508) (lf 15101304993) (lf 15101304993)) (node (lf 70927023743073) (lf 8781713149551467921500) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88521357615247) (lf 9150593953745941037086) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 1071946878650048548) (lf 106115557138589) (lf 106115557138589)) (node (lf 1941739) (lf 9445579720543152078862) (lf 1941739) (lf 1941739)) (lf 3244321)) (node (node (lf 3154452519) (lf 9372026958916594040896) (lf 3154452519) (lf 3154452519)) (node (lf 1917146) (lf 738668413341433870) (lf 1917146) (lf 1917146)) (node (lf 17248952559) (lf 8707583863400931000346) (lf 17248952559) (lf 17248952559)) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 9150548947436481200212) (lf 11342766215) (lf 11342766215)) (node (lf 1966304) (lf 127552879394830) (lf 1966304) (lf 1966304)) (node (lf 1153054011731837160) (lf 1044925283838492698) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171593) (lf 8264952076524132401176) (lf 1171593) (lf 1171593)) (node (lf 11745419407) (lf 15570722952) (lf 11745419407) (lf 11745419407)) (node (lf 14698569883) (lf 129757942448236) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 127554355068964) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715631349897) (lf 1116988375569465390) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 999880487445356564) (lf 2023575) (lf 2023575)) (node (lf 7181475939) (lf 1044956069225005068) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590849) (lf 9445795937305731367006) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122606218076311) (lf 8265006128515753967656) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905971885) (lf 120952453488688) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056427) (lf 9445723835731228196878) (lf 2056427) (lf 2056427)) (lf 3326245))) (node (node (node (lf 303109) (lf 3539315) (lf 303109) (lf 303109)) (node (lf 101716168319113) (lf 9372026976508780085344) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510330785941) (lf 738675010411200538) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 8707854079378573721626) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 8855446045267516456984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 1112467182681440268) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103322218653) (lf 8781289767206029213708) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 9445795905419894161444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102814874558611) (lf 1080969474155085888) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 999883785980239898) (lf 16711688377) (lf 16711688377)) (node (lf 128108474425509) (lf 6936642382528994508814) (lf 128108474425509) (lf 128108474425509)) (lf 141304358772929)) (node (node (lf 1297071879269629976) (lf 8855301941074556616748) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953575611) (lf 999902477677985843) (lf 12953575611) (lf 12953575611)) (node (lf 139104127639725) (lf 8707556838504631844884) (lf 139104127639725) (lf 139104127639725)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 128654538801314) (lf 135799216603150) (lf 128654538801314) (lf 128654538801314)) (node (lf 8120967255) (lf 1071944681372106784) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 8707601881097975398432) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339658901) (lf 1134993977985957918) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 1071933684510515212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123710025162911) (lf 8707556834106585333772) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131228) (lf 1153043558988234800) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730843) (lf 1080989265364385892) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 846764698862321696) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 720654008926339086) (lf 16040927463) (lf 16040927463)) (lf 3383707)) (node (node (lf 8265006124671624773784) (lf 8855392014166615818286) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 1062971569863491678) (lf 70922862567473) (lf 70922862567473)) (node (lf 110621361578709332567638062) (lf 999880487445331988) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3162443))) (node (node (node (lf 1206988890263601156) (lf 954848893110747160) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11611185293) (lf 135800692998180) (lf 11611185293) (lf 11611185293)) (node (lf 1794139) (lf 140746616209456) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 1044956070567182368) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429659287) (lf 954857689472204844) (lf 14429659287) (lf 14429659287)) (node (lf 466995) (lf 1062947927880466446) (lf 466995) (lf 466995)) (node (lf 70925010329633) (lf 8707601870102859120652) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099733975230) (lf 1062977068025610300) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18144022454287) (lf 7084324430306089467934) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900736126696718380) (lf 1153009474127421472) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1080992019110461608) (lf 990869989521489934) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293461)) (node (node (lf 99517413499043) (lf 9298113881832055013440) (lf 99517413499043) (lf 99517413499043)) (node (lf 178127595274244) (lf 76974941143052) (lf 178127595274244) (lf 178127595274244)) (node (lf 62129856946225) (lf 1062977065341255700) (lf 62129856946225) (lf 62129856946225)) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 9298167936022699835476) (lf 11745419399) (lf 11745419399)) (node (lf 14698586323) (lf 693635715602530324) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 999883785980215322) (lf 2023669) (lf 2023669))) (node (node (lf 1319049) (lf 8265006119719660945432) (lf 1319049) (lf 1319049)) (node (lf 16040452239) (lf 129754385678444) (lf 16040452239) (lf 16040452239)) (node (lf 68725987057749) (lf 1153051256106778732) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 8707709969688055742500) (lf 16846119099) (lf 16846119099))) (node (node (lf 828746454143238280) (lf 864790094971142196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639465) (lf 1071938082557026324) (lf 3825639465) (lf 3825639465)) (node (lf 15369789603) (lf 8707863078881247084556) (lf 15369789603) (lf 15369789603)) (node (lf 70926620958785) (lf 9445804952201567518828) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122606218043535) (lf 7822203208151649861676) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697948) (lf 135804584968240) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68727060930661) (lf 9445732842930482954254) (lf 68727060930661) (lf 68727060930661)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 9372063014101892137072) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1098999269653364884) (lf 999883788799164442) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 8781650062872800903194) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801122309) (lf 9150666008041444212760) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333661736) (lf 1112477078286237708) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1135028616763703452) (lf 666609713886167052) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 127555965780016) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981871590655615122) (lf 1008922875233304660) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 1062934182441615386) (lf 1531963) (lf 1531963)) (node (lf 134705812644005) (lf 8707529813608332689422) (lf 134705812644005) (lf 134705812644005)) (lf 141304224686273)) (node (node (lf 1297089473536073752) (lf 8855392013067104190508) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12819325103) (lf 1062952878165819452) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399415980) (lf 720657307461222420) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3309885))) (node (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (node (lf 1417261) (lf 135799619256340) (lf 1417261) (lf 1417261)) (node (lf 8120885273) (lf 990882087102545956) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 990879885126139936) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 864783497901375528) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 720654009127665678) (lf 103916265447573) (lf 103916265447573)) (node (lf 140202699579551) (lf 6936696424625011425292) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 1071986461069115440) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719763613) (lf 1117019161895043174) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 990879886938439712) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 1044923084009897998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260685)) (node (node (lf 15235063971) (lf 8265006135112823734324) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421857) (lf 140753058660403) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203907735787) (lf 1153002877057630228) (lf 140203907735787) (lf 140203907735787)) (lf 3293515))) (node (node (node (lf 94568470126724) (lf 1116978479696379928) (lf 94568470126724) (lf 94568470126724)) (node (lf 15906218125) (lf 103363220308019) (lf 15906218125) (lf 15906218125)) (node (lf 6241869851) (lf 1062952875280138300) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812360888) (lf 1044957170078826528) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429708439) (lf 1080958479038808108) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 1153019920428040206) (lf 1564857) (lf 1564857)) (node (lf 8657838113) (lf 999876089398820876) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841401) (lf 9445795918614033694780) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52229017165839) (lf 8855220868584682405918) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 846766897885577252) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925227) (lf 1071934784022118414) (lf 1925227) (lf 1925227)) (lf 3244315)) (node (node (lf 125906229436549) (lf 8412724209487914467392) (lf 125906229436549) (lf 125906229436549)) (node (lf 1884294) (lf 127552745177100) (lf 1884294) (lf 1884294)) (node (lf 13577380161132323242032) (lf 9445795896623801139220) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 9372026969911710318676) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 846758102933405716) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 1153006175592513562) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 8265096191712208519192) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 130853897306222) (lf 35737416622125) (lf 35737416622125)) (node (lf 1567320846287716436) (lf 5903597691702104670220) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68727732019293) (lf 8707854084876131860516) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 50031738740763) (lf 1008908581582143546) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120705081) (lf 1153019920830693396) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 1153049057351958540) (lf 1876069) (lf 1876069)) (lf 116061638501487749844697152)) (node (node (lf 8191210140627843104918) (lf 7084360466799689891884) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 135805524607024) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314408036) (lf 8781713106670514438158) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 12550791341) (lf 16576307248) (lf 12550791341) (lf 12550791341)) (node (lf 14967038163) (lf 1153006176130039834) (lf 14967038163) (lf 14967038163)) (node (lf 8389566549) (lf 8781713113267584204826) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981059645083369476) (lf 774706007795662878) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417827) (lf 135799081664524) (lf 417827) (lf 417827)) (node (lf 69825364451359) (lf 8781316788803793485836) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719037) (lf 999920069864292400) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223397525) (lf 1135023664799907924) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819341499) (lf 1153006175592538138) (lf 12819341499) (lf 12819341499)) (node (lf 1099005867797004452) (lf 6051225688587089690638) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141303419248833)) (node (node (lf 123708011454623) (lf 9298185928430976794668) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 1153024870713393212) (lf 17114325167) (lf 17114325167)) (node (lf 62129856929839) (lf 8707583860102396117012) (lf 62129856929839) (lf 62129856929839)) (lf 3408193))) (node (node (node (lf 11342520453) (lf 1008922871206674443) (lf 11342520453) (lf 11342520453)) (node (lf 33538393350157) (lf 135800021909530) (lf 33538393350157) (lf 33538393350157)) (node (lf 991317) (lf 1071946880395362340) (lf 991317) (lf 991317)) (node (lf 1040503) (lf 1071944679626768416) (lf 1040503) (lf 1040503))) (node (node (lf 7822122132367603810436) (lf 1080956280015552552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 806234502782550030) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144037465621446814) (lf 8707583855704349605900) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711704186634747966) (lf 1044956072446230588) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121508719730829) (lf 1135043456009207928) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 127555362619424) (lf 68723839311925) (lf 68723839311925)) (node (lf 136905372803303) (lf 738668407435853838) (lf 136905372803303) (lf 136905372803303)) (lf 3211535)) (node (node (lf 1351717) (lf 9298167918430513791028) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 1112519965682810988) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407411994799) (lf 9445579723841686962196) (lf 131407411994799) (lf 131407411994799)) (lf 3227993))) (node (node (node (lf 9961593097067773902854) (lf 8264852997332330070040) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304812884109) (lf 120958292656220) (lf 130304812884109) (lf 130304812884109)) (node (lf 8255135771) (lf 127558113886300) (lf 8255135771) (lf 8255135771)) (node (lf 8523849851) (lf 1071984265401319456) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214797333) (lf 837765198671986734) (lf 2214797333) (lf 2214797333)) (node (lf 1564851) (lf 720657307662549012) (lf 1564851) (lf 1564851)) (node (lf 15101321377) (lf 1152998479011119116) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808625) (lf 8781650099156684619868) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 52228882882575) (lf 8855301933377975222302) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 127554355093540) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040960235) (lf 1044938477172916238) (lf 16040960235) (lf 16040960235)) (lf 3490079)) (node (node (lf 8412526037914533249156) (lf 9371954901322555981888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 666610819303374862) (lf 876635) (lf 876635)) (node (lf 16175194349) (lf 8117288053041151606810) (lf 16175194349) (lf 16175194349)) (lf 3359079)))) (node (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 1333096279248805926) (lf 9150666042126304673878) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 6241820693) (lf 1062930885047582740) (lf 6241820693) (lf 6241820693)) (node (lf 2056419) (lf 8781496940485470027802) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 9371900836136794882072) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 140749501956224) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709890977949) (lf 8117206980551277395980) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 1062977066414997540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404369013426299748362) (lf 1135009371148746810) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416622745) (lf 84665818284058) (lf 12416622745) (lf 12416622745)) (node (lf 7315693605) (lf 5682263785514463297550) (lf 7315693605) (lf 7315693605)) (lf 141304359002305)) (node (node (lf 1318945) (lf 9297996777246626889772) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 140746078707760) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314358828) (lf 6936669407425293664276) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 15772115117) (lf 98415687041036) (lf 15772115117) (lf 15772115117)) (node (lf 6510272597) (lf 990879888079290400) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 6936714450018637217824) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108257235091) (lf 963857192145567774) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466531) (lf 1112511163147206668) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 6936669403027247153164) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527069) (lf 1153042459476590640) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186389) (lf 1117015863360159840) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393243) (lf 1112479278651703328) (lf 138001394393243) (lf 138001394393243)) (node (lf 13208400242012121219110) (lf 8707556835206096961550) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482770504547611443392)) (node (node (lf 12953329817) (lf 7822284274044454305838) (lf 12953329817) (lf 12953329817)) (node (lf 70922862583857) (lf 1112518865097424988) (lf 70922862583857) (lf 70922862583857)) (node (lf 69826438291503) (lf 8707601874500905631764) (lf 69826438291503) (lf 69826438291503)) (lf 3227973))) (node (node (node (lf 122891) (lf 774704908015599640) (lf 122891) (lf 122891)) (node (lf 59927477723173) (lf 135800424562720) (lf 59927477723173) (lf 59927477723173)) (node (lf 794649) (lf 122054918258736) (lf 794649) (lf 794649)) (node (lf 2023655) (lf 8707709967489032486944) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309060) (lf 783720903631814700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 846775145766289422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 70925010329693) (lf 6936714439023520940044) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 1044957171957874748) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8117414157133615939724) (lf 7084306415907579953182) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919687724) (lf 1112518861070893088) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 132506789388457) (lf 1044925283033186318) (lf 132506789388457) (lf 132506789388457)) (lf 3178773)) (node (node (lf 88253503491431971867082756) (lf 9298167921729048674362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151776) (lf 666609719791747084) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1144046262788374702) (lf 8781641052375011262484) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3244381))) (node (node (node (lf 11745222791) (lf 7822194189957278826520) (lf 11745222791) (lf 11745222791)) (node (lf 34637904994319) (lf 122057804283998) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832853147) (lf 127558248104030) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 9445804910420125663264) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929289) (lf 1008901984512376878) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 81367283400724) (lf 1564823) (lf 1564823)) (node (lf 141302345474209) (lf 8707709956493916209164) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023743041) (lf 9445804943405474496604) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 105014166282395) (lf 9371954882630858309662) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 1071955128611618852) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040943843) (lf 8191345238716696985614) (lf 16040943843) (lf 16040943843)) (lf 3277089)) (node (node (lf 6912548903) (lf 9298276011418640646208) (lf 6912548903) (lf 6912548903)) (node (lf 7449862223) (lf 78074452770830) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347177) (lf 8781370839695903424538) (lf 141303419347177) (lf 141303419347177)) (lf 3178861))))) (node (node (node (node (node (lf 286727) (lf 3342701) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 8412724220483030745172) (lf 15503532199) (lf 15503532199)) (node (lf 1728595) (lf 1062927586512699406) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 8707601877799440515098) (lf 958515) (lf 958515))) (node (node (lf 1319055) (lf 9150395792063801491480) (lf 1319055) (lf 1319055)) (node (lf 16040452263) (lf 15570370679) (lf 16040452263) (lf 16040452263)) (node (lf 16846119067) (lf 130857454076014) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 1062939679261065252) (lf 17114816731) (lf 17114816731))) (node (node (lf 6789122479188201341064) (lf 1135002774078980142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361316282518) (lf 127553281351700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7181492323) (lf 8707854071681992327180) (lf 7181492323) (lf 7181492323)) (node (lf 70926889525313) (lf 9445804944504986124382) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 105014032031887) (lf 9150449844055423057960) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 120958292295728) (lf 139100905971869) (lf 139100905971869)) (node (lf 1941613) (lf 1044957168870866958) (lf 1941613) (lf 1941613)) (lf 3375401))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 9298276029010826690656) (lf 128105521160357) (lf 128105521160357)) (node (lf 134705007206549) (lf 84671522537498) (lf 134705007206549) (lf 134705007206549)) (node (lf 1728691) (lf 8781641055673546145818) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 9150593950447406153752) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126824) (lf 806229005090111500) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1135030266232520916) (lf 9445372553860781031436) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768237) (lf 9445804912619148918820) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 120409073885339) (lf 1116998271174115392) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 127553684004890) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681061) (lf 8117234003248553295886) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751857)) (node (node (lf 1297089471455674392) (lf 9298023798844391161900) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12953575599) (lf 999902483382517820) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 8781343814799604269076) (lf 139104127590573) (lf 139104127590573)) (lf 3440955))) (node (node (node (lf 1171591) (lf 3408255) (lf 1171591) (lf 1171591)) (node (lf 128655344124076) (lf 81372987678740) (lf 128655344124076) (lf 128655344124076)) (node (lf 6510272537) (lf 1153009474664923168) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 8781388857392947822624) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525703317) (lf 1144001177240715294) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 1071955127001006092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699612375) (lf 8781343810401557757964) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131196) (lf 129757942218800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638229) (lf 1117018062383415396) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026805) (lf 1112492472791433248) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257831) (lf 6936696425724523053070) (lf 15638257831) (lf 15638257831)) (lf 3178765)) (node (node (lf 1335331) (lf 7084387492795500675124) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 1071978764487606323) (lf 70922862567457) (lf 70922862567457)) (node (lf 110621361578709332299202606) (lf 127553281327124) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3195211))) (node (node (node (lf 147337511018506) (lf 963856092365504536) (lf 147337511018506) (lf 147337511018506)) (node (lf 15906218149) (lf 9127223344) (lf 15906218149) (lf 15906218149)) (node (lf 6376104027) (lf 990895281242079292) (lf 6376104027) (lf 6376104027)) (node (lf 136905641238713) (lf 8707854082677108604960) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671546515) (lf 1008900885000749100) (lf 10671546515) (lf 10671546515)) (node (lf 417831) (lf 1112518859862933518) (lf 417831) (lf 417831)) (node (lf 8657838173) (lf 9445471633052583362572) (lf 8657838173) (lf 8657838173)) (node (lf 9445881518900173848766) (lf 1071984267280367676) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52229017165851) (lf 8264916051025648255006) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 90163376422948) (lf 106115557187765) (lf 106115557187765)) (node (lf 1117020816129425576) (lf 999877188910448654) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326229)) (node (node (lf 125906229436579) (lf 9371900858127027437632) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503908999) (lf 846753704886894604) (lf 15503908999) (lf 15503908999)) (node (lf 70926084202545) (lf 1071984264596013076) (lf 70926084202545) (lf 70926084202545)) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9150611997831264501844) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 720657313366802452) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 127553683980314) (lf 2056437) (lf 2056437))) (node (node (lf 87970460827784) (lf 9150449835259330035736) (lf 87970460827784) (lf 87970460827784)) (node (lf 131404458745999) (lf 129751499858028) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839492374438441861204) (lf 1153052355618406510) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 8781496945983028166692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828750302635278472) (lf 1135006072613863476) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639449) (lf 1071955127537877012) (lf 3825639449) (lf 3825639449)) (node (lf 15772475619) (lf 8781650055176219508748) (lf 15772475619) (lf 15772475619)) (lf 70926084087873)) (node (node (lf 122608365592719) (lf 8264925065921484406828) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401632412) (lf 15569674288) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129722662957) (lf 1062977064938602510) (lf 62129722662957) (lf 62129722662957)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 9372081028500401651824) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134154714497172) (lf 127553684701210) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131093) (lf 1062977065743908890) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182836929063844724740) (lf 9298239960631389061144) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 806234502648332300) (lf 1466419) (lf 1466419)) (node (lf 1135030266232471708) (lf 8117234002149041668108) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 1062952873400696880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 981886983952629915) (lf 1026937273742819412) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11585104751533025091634) (lf 1112518860668239898) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081079461) (lf 8781316789903305113614) (lf 134706081079461) (lf 134706081079461)) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 8412724198492798189612) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 1112518862949941308) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930598572) (lf 6936696429023057936404) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3326269))) (node (node (node (lf 11342520455) (lf 3277185) (lf 11342520455) (lf 11342520455)) (node (lf 33538393350181) (lf 84671522562074) (lf 33538393350181) (lf 33538393350181)) (node (lf 794709) (lf 999889286357303332) (lf 794709) (lf 794709)) (node (lf 16443416757) (lf 999887084515098656) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136348821) (lf 954855490448949288) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 806232303759261710) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621479638) (lf 8117288045344570212364) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872510601273245884) (lf 1153051255569743920) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 1117024659453182064) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860085) (lf 1112510064977739808) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789404901) (lf 8707583856803861233678) (lf 132506789404901) (lf 132506789404901)) (lf 3293453)) (node (node (lf 1368227) (lf 9298023803242437673012) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 140753059078272) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507192058031) (lf 8191201126827155750932) (lf 132507192058031) (lf 132507192058031)) (lf 3342667))) (node (node (node (lf 1171471) (lf 1144000077460652056) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 103366106611772) (lf 103915460010125) (lf 103915460010125)) (node (lf 8255168603) (lf 1071960074534895676) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284664) (lf 8707863089876363362336) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 1116987276057837612) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 1152999578523328526) (lf 1515687) (lf 1515687)) (node (lf 15101321437) (lf 127552744456204) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841393) (lf 9445804925813288452156) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 52228882915351) (lf 7822284265248361283614) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665309) (lf 990882084149420068) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449976939) (lf 1152999578522746894) (lf 7449976939) (lf 7449976939)) (lf 3277083)) (node (node (lf 6641602578041397330052) (lf 8855446067257749012544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15436791942) (lf 1062926487001071628) (lf 15436791942) (lf 15436791942)) (node (lf 1657395039200722992) (lf 9445804903823055896596) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 9372081013107238862932) (lf 26940786663461) (lf 26940786663461)) (node (lf 981902380739747986) (lf 990873291009523732) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023651) (lf 8117414153830718210074) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 8855392002071987912728) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688749) (lf 130851011485806) (lf 62125695688749) (lf 62125695688749)) (node (lf 1567320846489067604) (lf 6051171644292049518604) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 70926889492573) (lf 8781641061171104284708) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404224882845061103626) (lf 1026922980091658298) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120639529) (lf 720660606197432346) (lf 8120639529) (lf 8120639529)) (node (lf 7315693667) (lf 8781713105571002810380) (lf 7315693667) (lf 7315693667)) (lf 141304359002361)) (node (node (lf 8191210140627843104910) (lf 8264952087519248678956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 130849266098224) (lf 4362592287) (lf 4362592287)) (node (lf 13429734148749317144620) (lf 9445795893325266255886) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 15772016813) (lf 135804450734131) (lf 15772016813) (lf 15772016813)) (node (lf 14430134423) (lf 738678308946083872) (lf 14430134423) (lf 14430134423)) (node (lf 8389566517) (lf 9445795899922336022554) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645284720644) (lf 783713207050420254) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 417811) (lf 990890333708189708) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 5903651734897633214476) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 127558113525808) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914654638235) (lf 1008923974744932438) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 738678303241830432) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820260004) (lf 693632411162066958) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506747171700960)) (node (node (lf 106113677893785) (lf 9150666019036560490540) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325151) (lf 1153057306910392380) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574823) (lf 8781370836397368541204) (lf 69826572574823) (lf 69826572574823)) (lf 3440961))) (node (node (node (lf 11342651529) (lf 1080980466318344203) (lf 11342651529) (lf 11342651529)) (node (lf 59927477755949) (lf 87970057445408) (lf 59927477755949) (lf 59927477755949)) (node (lf 696345) (lf 1153011673688178724) (lf 696345) (lf 696345)) (node (lf 974951) (lf 1153009474127396896) (lf 974951) (lf 974951))) (node (node (lf 7822230220957885309074) (lf 1116985077034582056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 78068748517390) (lf 134702859460757) (lf 134702859460757)) (node (lf 1144036915530088606) (lf 8781370831999322030092) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634616894) (lf 8707854098070271393852) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6936696433977169445004) (lf 1144050655263965304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311917) (lf 127554087215136) (lf 68723839311917) (lf 68723839311917)) (node (lf 132506789404841) (lf 6936714440123032567822) (lf 132506789404841) (lf 132506789404841)) (lf 3260687)) (node (node (lf 55528357437477) (lf 8265006138411358617658) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194305118368) (lf 1153051258992459884) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140203773485231) (lf 8191345242015231868948) (lf 140203773485231) (lf 140203773485231)) (lf 3277145))) (node (node (node (lf 9961593105863866925062) (lf 7822176175558769311768) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1062952877763625100) (lf 120955406835804) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14967087323) (lf 1062970467466182748) (lf 14967087323) (lf 14967087323)) (node (lf 8389615723) (lf 1153049058694135840) (lf 8389615723) (lf 8389615723))) (node (node (lf 3825475609) (lf 864786796436258862) (lf 3825475609) (lf 3825475609)) (node (lf 1466535) (lf 720657312225951764) (lf 1466535) (lf 1466535)) (node (lf 141302345490593) (lf 8117414146134136815628) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808609) (lf 1062977070173093980) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 86441664369572614550798358) (lf 9371810767442782191646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021021) (lf 127554355650596) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726115) (lf 8707709957593427836942) (lf 15906726115) (lf 15906726115)) (lf 3178785)) (node (node (lf 8412526040113556504708) (lf 9150666030031676768320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486246157188972554) (lf 693632417067646990) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 141303419363561) (lf 8191075029336124031002) (lf 141303419363561) (lf 141303419363561)) (lf 3408231)))) (node (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 92919941079177) (lf 9150612004428334268512) (lf 92919941079177) (lf 92919941079177)) (node (lf 958549) (lf 1071938084302340116) (lf 958549) (lf 958549)) (node (lf 2056403) (lf 9445579727140221845530) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 8265105198911463276568) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 140746616209527) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103053766813) (lf 8190993956846249820172) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 1071984265669754916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87421711769747) (lf 954868684588482624) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 846761396367941658) (lf 16711622837) (lf 16711622837)) (node (lf 7852564517) (lf 5903624714399380570126) (lf 7852564517) (lf 7852564517)) (lf 141304358969569)) (node (node (lf 35736342749209) (lf 7822284272944942678060) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 140749501890608) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091627) (lf 8117261028144852451348) (lf 139104396091627) (lf 139104396091627)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 15772115119) (lf 135799082385420) (lf 15772115119) (lf 15772115119)) (node (lf 8120885333) (lf 999887087334047776) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 8117306070738196004896) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516339626131) (lf 1008893188419354654) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 127555362455564) (lf 1466515) (lf 1466515)) (node (lf 123710025195735) (lf 8117261023746805940236) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527037) (lf 127558247759920) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 1135030261869674592) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325083) (lf 87964353167392) (lf 12819325083) (lf 12819325083)) (node (lf 1612353544697692198) (lf 8781343811501069385742) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 9482761497348356702400)) (node (node (lf 15100813465) (lf 8265006131814288850990) (lf 15100813465) (lf 15100813465)) (node (lf 35738222010417) (lf 1071977664975962163) (lf 35738222010417) (lf 35738222010417)) (node (lf 110621361578709332567834702) (lf 8781388850795878055956) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3260741))) (node (node (node (lf 221195) (lf 783712107270357016) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 90169080700964) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967193) (lf 15570370608) (lf 8120967193) (lf 8120967193)) (node (lf 2023639) (lf 8781496943784004911136) (lf 2023639) (lf 2023639))) (node (node (lf 10268893331) (lf 810742501396086828) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759956) (lf 990869989521514510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690051105) (lf 8117306059743079727116) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824415) (lf 8707863105269526151228) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8117414155484147122316) (lf 8264898036627138740254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11658900736126696767540) (lf 1071944679626792992) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 136905372803241) (lf 8707601871202370748430) (lf 136905372803241) (lf 136905372803241)) (lf 3195157)) (node (node (lf 88255274378863047984037892) (lf 8265096213702441074752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 693631317556019212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1144045712696983726) (lf 1044957169273520148) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277149))) (node (node (node (lf 11745353871) (lf 8264916047727113371672) (lf 11745353871) (lf 11745353871)) (node (lf 61027123601455) (lf 122054918463582) (lf 61027123601455) (lf 61027123601455)) (node (lf 14967070931) (lf 1062971566977810526) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 846766893926055972) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 1026916383021891630) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 98416223191060) (lf 2023615) (lf 2023615)) (node (lf 17248821409) (lf 8781496932788888633356) (lf 17248821409) (lf 17248821409)) (node (lf 70927023611969) (lf 1062977070307311710) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122606352326811) (lf 8264916056523206393896) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557073053) (lf 103358119960624) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846282987) (lf 1044956069359222798) (lf 16846282987) (lf 16846282987)) (lf 3326241)) (node (node (lf 6912598055) (lf 9372062987713613070400) (lf 6912598055) (lf 6912598055)) (node (lf 6375989263) (lf 846754804398522382) (lf 6375989263) (lf 6375989263)) (node (lf 16175177961) (lf 9445453626350655242266) (lf 16175177961) (lf 16175177961)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p31338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c1944f6d84ce3db2407c80f0fd320443f4406980b602547c88068a107005c11c8130a1030c1c08082cf01a541fe2a18628a0d711ec835507d9f1a0f9283dc02b1fa9204e3f58812a0f31b4c2e2507784f2170a83ac683049141ce01e803f060d41c62b785c4a0df1a7c24941f9844e0c1a0f8c1f9002207c2836c183060d41ae23c86288fb71f6c41a8779035141a611583068f470ba43dc87a2a0131cec804873c8ed720d43b5500b8b06402a833c1ad1efb3df43ed4bb78a2a15aa3a4c8350e912ed65da8bb7060d3c5e15d8f168fbf1f7c40887bea0cb11dc25450638d0e1b92830c69f0b31417e20e80b0a0bb3d2c154505b8a2a07d282cc289060d40ee25584a90d06191c81d504d875241340cc434385760ebc1a15057880627e282ac28d0101414e2758492a0a30aec1a1504f851a1604122504d85e20f5a825c6990d3e36122bfc57f07f5412616080d8a08f1df40d2504587860aa2821c5850c5141061e28360a07f072c12447938f621e4a81ec40b0c51405630986c6903b20743054ff3851a160480a47ef8e6a23b23bac7ef0ee91ffe3ff88351fe540ee2129039a03e18a281bc1a508ba06a281ac4e9092101c61e482a900e240ce27681a89fbb06247ee475f906a1d7a818c2fd07ad40be3a6902d8efa06b2815c5fb080940a607a80b0a04f17e420250238e9220d43bc9022a04b02d43b0c8270ec1408e0d2845d202d40860e581f4a03f160c1fd501d8b0a406e2c18628a033180c20247698ed220cc3bb4849851a21227d2c4771f491dfe3d8877e8aff15fc2be8628a02f0f0c0d4501584960054040501387a20c1c334873ea02307d41678306a01f0aa40d4827902c60202806c483025d402e0e9824a8d6b13dc35a50098c7a1b327fac02f1fe9401e23b8feca00b072c1215003839607ba800c4f308093ffe26e84929ffb003c0984feb805e072c7f54ffb890604ca7fcc80306c21eae40887aa8ea31ec43a84ff7858203cc0694ff584ca01b23bec8110ef93fce3c782a89fe316047e5c24b1f96091a7f7c8350fb521262c085dc8ff31fe441788489fdb16041fd4feb84ca07ba7f4c47709a53f9e1468fe58b023daa7f1c6470d8d3f8604d86ce9fbf16041254fdd81363f6e241812c9fb30fcc7dd44d78cbe196c26b4fd78cbe196c2674fd5839600627e9c2f70c4a15327e8c22500b1199e33386289f9f0ce40974fcd9f6202547c8476f90221dba7e5c1cb04ed3f260e5824a8d6b1b6c26946a98d521ad43144fc780820fb27e2c2631f87072c0f94fbb9f7601927e0c69f04c2166479080669f7f16641eac8050fc10f461e883d5060d3ef615f82bd00313eee79085989f7303cc0d18059042a0ab27dbc6910b311e463f587909f6b3ecc11183069f6708ac08180589f63016c00d80629f5f006c0348f210b2d20163f588049f5b0c9c0874fab87f213422e6c5cd07f53ea6074843a9ef3196c1d88f788dcb196c3724fa78cea195437785b90da93e9627884aa8f9f1f3c1fb46738cb219ca7c2c419094d210e7c288429f471d547d0c8350ffd3cce32c8f328f6b1ed41634f9f87561c8c1ef433185660cc27cec2f105da0642422c84510853e6e3da83ca9f3311c40b981189f2f0bf41ef4f9583720f727c9cf8d00c93e4608c8f8f9e4a1d1a7c6c7510f621f0a7c5c30103211e6641787988f4b21143d2466d8a4618a2194c659065218f42af866c9f13187c3644f87876a176a163c2b1058d3e1642288288f2f1e5c10e478b90321e2a7c1c7b7105b20bc41648318c8a1b22171c2b905c51e5e3c588191061065e3cb882a8327064c17e81969f03069c7bfc7491efb20d43bc4f7b8c921b223fdc8190ff5206e32c8643063e19b23a2c7451036182a3dac7b50f2f20ec3cb4f798d121b923cec7450f3a0ba23c4c82f0f11205e40c88169eef19341704f758cae140c29f42dd85720b72170c2b905c13dce1cd8f718cf20cbe159832e8feb1fd442287869edf19f43714f6d8af63dae0e582449ed303940864f678f7e1d8e40887629ecb102c21746cf88fa04b216dc2b905b51b2e367860f0d953d8e32f80e5081610ea4c3c6591ec514e64c3898308a22612299c65d041614442a643e18a66184429c411188361084693410982220bc408443dd87c20bb41ee4f63865219043384a2593ea28943858a289ec327dc51586f314593d7e0bf8f5d813604b27adc32704613d6640087bd904e1ef27a9c3250ce51b9e32c83290ce510c67a982fd0dcd10ae215861308613d5e072810e9ea7196c21d861f0dc122667a98899114610f44534f55865619ca7a9c893113e10fc44a4893888a11444494f51841e14242a6463f8c7e19aa7a7c01d04a201947a6c2a71e971d2441a878e9e93124c7a3c74d1e8b20443ef4f438c8a18a27a0c57b07f53cfe2ba83fa9e7b09b42d547838fd61e0a79dc5f50aea16aa79cc28100ed3cde24183fa80cb016c0324f358bfe16aa799c63d0cdd01de02e80769e630ca41164f2f86460f7a796c5e50b2d3cae00a8f298a8a0fb2793c7470ea720cc3a940fd81fa0c1a792c8330ed13c8e3b588350ea93c8640287eb0e9d3c7e3a58781904e1e0278ec48d0c6a1a9278dc0b90186006278cc65d040e0c1a78bc3b10d120d0a78ac323037a043a789c2070a993c46072843a911f223c4f1845313e13c3e18583470795) (ReplayFast.packedGroup 6 0x19f437251b78bfe10127ffc4671ffd46d623b83faa3670004031421d843a20f28d8c4a9095e11943488fab8f3e1ff42cc479b9f56133c1db86e28f171e2c3cd516fa2de3d728d7c3f90b5546b609c91ab88fa12a28d4c3f90951469e016815100d94696241813b1eb9468e1fb91a19e8a123a7afc1351ebd467e32c85628017002c3a55167a142119c8b3519d87f216a23bac77502ed466e0b280748f0b1e1440351999e4201928cbc7530f193f460818fd0a32b151c1835193802601628c8c4830331463e2ba85dca2f719348bd50cf8b02433a8c6c099060d462e81d87a0a3131f1425d51878a2a1a442d751858d0641428c1c2530ade46048345161890245828c0c8050f4145fe012851d07c945f67a29034a2531d14894512b87ca1064895517b83d60b728bcc4bb08660faa8bbc28100f13ce62008f38a2eb1a5c27584968f130c44329421d8f1208728b9c7d30fb145c625584a90c8e19fc3144689812a449a1d8c68907621b8a8b7c3af026145b640886a2a2d7058c0d3516982da137c88951679e8a0fda8b2c1052216458e3ad87e2a2c316141fd515f82ca100403c85c322bb204c3ac515b87d210d4314515988da40d620d9034a0d31474796c56f1e59088e1119068a2af14ec2df51558e923ec28a9c7511f6145463a6914f803e018a8a6c4771e81452e1fe879ea29302444175147812a451600d913da27a3ec28a1c31d05bd45063b387e2a27f005c04881f5058202ba89ec74b0ec2443a89dc4250aed432e0e590caa0b30a1482c51398882069a0c6c18d031e0c1a082c4df020944de14c897ea26b04fc899c09b026144c62bd90c6a25f11dc253512d813a10d420b512b8122002406d82c103c144a641b86a283cf079c00c512782ce44962388118a247010c0228306a0db0cfc0994187830e41b23b4c46d02ca04643b481a6a2430cfc18350a988da05948548118a23f00540fa511d825a0244814c41d2051446e1f29119889e115c0d3511782c601d288ac16d09c6444e88581a722231df43ab510f884240a2885c3ff2215443604a80b0a21705b403a510980ea3c9c03151078d7a109c25651058aea3cda881c31d021d44062c08f36a1ff0914124820321fb0eb414850fb84e600bc03650f984da01b287bcf8d210143d63b1874ca1e7094403250f18ada092a289c1d30a25037632180dca1df05cc03450ed864208ba875c3ff02e601e2874c09b01a6439e0f18018a1cb034c32780d48aef15e42bb8628a1c7034c06a90e18c9e0b7286fc64d05c5437604a87cca1b7074c29a50d983de07cc29782dea1af1adc2d650d588fa3d02869c7510f9d434683586290af20fea867c28d04951f163e287e6a19b15d42f88fb281bb0c7c33740d781ba003c06b50cb84ce07ca864c47b08fa41423fbc4850c511fc61468f6c8a431fdc3f88520a18f16a435e906b07f543160ec80b4a1871d2403250c18d6218a285fc6b70b5142f634885a88ff71d1c03247f387621a24374466d8a5219b23e5c5210fe61f2a38bc7170d910ba63fd82e8a177102c21d50b98ede0fda85bc46d02390416233849081fb041407e50a188ce428285ac7c321671d4403150b18e8e018a857c3ad20a1426e011909aa15b025408c43438d1a0d0a855c30701cf039c0758018a1531dbc3ab8074a14f1a5c2f4859ca14b188c29b50a38a8a0fa2850c4db0921427e0208018a13b1a5c2f48598a137165c7ac9080a1331d9c40350978a8a15927ccc1cd1f31425609a8f5ca127106c1f250918a760fb2847c4670f9d42360e48018909b1ea4426508b80360192844c41b091d421e2cc908587ea124a35ac4830d69420621183e4a0f700c4840503b9026170a7e9c41d09213f3604a811c9f6b11b43cf4fb38a8a176a7d7c47100d13e9e12c80669f3314942a085129e1f011c04048938eaa21463a48066909f05cc3e6883b800a01d241cc56f0502171241ac0471e5120ce21083e4905f010483d48278fee20443524825857640ea411c0291f69208602f8fcc903f016c7d74069803601a240cc0291f651f3602f8f988863196c218466388be224a29fc6570a7d14f632b853c86670acc19946538ca6198a36bc6550dad1b5632a86d4822f017c08b411d80be047208dc05f0235046602f811880f3017403c42c585620b12164c2b1059101ce02e807280f7017403d407580ba01d23dcc3951e1d018e02d806280cf016c03347a98f721ea23d8c82f0f991d0e41787428f5f1ec43d747858f621e123b8c7b10ee11d9e3d887668eb71ec43ad47c5906a1f123f9c8190fe5207641d881c902320ec41c47f190761fc23f5c7eb10a11eb63f587ac9013204442747d790221f5a3e4c8270f91002e413800a8fab209c3ea479f90661e7a3a0c8330e811f9641988088fa720cc3f2460b904a182a3e8c8230c151f3640f860a8f97208430544098fa610223e4c7d108110fde3e583f68f8f1f241fb47c58f8e0fda3d0c7cd07ed1e7e3e283f685d31e8417447438f3e0ba2005c74300151d063a0800a87430e847d34fa988263ea27b7c65b1edd3d5632c8f548c7f196431f4f538cb23d4a7a8c65d1ea11b8632d86e08dd3196c37446e38cb61b8a338c6590ce119ae32c866a814b0afc052466f8cb219ba16fc2b905bd3c4e32e8f128a9b19742a64f118cbe3c4221dc65f08753e4630d8fd28653)) (q (ReplayFast.packedGroup 6 0x192782c6470859278e34884d9091d268e2bd83fb13460fac25f91b71bcd268e0208c1e926f3e3c031488fa3da019a430c861245122160a191aa8d7b015c193810688bf1b4c2df40df81be030e22a844f13e102a606180a9110a1af432386b30d8218f4210845f0a72397491484ed07ba277a29cc08d18d9117e22f842107ba3e540de886508ba24b222fc42101be21841e2843f811a318206fc9df08b6278a061c6bd0186037c0468c1c81bf030c32386490292035c07f86bd110a02a406f9065087d037e0a484e120ca31fa061c8850d7a037c49b80c308be13b46da445f82a213b466a40c388be037c31e86c10c8a191c35e8649110a02a449b86b30d22453c3a787ad00c2464c2768db501860f744308e5304aa310c02b92130a7248ac7228f051345117e31e86c10c8e1af444280a9126e464c35983dd10c2223c22f84511115464e2768e5c926f037c05488850d7a191c35986c10c7a464c49b83dd245248e28c9c63d0d821acc32286470d7a221405480df232648d443083dd247327c422c89dea46b3e54430888ca4671de4918c749229d48b60e581f6a457408413b519381e624dc4309192926f39746e8815119fa453c3a6877d245206b206fc0a9110a192435e86470d661b0406f84a908ee24da8c9c3dd13be0f8c4f64937887e13b42708e6e90c30f1c915443f8c8e18f4309893d125a3c4421f893687b713b40d642c98f160b2206fc0d7095236d46e883c708ee11f46f08da509ca059c49088bf0752065417883da8153221432486bd0c8e1acc360863d094a037c054886101ae36d46e883c707ba464c48f8459124d21861ee80ab24522184915c3c51ca548a672e83c91d5d21861e380aa81530234323864901be221435e86c109f6129405440ad85862182054c0d7183a310c06b84d901ea218443280a9015a266c1e381ad0ef21d7c887519387ba218a88fc04707d5037e36086b30c7a191432386bd110a129488f80df190a100c2b54923923e0f8c4914fad85fa0bb408740df837e18f436086b30c8a191c35e8649110a129488f8109064e3eb418080df01b600c4116511f837e015c88f84030ad639ca88fc057037e447c201856b1dc9447e1e383dd124e115448f4f0583ae07641b248858d661af44428c8c9d4b003488f4885910a48ac36086bd0d661924322863d232637b49168ea501fe39ec0798eed2462007c032874f0f2248cc7829228a467007c032874d0efa06b41e18ece9e0b178402680ff1cf6138c78284771d9e0fb41fd83c30552172c1408f0ca3271a4431e86c10d66191435e86492456464c916c0891a31464e7769231245a464c914c0851b2d464e776802300ca1d3c3d6879100c23a942f08ecf07860d8491482a89d4b15ac78548858d7a1acc442808d1919221e2108864910b1af435986490c8e39ec44280d71bda221c07a8860910f1b0435e86b30c8e1924442922b0c8a323477680d7246637b2442c6bd0d6648ac36086490c8e18f425292351d4a22146f68c8d0052464c06c48859dda0b0c73d80f51106221c2288884a46b1af4359922b0c92191491a5237802e07d291ad02100563232919c2c324263a92918c24d04b607c4752522b8d821af4359922aa45f108405a522b8d223234044922b245b023473d522b9a32007c031874f0f5a1e4410a8eed010a3b3c6cb825507860d841529229865a09e41408ff11e1902ae431890d0156247a913c25b00c948960a980d6a447128432386c4a43b357428e8d8e8197055403640bd819602f400c521188761102905c0950036484408e49a7a43a482a4cece8719e1266e2108dd0871f05341c749999336269c4cc83471339266e911899b069e2652911c34b06aa264a910cf170bb9483e066920e81c7038c06f8018850f0a1c1458306a43f1aec257521d84b23a1a427cf250ea60ffc427521b8be646ea90cc52320d5485e0748018a42b0af40e9906aa427072c01581f4a4231dbc3a68064a41f193c1705201a40233a2906c26104be39fa743d20d1d5e096c743520d84aa0944746520ba40e33f41278ce49437338c28e8d1091471acc32584ae90232044423489fa416286c44f845b1145286e230845d1435482e22184490896229a904c8ed11d21634478520784b2094c12b8cdc8f1318c43c452058cba196c2ec520387f201b40088248a403097466d51ff80920fb28fec03101a53c8e04c80d2913311f46174663887603bc1f6444d812a43ac79187cc888322642268663088e11045054663940a114c50d444d88b2198c2268a02a31b00c406b80d5057246328fdd07300b147e68758c2ea3df10748f751f784b217942cc517da2fa1d328fac45d016147ce41d8118a3e3023462851ef9f6247b67a38490a3d701041f551e98bca0a042e151e785521e3c3c687490ea601940008072a2bf0a048af51e5867e0d0437151e39e8a125a8f0c6d30979477e3a88814a3bb120c0bf84d0a15b11b485651db84da47662bd8248a3af107485051d58fbe12523d7c7af0fc5474e3b887e2a3a3040c16680d2a39f04c48e6c0170491472e04d91c9867204c28e3c5cf238b083c2a6468180323ef410483068cff19fc34083faa387003400a81f6a383010479451bf874a414238cc6750da9174638c83b50ba23dba8dec6490d06414417683ad1eda0b722e6c5cd0dc546ee2ba85aca373) (ReplayFast.packedGroup 6 0x2a562c029013603fc09a805901a60c6c874822e9527453c7c782b7056642da005c2b7056a007c005914e94773e1c2ec45119dda2b1415b82b3229e1d1c7928a930a222cc408b81651d2114467768ac5003e017415b82b5229e1d1c3a0803515260fac7e3874b0ec21d3c3d68e6114760abc97b8bbf25b62c34014809b003249dc288820b10322ec40b18b7b026a2d7c0b68bc717a3120c21c912102652dee04d8a3b055e2dec7ae8bd107f2121c24285ff0b5614a43144bb19dda2b1400f805d056e0ad48a787470e822a4c01a874b0ec24bdc5df92db161a00a404d801924ee1d343be874f0f5a398497e8b7b17a246dc26c808d16be4bec0d38bb101e6472c06a90e5090a10a25bdc2b316f6238475992f8a5fb04f409a8bb116be13a497dd017172d4bde15b92f7027204fc5af910f16194bde7e38a3b056e0abc15892f7245e2c3297cc33917614bde1f58029013611f43678131003203b41d792770416206418352f18a12154c78952df81364a4a278c47709e212a25bdc25f105e2dea96dc01f056e0ac47d884232049499e0189266a1ef007c87b8fb0a0db0ad4158801d03c14096812874aa0d318042d64fe18ec21dea777c13f1fc139865cb8e611ddb02245494ee989f21012730ca931cc22b12759c2b305621a7c1b14e61849a39845bd826304ce2ec45e8801f1fb21d3c3d68e1f1d2302345af4e1f85660ac470f4e61803a28ec15782b5056201041f683eb00ca1d3c3c181e103ba145428e821517962f442a1857b0bfe46dc04683fb218e16a42b584bf0e52140270fc3c306b5375612990689af711f40a284ac9a0315ec19a824698e300143bc875f016120962778824976b3ba46388e6125e234047598e1f1af62ed46ea801b1d2231c403287470e961d4c3b0910f000a470479c8eee9dc71ef476dc42122fd387e0428c70976b31c45da80851af52ed67488eb318e24bc46808bb51db6007c032874f0e8e204c3a9804123820fb4777853b08020a0470f85e10bfe4b7c2e14e1f9d6631c496d8e60976b31c473092f11a023acc638914f0e8e1d4c02091c110323bbc200828100f2058c0b28e1f01362ed48bc8ee2976b31c402083eb07da10e42a38bb5090641b2730c08d1cc13a4675992f11a0231c4126825904a23bb474892f5805608a40e5852b03e53d3e1408f4ea5e70cac33752f1811231c2977c41b21414bb605d8018a5d7126c1fd52e98af616aa973c0dd0ad54b9623384928d4b1d1441b86a4a5c719043354f5f89063d7a970c57b04890d0e1ff9178825304a41a152df8ade3bb293ac16d07fe137c2339274a5bb00b403652db88020a0403c816d1dc64b662778404a5af119c8a552c588ca3fb2889c16d222521361cf867b065e213436a4197a58a065c3c452d5813604aa846c04b21194b4e072810a8baf175c1fd52d18cf21a92967c6330cf2163435152cd8c9e03348a152cb862e194a964c7830e9e0192408c8110d454b1e31686528dcf157c37352c58c620b12961c64905b93cce39583251e654b060628156a57f1bcc95ec6750dad49e620092789f27007c7c94f1f9e3e078208cc46d02323e3c03352bb8d7612aa95cc64f1ec94ade32192b6a55f4abc08c4743806e00e43a1431f863e0b7a95bc31f0ce14ad618f864305b94ace032836325631eac3a652af87e201d2956c6b90b594aae36185ac8f8f1ef43e352a9855a3d2c03352a7841e0a420c0c6dd0302134a407c5c7101e12e293ad27509754a963ad87eca5470dfc1ee519780f2465c15442cb80560b2c11281ee86270a9c18982a8819709a406552a1849e411294fc15504dd4a760a1806ca537007487951c988fa472294cc6c10c514a5e368928d88ee4a327e7c47d028a3f3a94ac30720b20cd41215293867204aa948c13d23954a3e165822703dd4a3627784d2a4e749cc7ef528ba32e0a9a137c02f04dd4a260aa9287805a09a4036426f84de01b2937c3c524dd4a1621984ba85b70c7416d45df8b02177a941c0f5034d3f460158fd0a4f349e403b528181e606b293fc3af060d05a601b816900e949f604d9095090a1b3c93dd0e50852035293cc7591026171293bc0150a660fb293ac7ed0eb601d2939cf790bbd49c67a68066a4df1a6c1b0526d82ca06a43bc87770ed61d4c03c807307e249ae0028118a4d3027c0bc812ca4cf0b4c0f7526584c63daa931c13d1fb9498610f81c903dd497e249925d9e8e019a92dc2710af6490292cc52f0a4e18a292bc69f0ade3eea92ac31d019a0432929c1fd1ee94946023854907d9493e19c8246a49b101426190a2a497099c81f524985220bb41d6822f04ce0922923c56f0ae61f2a16ac1f303e2073416a8628a48b11b408c524389be119c837517988ce1f4c3a984df221605b401a9178a483072c19c824880e301c40468c1e9fb3096403243db87920f6a038cc1f1b6e02146978089196a01c46e549a384b23f62038c01f13460ffc6f184ef080a1784031874f0e9a379c3c8877d236e180c6f58def04b201c291fc7df091d268e4d18de307fe34bc0428c1ea47b1474032874b0f7a424a914c0ed08753d462a78f50934737744d18deb247a32d460f841b003e02346e58db704b213a4914523d8112307a91dc493247342cc3f14f9384be3e4c8bf5235890610d40518416a4530fc48c951ab89e618042025193a3da))) (q (q (ReplayFast.packedGroup 6 0x3a462bd824905ca436a730c3fd20f12ee65b7852b17713406070810a97a3145434885b0886f03a421b4bcd826a49f25a8c26124ad2c9601890e89647017c7da4b1788e243ba584c023221d20e62f288389473016c7e041978622065a0c0c4f7030128de38092c6946b0984033474184b2483235ac02923a11a8627e902a8c13008c840460784ce4bd22c3c26b1a0115f6015926087330e6495f451384c64902207c37123790b9e0bf86b485cb15ec92542b58b06144a10ec31d241d07762be8f9882f3197c7d4400b82f2002c5414179801605e4135857b03ba1b0c2d785150a56299c0cf8a5e83bb2f44005c17904d615ec03782af0016077436185ad0b5e14545c7819f0082087415a802b1eda492c417852f0a4e0cec19a82910606498492c906b06de103c25642b5801607740bc826b0af61b0c2d78515171e067c5ba421d8af60abc1fd847908f62dd47b692590b9e197c1f741dd9d22002e0bc826b0af6002c36185ff0b59067e00f8b248017002c0cf81dd011a2d220cfc00b02f209ac2bd806f16460ce4927824904124704148819f076604f496a41dd856e0acc584417982f208745414179843a2f342c3800b056a0934133804102f2007c032874f0f5a1e0c0ee42b5843a28dc5e68b51003e01bc15a82e704aa01943a787ad16be02340e58f6d0af60abc51982e5162d0b9e0e58f6d0af60abc58e8a3505cb11f47308f3f043e492215ac21d0af62f3400f805d056e0ad47598eed00ca1d1c3a0803502f32d445938a3902f22d4a10eca3716a2087486a8a4e843b28dc5e68b510b0e002c00f805d056e0ad4158906d049a099c032874f0e8e1e0c3d68741006a3e1c0eec2e50c120b9c30382b3056a0ac45af836306b62d9c1e381dd043a1a82836d2f50af628dc5e68b51003e017415b82b505623acc77680650e9e1d1c3c18741006a3e1e0cf802910323e1c0a480ff00b2438c10a809b03ba2c627c3d0d5162d3bb612a825b16cd3ace15982b1229e1d3c3c187ad16be2d9c12d906d230e0d8a51bcbcd16a2002c00f805d056e0ad451b8b23170a0954032874f0e8e1eb43a08b5f006a2d24539817980de0abc0bc819e9d23002c5dc4e61805615ec41781cb2496028c0f9834124b12f460058a72961b007c12d8b0d00c92f360058ba317972d4486a8b1e974b03840cc4b51856e0acc8a787471e4a0474598c4651e812c260b28b03a29e3e3c08b476f88fa04e4255435d8ede45420cfc35d0016007c15b819f011a44f45a4419f803e0adc046819f227a2cfa0cfc08d1f8e007c15a82b1033e43cc128874f0e961e443c1876103c2145458185e10bfe17d43008b5317962f341408b0787920aa2581c65d055e2c0c5a9854322612c0e00f82b7221d067e0468fc70cba14ec02083eb003e0adc0cf840509de3ea489e808d1661067e2f085f50c0214440cf8b6516061d3c8a74b038502100440985c70da645345a8419f8502100400f82b705623ec43a787470e961e4440987530ec2170c03c80af0ada0594079819f0556085402c802b07f611f458c435d80162c0c523835d15f22c2402083eb174a2c1a5dfc3a705212e9601582290a5617fc8db80590ad613bc27c8f110656184c3374b7b8d8635ea59ac57b16271b0c2d74b0996122c4c12c8afc9627291c1ae800b1606007c02e82b7056a01943a7874710261d0401a8af9105e2bf47e383eb0a7603a420980a508fa3fb41fd85110ada10048f44b018bca170a1aec01f06ba2c2428e825f25922dea1aecafd166a2c0412d857b00162c0c523801f05660ad415890f30e9e1e443c187ad03c2145458391c10a220a045d285a90d221adc589835c974b17842fe82a916270f145894b358af6002c581801f0d8609ac2d7851515fa2c968798251161b1d3c3c1906c958b1d448a7433788ce12ea005cbbf1526002c19b808d162d0cde5df8ac500160cdc288840100ba0abc04d808d14662d4c58688191f8e0fac59f85470502453c3a3874d0ea63d1403c92ef02c62f445a8400b978e119c23283f5229e1d347a287470ea61d3c4098bbf15260cdc288840100162c947e3841b09d214ec24b8b1d050201e42e485c302c61b4437784d309e62cd2005cac501362f1c233846500ba002c01a914f0e8e1d4c3a787ad177e00a419b85111f8e0fac00c865d24ee082c40c8e6102660abc948833f060e10e45c58b5f1749398620082af02c603b403c83070502062c5c54e1f82c604ca5e3d17d229d2b1696d8bbf066e14442008ac5160a2f1c0468af4958b4b6c5df804107da14ec19b85110802023457a914f0e9e1d344098f45206a0fd457e82810b8617942f38b0923562c4a411c339239a04aa0bcc0291ebe04d407f927d00b205f40bc8029013600641008823158a06625e3d14f22f21d1a5dfc05d15062a4c52792db148e106c005914f006a1d341f58f4525de29ec7af848314ae13a424b8bbf236e2a2c34f929114d92efe24184c509e63d7454d813d0d3629b25bdc25f20d90cde02e8b7b15264b6c245800b229e00d43a787ad23820cda5d8c51521250cde5938b0714720234014809b1f8e0fac5a9854b0a922ec45d5813d086e0cda5d8cb5f171d0cde04d8029055e0acc15891d1060e0cdc098890b090e121416b8628886f039421b927a96f701745418b0d1e512d7e12a8e1e966320bc59b4b0d806a) (ReplayFast.packedGroup 6 0x10ea97fd1c11d114bf678b8ff28ff749ec3fd513987fa2dba21ec43d22714bee114802b105e02ec02c5149a29202c2972c4df25c94be628a8fb4a43f054c90f52f787a604dc0e252f5801a036296dc6971f754b5e40387511fb14b260c38f0ea58f201c3a8929aa57f0f240d64b07839a00622b9c5e9160d11be2b9846f0f3d4ace23e81329087210c36a4f4d9e9a3f62958cfe71891491e0a684ae8ae315c4923527d8b0a09120bdc17b24910c6618c8306a4f70ff4158526f813a10a22b1c6290a5a158a930c8051e59495e1fe9182a4970ff47c252498a260ce409b83f9025d49062b7918aa15b483c8e990aca45b102c06a520f88da3f4a8b9c2cf01ad199e8b984bc8ac70c1c0fc86670ac548362b792d6a4071a7c7cc51fd8d2212ba833c4df20ce490a8f4c5e90d321c428f1c4212219474639a83dca39703d40d651bd84ae1a7c7c247af8f5e0d928cfd1e30f7d46560b38471097946262a583ee9eaf05e406d80d5063a3d5a5e5c3c51795461e0b1811aa2fb0cb41b051338ade16627e1c02f04ca3f0a843c2570d3e421a29ec589091d148609d91328a07140c290853c8bbf196c32e828d0bbd454602f9150a17b040c85e515188e21f145b7514b900a167289ec51d1c8544d61aa8196a263027c00c512185720af40fa510f80064912879c02901f6026406a4225844a087c18350ef827a04c24c0c29f052a2602874c79d0f0e086a86dc0e1060d42f616791fca08b095c82250938396424a82cc01901324162849c26324cd41e60b39016a0db054c254506184c63f9a7fec1871ddd3fe640c919507d93ed61318fb49fbb0b4c912428f851e3c3a7e0c6db10913efe12b90609f5711b42484f99835a3df424b4f858ade17947d54bcb84ae17a434c8ff90b312ec60a88ff49757050c7fa4ba381c2027c3674b85879213940d4422183962e120fcc22103f12e7604f8132971f050c5c5c47d09591e16012851d1baa1e140ef4b858672098c1214b7f900a166a5b7c16708e212ea5b3c05f08e242e43444b3f967e0ab25b2d2430d3e3efa5afc269067205049018ffd00d92cfe7d0878e966b1b4c4fd4b2788ce137c8c442b180be0ac258ec4831f312c362968628960b14741298596960745c41fd4afd82f220ba579c3a907ad2b8e26f92431efa405a56fc47d22692b6e27581ed878e06a20f3c1ed03cd2b5e0b08f9902b92b4e00f8acb159b3d1c0324acb88da124a564c65d0cbe2a4e02383ee9483102c21447c38cba0fba158c4710f3d0abe23881670235067e15f82bb0261002e157800b033e1f0c566419f85620abc0cf800b15e609ac56d48df8ada42f21b1c57b0b510abe04382b1055e436c579808514d90ac6157819f049a007c032874f0f5a0acc158857b16fe0d8c3488b0d171e17fc2d442af84d6067e00582af033e1f0e0468a40833f002c1578ad7056e0ac400f8acd15e62b6c0cf8adf0d861f0c5658b0300c6059c3a3874b15c63c943b084ef08ee2c1405a84ab02a62b223e1c00b055e2b3456b8af315b6067c56f86c30f8641e20cfc00b055e2b5c5668af315b60ac454992db15962b2409e8afd21d2237c1698ad3033e145483c4afd84a2496c5694af3803e3f02533c47d252128ce03292b106b5264e0e5908086bf1d347a292ee855f021c15782b30562007c4c98af306be2bf428a819f00c61d3c3a587ad0f7a299c1f2852f0a4e106458e825516be0d6c1b18a33078a1a448358b6509f2129a58ec515033e2d9a57ec35f15e6264c15982b1003e4ba430080630e9e1eb45e5825516be0d6c1e28b6495e7264c00f8ba306be018c3a587bd1762007c031874f0f5a0acc5798b4304aa41b4937869116ca18042d84af3803e018c3a68f450e9e1eb45af857b0b5616bc3008691176a13ac7d44a6796d62d7c59b435f93262dfc59f914f0e9e1eb42bd8b0d05660ac42d585af0c021a441af8b9c9327007c4c9851515e61b0c533819f0f862bf429580630e8e1d2c79287bd07ca2c9c5a98b0588320adc1599127023a119425684a702a613bc2108b0495fb007c59b8b191606018c0b3874b16e21ef427784771f0a0f923e1c515033e1b0c00f847d1af610641f287c30ea2496c7d8929115f1299e0428a6695e7264c28a8af3033e2eac4c9851515e6067c5b7925b25b6264c28a819f15f204f42bd924f00fe208a579cb85163a2bf48a7813d0e9a3f747a292ef1715264e59a899321de424c54992db15e62c62877c993229e1d347a28b6f24b64b6c59b8af9027a3f745b8846709be124c3489078972f026c09e8b9696df496c5b74b9780620b4c06d4993972e0acc158825120f243a41bb8387132543a615982b111be0dc447050db810a295a849c08514e52e5e59f8b3500b62e1458e8afd229e04f47ee87470e9a2e2c7a2846709be124c34885b10b5e17d42b6914b172d2ee624387f697572c9c5498bb896cf2dac2958baa964f2c642958b26961b14545bf8b8f161a14ac5b35081849242bc12248238af6208a83dc01702552bf657e92db17092c7658e8a93170941e62bd85aea0db0acc158801f04aa4aca5d1c01f17462e145a48fc184aa2d7c958806495e72bcc7dac03105a648b27d4c41b092d05f60be908d20f52c0e15b82b316053e6604d813285bb193416e4f878c1e187429a4eed871604841c84eb38cba467a1afc3c706bd)) (q (ReplayFast.packedGroup 6 0x1bb437b89f28c4f0be4313843a9c87007c83e80649c0b007c85a83e49abb4a2c03b4ce389c64a0a628c689012a1db43b08b088f971f2c9dc483ba44e3ec23e5cc51011a20ec74c90bd1aba390c0b68e8518a2138c02083eb086648c441d8e990f961d543f3917709764b1474f4b7788fa04fc25445d58baa083c9c24b75820a45943f1800121650cf6243833c90773a149dc8e9318a2023472180851aba20ec74e82590f962dd45bb8ce300ca1d3c3a387910ea63c9420285e11d420a0474f8fed220211949db8e049d4305a403b8079054e0c4c01c816b21d13a4e628808d1c8620ec74e84ef09e63a4c3ed8ea0a77f17d420253b782ca47ca41dc83b217a357241dd3bf1d3e17d49dd8e05276e1d1c79287530f9631440468e4310764b6474953bfa77638149db87470ea631443e58085011a35747218e8502ca45da56bcad720194eee2418f40a76f4eec671d3b7003e338a9dec02d21f14eee03193b999c64ede0448c50a76b1d4c79c5343803e016c2369342a76713bc83653438f3e42c2969c56f0bca3efa8f8c18909a5268e13a86b924351f6e12c80670e9e1d344028f45213a0fd482947cb9d0a47c43e590bd1aba0ffc74c84011d3e023c02083eb0fb63a742fa8405097e3cfa3edd0bd1aba100474f87cb19c60ffc74c91351d4217a400f89a30d2e401c74947cb8f96022c72147cba17a35742008e9f1d0a0ffc74c91351d420f243e58e9309d644042c08e0502ca1f6c9368e9d04f217d420293ad0bb944d6279902a8fb70fc427583c90fb6414a3e5d0bd1aba100474f83ff200e3a622c4c5050b1219dc3e550bd810a314283cc4e320f141660a0826e9fab072c82c4a298e0a44d23c5c1c106464b4a387c2c50f16086a384c5550cd619cc30882ef0a99156e2ad863e8c1b10ac04d90bd0c1a1c2401590730856026c7ea460d8c1a4d0a384c6270c2a10a237dc7090df627c437e8a288df71bec38789fe8e131c2c38486f513e94ec601882d303ed4ebe33d832ea75b13041fd52bf805607cc18d822520e644c2074c4eb257d029620980e901494eae320866ea753011c1f653a78272275a9d2c57523694e8e17b82f527413f7e13c82811fbd4e862bd829126713f7e15e82bb1fbe2f4a091c12302b94e7e12691d8a73b09ac8ecc2bd057647629cdc06b116d4e6617b82f5057a0aec12182490b020a428edc2bd0576476a9cbc3f509293fee793914e978b0aec15f8b2b1ff62f128c8c027213d067e17a82f905760afc0959191033d4b4613c8fdea13f0af415f909e9223050c4eb47b7857a0afc014909e8f6b0c2c1a387b50f711ece494834f12211e660a289d6866318dc96842c78c6e19e43db87b30f321e941638331014e044c0ac49dd821e034a4ebc47d033d272615d82b913ae27244ee834713a9272615d82b906960d544e449d785760ae44e689d7069e27ca9cac1291e1d434629490d0a1df1ddc0d3433d81360cf487753938d524e3a9c8c0ed1e1d4e3e39f873b0cd21b74183538d8d223eea9c5c26121294e2612f859aa70f42ec25653858a1e1532168c2d10a5a07c29c1cf47092d4e067fe8bdea43314a490c47118d324254388880910054dfe0c48080a2a71a5c275849722a61f8a9bec483031213429bdc32d02653ebe0b38faea6f3062458e5377813643ba9bac46d20a54dce34f8496a6e3192417152279e8e475a3f6c01d244d1dc63b887eca1c72c8c3ec49af8c3e1b1a4bfc99712fe07644d74f1f85863c7c0324b6787fa2d9a657c41b195d038607090e2a6df2f4c5ea83069f13184c7c4536d96b62d74183536b882210ea1c5cf77071506560708194a5331aec98346af8d5e4a625d1c14517454cbe32c865d0c1a185c99753698646042a9b3c425013a03529b2c64b0852188c29a5363878e40ca0bec14902f94d868c88130a48b108420d8dda9077059441d9244a6bf0da4099535d88da12529a5d34b0b554d6e18082ef02154d660518130a6af47046c546818d0208341835355867204ca80dc1631f9d0e3e23e814d06720e3c09886af0d82005c051901b04914d2e2bd934aa0eb41d48405353865a2c72566c01f159a4d4634d8ffea69f0fe4256534d8d36125a9a5c3390b5a1afc748506589de41929a4c48325214d1e8d784850cd94d163538628a687186421451e1880211c40b991e0a6830cac085533f875e066299ec65d0cb215a28e4c2b9057a07ba808c1452391010e0189121002a010c808431985720c6299dd29107f2493a99cc2bb057a092a84ac69921293e368458f8d0c114cde28e8596a66b119c1ff91a2a62f4c5c2ce53338a8a428c8ff85d9147610ec30f86e4a6631a5c84a514ba2961d3a997c5370acd0fde1fb90dd9e8a125285cc05b08e242e486e532d84f20882995c52505694ca61b88248856b150c15a4a8595122a1418353278ade178c2ca532587ea123a991c02b1f894c862f1856f263f1a647dd531d803e3eea934c5151f8942562f1913282fb11f49348149006211f484a809b02f94c6e32c865b0e794c660bf81370672403298bc01f23314c56368873aa6272ee409953118a2a0f92987c52d0c9207c2986c4f920554c2e0b38b84a0a71a5c82953098caa195c2df530788fa05142555305983e108c63c530389f240625c5c13f1715410e125900b208544be277912ea60308a47e2522da45a) (ReplayFast.packedGroup 6 0x1b2a318c6310f1220ae8b6882a9d2715ec12345779d2615dc35885290b613a4e2d585ad0a52148c9a24e8b8d1a420272bc9d5068e27ca70ac6230c3a12226e6d0dd100535be89e8e728dab05b40b28e2a87cf05e41f380188bdf16e436a85ef19eb205c4254c65829e3a4a5d0c2fb05da08b25cfc5f9140b1514384c5811c323fb2188cc6501120c42355c13b1fe90c46188808518c90f2e2cf83fa86230f2c0478e151d7a35bc76284ef08ee33d400f83111b9a10142f08709083244bc5bb93b30d221aac1fd856d0b3e3b3a384cd6f1d8a385475e84ef080a0c446e6802908ee1c2489784ab018e3b2c0208fc70aae0162384ce571ade3b1470a8ebd09de101423b8cf5003e0c446e68b9f17423f1c21a83fb0cfe143c2e586290e12109c3228e8b1409395e6b78ec51c2a3af4277847709a2133c1db8f6f204e3b2a70acd6f1d8a0c446e68b9f174240ec3a68f4518ca023402083eb1d96395c21c8ee1206a11b476e8e14a077453c67a4ee587fe40ea6b7cee51d7a0f2c72b841b18ca02140448d6f16ea33d2772cee50796395a854ceef15be04fc85e933e832b3eb40ca50978fa64a12772cee517422e7c1888dcd096206743458e1518ca02146b7907d909e2182345c13f14ce1a2a7fcc1671f02453a7c1c7a505a13dc60b193549ec305b46714eeb8c8e3d92772cee519e90c461888ee581123192768c14117690c4618883cb811a31921cbcfcd23a6483a188ced11d7a108c67a8e57004603d42748c6500820fac2198fb10e961d343b087d50efa3d1405b8463034e06b424b8311072e0d541e54ecf9f763b3a768ccf51cae3b448a38e149da333d46328e57010a35bc01180630e8e1d4c23e91451d96024400291c122163b44762840100ea058c09991e525191aae5da824d04b61aaa745c5150d223b2c7e383fb080a46dc2b685e10aae3b3c7dd851d04c23a2c9918bb49d5f03d488646aba0fa3a2c35589938af6264a749c27525b93a360ec8a289d0f0c6c9614e8585720c6c18349cb875206d40cc439d873a3dc24e3c35906a2271a1e5c3cb1f061e221a4c34906ae0d4c4e5470b9ba23d8438589fa8e83076c903874119d1397602080589c3714743e54dd18da23a4a6bbc6f91d090cc61a7833099fb17e484b482384d6208a41cc40110710e7e04d916e85a30e7c9d74227844e0b42636c47f22592ebe3208a40946f0c5c51b4a1181da2842412c4771049203e1fe880e85ab448416a4bad801e44fa4f6c3f922e1266e34283fa90c31d1c8a7485d8c8a44ba29cc4e9111d076e63681db010a35da0edc1db1d5e31b47e38ee50a8a3bac1408539011233f400f804107d6101442e8861049a1d0411481cb105e01640f981ef0a5a02ec8a148619f8e15147758401011233f472e80650e8e1d2c3a9876100f2058c0b681650dae386c27784bf08722eb45d7485d98da022467e85391cba00a401580531ba2266c13b8e8701ea217443e84a302c1076e29c8e5d18da3b940448cfd0c062ed443084ed03b600a40158dd11d0e03d4817908a83b714e472e8ee50c062ed4276886107ba31b47e385550aae153c044804100b2100c4f680df259a48ac4e692131342076c7464ed78c9248ac987460d813645bc3064baf9dae39746e8816122392eb60208baf175a3b747fc503ba2f249d43a391b2a0570ffc02e879e9ea313cc36b4ee180823fe276fc56f07fa2c02591c40116461d1c0318001000642a276ec18b067e2c72769c52321a13aae13685ae9cb315bc8c08f2c9c33176451d90628daf1b5c7a84c698c062ed236bc6d718d135ce27f902a974f0f245da46d79c321b5c5d38dcf1da520462b791f68daf3b7470c8e59003e2e9c769819d229e1d3c3a3874b0e9a204c3a987bd1e8a0f9481a863307e20fd423586d7176a140434b91b71dbd1b5e7e3853b23823b8475586eb010a35cc14091770b8617240b585e510221b5a72ccba708363b4a70cc08d1cb1373e20d914f09d24e0a67cc25f003a48f25d3cba7216639625d3cdcf1dba33e481d8d73174e38640b2914f0e8e1d4c63491c11dc23aac823c40122ed40ee0428c689ea333e46e7c08918d12ea682387568b9f173c7a84ba7a1662e9c0a1813f1b9e11f45d483faa02b03b40994ba999f215b463484211f8e14ec5d48405010a17842e5914f1ae63aac770874f08020a0481d4ba980820fac25284a309f22ed476e8f290862100c1ee8706974f2e9c5d490b30d1711f41fd90e902621a2c80a50e9a17a004c051843b07d5405685e847d07f6459487483ed0a1e4054254840b22e1405627c9014a1d3004c02390e8a2cb42f488f83eb002643a699f86cea02b11f47a09014a17b012404f83eb01da1b3a80ad0bb0876405425650b587d247fc85d50b3811a31a250bc67f260646dc3634a11898a42ea4f3c6970d3e2ed24f2c89708c22842383d0b313ca279c3838a1693cb1bbc37e89e4a167284c4f086f3142940fe131903ea0fb098412a8ece9e93108c8f6908a9d433d248454a0f803a0192502ca0f08b6281a501ca030886116c50247418e823a1a74ac25104b23a52501ca030892282a74fc2510f9532be2108cae9d3b0eb41244e998e163d84517c70b145d3a4e74c8f610e163a4a74cc6f50dfa1bbc4fe4a3187660a42517c70714611c2e38586f9145d3a4e37a86ed13f128be3828a2e9d0b)))) (q (q (q (ReplayFast.packedGroup 6 0xeac18e872507bd014607f821f03820c7402882d70215014607f837d06f6087c0e081e905ba4d3c1bc8367063a0ae416d805105c203240e883a7048d074615c831920e6074400c40518c3a188c015805105a90b7610f81c122050b6e8358416843f03fc1bd837d095e08741bd837d06ce12ac1fc903e83f7087c88540518056014487341e381fe06f41be83790b620c7430081e283d30c74066810a83cb0ffc85c41e387be0e9c2c341b79f6243d405b416f83821cd41ef410f929224bc246893881ff0c7407f82fb19d103fe18e80ff0c92043c395866e821f03fc0f182db0de206dc634839305fe44fc75483a5057205bc32a86eb07a21cb418e810f259a015c22d89150e0625020f1c1c10e5e0f720b7c16f0dd619520b7cc6905b61bc40db8ea9074a44fc07f839312360c74961900512ae19ec74381bd07ba1cb42f740ff83f63aa437881e302de3c5470481e501fe09dc1ee86010e6d07960f281e883f70c740f18c6905fe0ae432192b505be079433783d1021e07a6026820482df0c740f1917b05b61bc40db8c6907520e4c89f8ea9074a4b340e0916507ba1bac39981ff02de23e445b8909120a23fc481863903d2232c9658829108a4af438c84b1096e16cc2db88fb12023c44311856b0a9905be18e92cd22f63b14966839303fe18cc0fd894f123223044a9816f03d223520b7c679056605ba0fdd2cd03fe18cc16e895703d2236c0fd831725960a6c3cb41e983d2015c5d042dd8b1a16e41d0884b102e17aa0ffc93508aa25520f1c2db0de206dc89f8ea9074a0b7428a81ff1086078c2de81c122ca0f742d886eb0c6a23c44a8858f0e8118d631a85930e8340144ce463591e623b42dc83a10b1a33d42f645bda59a43a4257913d0c6a12343a084510b7a23ba3a0c5931d263ae231ac4510b7a25520f1c3a5227e0b6c37881b71d520b740ff8843259a43a40f1825704aa0a5c149863522ca12bc89e8741091a23640de805707ba180c7ad47419d26341a31ac95106a224620f1c2dd259a0e9416d86f1036e3aa489f81ff21d2210c18e81e311ae114447381c122ca23b414d88c90a07015c08741ffa59a16f40ff88f111ca23cc47088ef0cf21bb45da8f83106e3c7496787ee83ff3a4c802874083c74ad40ea831d0c860b7c96688f111ca23cc46e863511a623240f1820500a208c42ac855f11d623b42db81ff0b1a140a469c29b11da1cc432a42dd85b61bc40db913f1d520e9447a82dd0b7b401495a42dd80ea0c7416e891711fe252c4a488e9128e0a5c14986ed109a251446985bd00ae08c42ab8942920f23c447288f311c223bc46486350dda3e0c41492ca91eb0b6c37881b7227e0e9418e82dd1ac5235e48d895506a223ba3f7c7ef11cd210e47a890706a223723cec62f0c6a25520dbc1b725811c0e33d894111fa24b449e893b11a218bc2dc8843259517be4ab8905129e235c14d85ee8de345b432ac1bd07b90cce38186f112ad05be0fd8655062e4b2c41487a5108a1e74199816f257945b6044916ca2e31ccc2b5516f88aa246a8b6c2b918d20bfc1e89102a27b245489e893e85b731a41d483a5063a0b6c1fc812f036e03140854fc9802e092a16dd13f074a3f2406282daa2cb07048e84fc9a27e0e9463483a925aa0b6e7e482daa28706f418e8089021d38260de8e08a27f0c741d38ce88d1f06bc347513d86a2239a4acc6f712b144b649e893f0dda2502893c04b2311447637a87010dda254a88dcc711d510b7680282dca21707240f950ef929e115449850e991ca244c1a889349d63196432d87369d5b14ac2b546f592a2255437a89588d1f0ea47254417882e1a3c3144ea98cb60eac18c4e7f874e197410783189c9704ac0c84e09863a042a6e0c1612566055a095d3610255358e4a4891706a223a2638c20b18e133a60de83d698e3084410243a5874a31a60de831d07ad316634191be97071a7c21189349703239c478848d11c9079e0f382dc840b03249764201840a0802518c20300fe28c2565c165109e43ba03acc5900ea0224674407580ea3aa462c801f0082023472583eb229e10cc3a5874d0f7a1f543be8f45083613a475683e5092e145456580f300ae06b423186610e0a31a42b54acb80ea3aa462c808d1c96453c3a68f45010a40d42368e091d5a358c3a383430dae106c0308b8317021a2c6e0842b02c203d4432468b80820fac21c8edd1dc119ae2738697159501d603a8ce90112316203ac07518b10b660b6911518e2338a03ac08d010a392c6b180750dae19ac0ed868b10c101d600f8b83170211dc7e383fb00820fac96c853b0b9615b428784350bc23ac4200914f0e9e1d1c3a5874d10261d4c3de877d0b7e1b449468163229a458403a911b03b618a400285150a3a451473f8ead1b8208a416c9212a1a34e3489750b38af6099c17281cb0b5616b4297852720ea1a0c314848507f51a2e79287532216001489390d51c1119ae36b866b1d521a2c756503b88fa0fea345c08d1c961b5c02083eb08663f1c29d8b83170247049818eb1176a0ff42f1856f0da613948a885bf1c12202c34587491f623702335c01f00b6018c756874723824834758463f8cd618fc31e85a89d9f05b48234ecb8d06103c3634e8783d23a1a100c20100313b164978455128d1a1634286e08aef17f42bb4ebd84060a423c4c4a50702) (ReplayFast.packedGroup 6 0x3cb42b982ad0d2209e40429339048629d453783f90956129c3cc826302a610645288a611492019c00e81d9012a409218bc0dd010a2a72170cfa71e422c1210fc4df066d087604380dc83ff07fc06e8085147907fe04180dc83f703740e0c08514d1037606e8a6901fe03740e085e117262e642b781e9857e022441787b715662da457f851d103d070607f93a281bb0c5c10e80ff1f22153c2ff80dd15d22b94521919103d22a8c56a92c703fd037607f82f71f2217fc301854f0a76087417a82910bc20bac17c80dd232207a40fd8bd715820704046936c83f703fc2f082bd057607ec5638b7d1f4e14743a7880521e2165a0fdc281080215bc2e1880b0e923e847d381fa81bb03fc7c885ff0c06153c29d821d05ee0bd414885e1152a2a745468281080215bc10f85c305c2202c51e8fa101ba3754530431785ee0bd417582f91f8e0c5c3018a8485c315bc18c82e0862f0bd47e382f705d60be454280ff14860c5c1408a94862f0aec15e82f705ea03fc148824b0ada4e642ff85e1152a2a74546821f04d2098c51e82e194c200747dd8a0f0e9e1e4440982a90de620e210fca8d153a188430a82f505d629bc1ec86c7062d087607f821f05d60bdc118821d1f8d087e07f86210c2a0bdc17a82eb05f2157c30185ff0dc6087c170936f17322f6418c83d90d8e2ecc1e28699080628046bb89fc8633098c9cc4317878a1a644e042e1843e08a453485e101fe08742ae855f0c0617fc10f82b907da470c01a82f50c421b8c10a82eb05a2100c13183d915da2b9431086150d8e2b741e286991392280437b89fc85a30a042008d5c843f0bdc17582bd057e08b402a804f003108762ab8f9083ff375456a41fb9baa2aba0f4c02b2241078e6ea8ee31001075e01183e481ff17e407e80890bf22e442fc85f50bf603fc5e4808d057a0aec55f8fa70e9e1e445e78b5525a215ca0e0cfdf0792479c0b1816502da2f1207fc5f901fb0bdc17a82eb05f22a1206ec02f224103263a78e43100a10648fe859c807700ec78a4051898e418a01dc1bd01fe0c740eb80ff03820f3c07e80dd00a219341bc836706fa0c7415c80c9002a00fc01d90731d52185c39b85350bee0a4412140c980a20c747bb80bb0192006428681c10c9a087c29a81e30bfa14da0f1c0fd01ba03fc1be8737223615a20e0c31d01fe07040ebc2d30215070618e810700a2193407f81d70a1a07041ef41d7863a03fc1b38379020e090a07ec1fb01f907062c3853681fb0c740e080fd020e075c0e081e901fe0dec47c80dd08aa24120ebc1d701fa037407f837b06fa0c740e083df0756100c0f1894f11aa4474149831083c70a5c188911d0dea1bbc4ab41d781fa07040f480dd01fe0de41bd836706fa0d1418e81c107be0eac4834107874e0f7a07ec0ff06f61cd406e81c103d243bc07f837b06f203740e081e9062e03f407f834506fa0d9c1bd80dd038207a437581e303fe19e42c886a30f3a18b449940fd81fe0d141be836706f60de406e81c103d21bac39281e3107a20dc41f882d0f4a205c0eb821d01fa19e451b8107120a39fc16840fd81fe1bac0e081e901ba0dec1be895501fa24d2168c2a1146e16444a689570b6e17b210ec8ef146e23c20ebc8370f4a03fc1a2836706f603740e081e90e4a078c0eb81fb863a070428141e3a2de244a0ebc2d111b5041e1cd832e81fb18bc96540dd81fe382405d80c90cb20de41b3839301b90146083925501fe0de4083821d019a193c028831d0572075c08583cd01fa186421641d7805607ea0b7c7530eb9043e34b84eb1365041e8a183191c1203fc169810703c60de41bd837d063a0ae410f81d7021e05bc1708d111a2a33bc3e5869704a626d20b7c10f079e1ccc0b78cef1a221f2c12988e883af078c08380ff1c120b4c06481bd074a0cf418e80bb043e0c6450d81d705c214741bc837b06fa2e042c983d119ce13ac1f18a0c87a30de41b38393879e0e4a0ebc1e301fe3824169810714360c7410f831906f20dec1be8ce503ae0b86201917107a1075e5c081d705c10f4620192e6874b335428e8cc8867b2b0c28e8ab0863306f418c80ff1c120b4c05d810700a2078c1bc837b06ce0cf4042868f25aa02246678c9d197e33ac0b282dd12d10cf60838051067a0e860418be8867b06f48a1808e8633382406480ff05a6041c02881e306f20dec0368d070a3a337a10fc1bd0a05041e07f8107043e0de41bd831791de11544724107837a087c0f180ff06f20d9c18e81071c12032405d82d3062e0cf412c825f0f96159c9978e3b1cfe0b548a7933b06321d3470083cf1e8a11b48298310862f015c18b433d86f60df419e856b0806043c1f183a4867b3a7c76341b7803606da083c1bd00a2078c07f831d07421af4083805300c20cf47e282dc8743018402881e301fe0b4c16e8eb900c2097c1d0416f82de07421d2c92d08b624ca1d0c2dd1d01087e78a81bd0c8603fc18e92b70cde042c1e7873100ae087c2b2439385aa0c6219eceb904be3f1474042d585aa073c1068242862f080411642e191b2234424688ce85bb3a54683825319bd0b6e9bb833d0fed0b560e78018843f1974638831883a315ac78c856080a303fc1bc821f038207a41be837b269e0d9c8e6821f01fe0dec1be805109de3c44208938680a30b74028865d1f8d014610f81c100a2)) (q (ReplayFast.packedGroup 6 0xc861908f9e8597072c13182ca807b00f489847f18f5a0d823f7c48323e110a620684288d071a0c7658eef1ef51ede3e284bc8f4b11dc25545cd933617323ced12301011e5e230893c8e1f18ec0ec870e864b0c949d541bd837a3cba2eecf9d15e5083e2ec820f0bb91da68b090388be315d42f885d88e8313ac9a6457f884a109c2bf473789c603d48a28005222516ae30085aa8e6b17f435385a88e630f0c9544725895a4d3c35e47198a3a390a2dbc5b7269d1c0e79490a3001a3d5a37ac5ff185d1bc620883ea89fb13f495d46c78ade1e7a35ed2190b511ab613c868f84c63f9233dc57b04d64aaa33cd06b160519de32f865d07d119562958f348c873c9c79c463f85e20bb40cc46398b460fea31bc6b904d6486a137c14f04dd0c6e2a885d8863309b42bd85af005e43ec7b682e503963f0c1448377063207dc09d831b0c920b7a31ac67f1fc518be17d82ed0461132626492288c4b155c789462387520662310c3c5049e0aa230ec5750bea18fa282c6330cee1414305461988ce40aa2f7c465091d17b62b78b668baf096479687fd100e1d4c3a88f3900023f622e8c13f08fa3bbc1cf81988b7b094c03a4591a0ea16b2193c13b2779089662180a101123352050c25104b2095405081db1c8a0c9c112802b1f8a08a4739432784b2028412a81db04a2391400f8515229e1d1c3a587bd07ca10642c88db5064e106c7334327972e0144169909300623c945ad8b5d02a63f7483280db064e39bc0098091109e44946a78163079a02022c8c515003e453c3a587bd1065089612c80a118850266849809904490cee2c2833b207d027604e803102a60b4c21280da865311fc1fd40a1849a0ca412a825101422cf471e8c3723b215ec8f58fc707f6104428483d10a6a19142d685cf0bea49dc97043d18bfe14a41e885ac814301842c8857b1ed60b941d681cb23b21fc42fa91bb240a42cc04786ad059600ac92c9073050e028400c45918a4e0b94295857b1ed647648e285911876297419d83fb07d2104492c45918a56149c2bd8f6b238a3f1a194c24d0af616bc126825104aa16441948e3f0b7a15ec34886b91c92174492785ec8ba30ca4128824d04aa16442de86b91c921afc3488e3f167a47642bd85d11b56175c2f6c05108da139c2f5c01f2475175e19c824903a60b6a2e8c6b91c92476459e86bf0d2215ec00d85d100a20ce4124801703a6073c98983b300c61d347a28fff1c82062479d82908ba3006c23684e724750ca6126825104aa16442de857b00c23dac0e58fb505ca496c0ac85d703e207dc01585eb0d720dac2f685d10652100c62385ef124e24ac37b89208bdf17bc4ab86ff127917be37c870d128117b612685aa8bd7080c2d883910642041c2fe82308baf093412882550b2216f492d82e50af6103c2d745bd8af638f42d781cb0b7a07dc0158c3a8b7b15ec2d582e50d063dec2fe8e5a8b6f0fe4883913a8b2315ec8ec85af162638f45a381cb05ca41d419f8c3b00564afc0fb45898c661622028c0510112308a2c7c57b05ca3db487d852b075a0c642d740519bf201446f98cb704a209646f88dfb0c0e308a104c209052101460288df88acf0ffc14086d30b8d14de052882e896f012c2a583ec817717d42ee405180a237c46f98c23238200ac11480411bfa01648f58089196e007c032874f0c0e072c41788051bf6029405d905b1e59014625b8dfb0a6e37f42f88575219a47042a2883521463cac2ec8a3b011e175c0288687134609b484045378a6e34cc20084b71bf615ec61180250bfe47ac044840507f610cc65b84d908ca12fc0328df70e8e1d343e98f4509721b4c6ff930325de37d22afc5fd21ad14de0428c228a1b151485a44b7984612dc0448cb68a07202c83844b7984612dc8e08dfc896f00746f992d71ba91236071810a885b00341f544178d3e48ea1e8c6ad0c510f360188fd4835f06bc68043a5864a1ccc9d5439b8d1a049c8df4393876642aa1c3c3b321b50df631b835505890de632092f286cf0e1c7bd433d80d6058218fc643063d03be0779216859318ec0ec82c904350c661bb9184862f035406c82d302b90af61fa84db2111087612685151c8507fe04a876883f715bc20087ce83d31b6c80440fd94d203f45b482bf105d03f60fd8a6905ee0bd407e8b93010a4e8207ec1fb14d23f1c7c8919115662e6407e824d0ade14740f487b70bc62bfc1888f8d26062e1a0fdca6923822e420e0cdd11d32280207fc5e3062103f60e0939881bb037412680fd03f62e4c07f8b6904be07fc55940ff81fa2e4406e824d057203fc0f8822914d103fe07e8b9101ba093415e82b90aba07bc0158a6881fb037412691d901fe03f406e824d043a094c0ff8aae843b03fc06e824d158207fe041939881ff03f406e825904a24e7c5bc40fd81ba09348ec80fd01ba03fc12c8a8c81ff03f407f80dd049a0af415c821d0aba07fc0fb421d81fa037412682bd057207bc0ffc02f147903fe06e824d05ee0bac11880fe81fb0374126802b239208a40fd8bc904b22afc04480fc83f74e7c06e40ff8c4a185415c853103e1037607f81fb0bfe3e449d480dc83f707ec06e8085151907ee06e80ff03f6180c7c893a883f7100c10e81ff01fe07ec06e85e1062e0c640428a588633019c3a78085152a1f6c1e482bd057620143c888112716) (ReplayFast.packedGroup 6 0x148e1b58c5887a3148c1e847319d62404a363c05d0d8d0c5e01883168d07095439846618c921a0a2b3c5e70acd07ee02e81fa8337198488e40e781ce066a346c981137e261220ac68d082a18a20dcc1b9038612aa41bc4a7116e4ae223fc47f106d1f0e011801f17b91c2e38793688e03029400c434b8696249446a829912050d2e1a5829d053623321a5c8cb054623da1a3c3471216243c1a5890c8dfb0edc49a4333a25a0ccc4ac89548df3197c3e1445995ba430439c43598cfe20c21abc6fb144a288437c89ee869b216445d845911850d261a4899911fe273c1a689d8838337440e0870b0dfa1c044ff4353932e0d5c4ea835313e50d5e1ac83571399265e4cb89b306aa26821a4c3b906922662306c09b0062183406d4c71805a04ec0364adb876e46e21e3c69b15b60f1c0b1937b06c131a674182550dad07b60b681ec98470b0c20e80f5036d087e3a68f450efa1d1c3e9816d07fe087c0824bd98ef21ddc3b5875323e52f5e0b6901706861dda5e8c00522112f3e01480c0979320fc1524bc582da405a5d9c4e9174f05948564ba185de0f5a15fc423057e43da566c01d1c86078420c9048843f10f410f47df8c121f7c7e942cd84aa2b32117c2cd045d2a1613c8a849733096c1288074972700c4169814701f23c8a583c46d2325277623e8f3e85f3121c9a342bf97a2125a0f6c4e503d90ae615f82b905f20bac4ee459184da43e4008859091df05b4477482d879213ac0d4437786ee20b2524c3c909d627ba4aec3c9201d1b261608364839b3e1c0e6420588220fea0e6ce150912184c29a40c18136006205fc67f12ba1b22021c1cd0062010c58381f5040a02fc0608a48970f2e1c5fd4b918db613cc269423185d60bdc11891c8970f093c5ff4b819f6a01d25bec26104b201d24f8cfc500e90e4e34c904081e314547da81da81c7109c89d409985a600c40e5858104c640fc16592650afa0cd4143839320e6026407180ef01e117ce2f989f096f30d2c24a4b6988da41ba5aec26725d128de00792368af315e451b41f783ee24547424b478af609ac9274b09812a02d2581c0e70331071e28a81c703c12bfe97e884895e711949484add8d4e1ce256acfa11fde1a7c559d3971f7d20fe10a82a32502016216fc1cb04ca009c11481f31fd614b416f883f05da0a4493e90512009049609280189563028c0994aaf800a40a22c8c57b255616420f4d16103d12a161968e9294df072c2c84a6988ca0fea524d173231928de24083fa937f0a4c4df45ef8d2217ba517cfc5259a408250dc60717d1283e60690591829283618282ff0322135a500c57b04d62c4a4fec47d1fd915fe23b8fd7236a05442bf91a893e315d485f49eb8786472a340c9b506220f1c03a45b785de1a022d2c5a50b6d27a65fb8b5f17fd27265af8c4a861b0c3405a49c78586107407a80b2938315ec79e49b587862e9a3d7c7af25c926be35c85fd0b59267633f848892e7007400d8daa92df41ac7f6496d899624d24b5c48326be3f6a4b4c47f0cd925861d98f8b05211c767458248841309241d98208863317f485f407d805e3db417281cb063201f47a080190d1a105492c45918af616421d5c3ab0e3a46e24aec6130911256e2368050807703ec01d4953826a4b524a7c57b0495253605080669297252c4ae896b053625d24a5c94b12b60a744b0494b85320a8c4b6494992e60f8c4b749478c9640f24a1c151234e11f44a14945a6e601d24a1c09b005a04b41cf81992106039a221c41b0842370a05bc0b713e2110c4f540b788b611244f440b3816e000c05949078c0613cc483493d886647aa070c63f01c20662108c20b0422006249cc3b50d0124d6831899b0dc924be27783fb203e3f5c4f64213807e084a48ed07b04950db6125836d04890cf60dc833c8b7b09742de491b878640ba19ec37f067920ae77b8eb70bca3be2387c2f12061194e7ce8d00861b0c34387462d844615aa18ac62d062a20ac3294919a2fe3d6458247178cfa18f438b422584ae089248bcc8518d61a7c63a491585e20c041184913875a0b92101c203177d0b2618682c8920b0084482479b87f21e6a480c2611201236e2bd88da8e6b15e439a44fd829a13f22c7c2650b1d23fe1ab89c68dfb1bf447f490988ee4eca479c01b11f51e2607a88f28e5f0cac7b441af864606ba1a8c3511ee51326397878887370da41cd434f88221322163c34f058d241e98d938e8ff7006c3fd490584b63c7a1c7d3a7071d240600d931e808b006c96d4043808a010a47fc5e1145d05f69d3817c91f70984990446f87fa11ba47ac04125f523ce01191e28f0b094c3c248f18bf24932477c17300a123ae323842e91d30e1499448e7876e3dba1bec30b06f9211600480071e4a1d4c42247b385e23e5a1a3c7b3068e0d5448e48e18c2626ba46dc33904d6473a46cc13702fe403205dc5750175075e21081d691af1de43af8b09000a4452469d111202d22de25380cf0955212e06b926f01a521160b292ae90870afc0519258907f0bbc16f857c8b47168c018802b005e14ac28a8c7517da43dc60d4837890249622d1c8370cba149c2d185a70c8a0fec8ec906a906f00341f64833976a0954188482d8c8a3a42414cfc902610b462f2825905a20a040008f4c903f0a2c2c0824b048a0cd413b481786c609da3fbd3252139))) (q (q (ReplayFast.packedGroup 6 0x4545f586d31ed649e45ef803502fa1dbc8d68eeb07d504565f984fb0b6611dc7c5811520ca3e9432388e7086a1da208ac2810ade100402e814d02722f9c5ef8699078a2f2c7c28115232d3e2e27d825717ce45840a684f1236a1e6c20587049f071784200805d17de2f8c5f2856f04a6276420c8421236205245ee4f7b8bce0aa2167c031029210947bd89591ec610ec16782d305fa03b41ec81c49ef719dc1f485430cf1239e47384d09ee73dcc669808918813dde8a683e69ee7022c7b7c08d17d93dae27086fa8f8b100427087c49ed305247aed065084a1c12473c8e7099d26867a0847d19851a3634689a086df0dbc46181ee9eb349dc5e74f4d82c64d4a7a5c46b08d244a24b1d39b12c53d1e34080de862b0c54231490584a2404470340af8586007c05980af07c600244824f2388fa3c8a79ec1a51fc202ba3e2c4710f893cbe20e93728c1b04f43064f27a40e480216fd29f004f009c132929d05bd3c8e0a184aa9e3f10d421c85470a86089a78ec2cb02153c667f7875f0faa45d4059819708c53c4e0b281a6800705940014ee3a7624bc4933418f831e0a247874ecb94fe300c53d8e7f183112d63a984b49d8b2ffc1408c6e934326844c74eb38b0249ca4d0d13713413ac67d681bc99eb151467a49b393664362755c4110aed17f613382e51eda012c1d692a707d916c62fe85b08cc7151433190a29d53411463347158d321c5274fc013006a445c7ed4e99878605d26fdd14f02ca37ea74ac5e113613a2e136804a901f14ec407404b8af60054025824921fa4b82743c57b1d552f462108db696ff0b947b68f41075a43223e2c05d0ade1f148f04b7981ea21f24b4c25d266d24e621284270ed11b6e97c8b7c8c230fec23c842f0c22192c86345a582a216948d345f78db617dc2ec472f8e5e1cfa32dc65b1271033e067842a8af315e44e089691e81089e0e5833b04c6089c94a4b0d86763ed404e8b0c89e3053427847cd84c2422a3b6c09500420b0c3e6876d0ec248ba56bd099016528960bc901508751596759907f0ac913de27b8bd0825b05e421d848502591dae3a4876b221e018a3dcc8ef14490b1e16387b88b631ac42d849af9f5645048864227844e18a2289c51307f24a4235fc26b0af626ba1c5d39d04d615ec5a383390492005c0e781d305222efc17f82ed07664c4c35f838b0b5d28e66ea8fa3208d26e6012912a8c1b0b4c30648f7931601ac47b49b18af609b44e085ad0a2a1a448cf83e491a717949698281100e1e4c82247738d3e1d0e28e917f0e861f041fa8b7e8e8747548bf43bb89be234a0bbc037000a0eec3a1877302ee11b45bc90b691db120c56b44c9936223b44d284c91371234e0b688d31d9d0a9e86282a6932f28e41fa899695671a7c3a7874d100a3d145594e8583b639fe0fe8adc9c9311b48f6914e8193097c0644e3d84aa09640ed4e158816129a704c2591c8537fe8258d709bfb09640fe80649bf73c9c82340d5a1ca10a406a4df9a24e05e484646fb8df643aa0fec74f03fa1d1a6fbc51d0bad23568fa920e91430f140ba468f89ce1242224c8a1089611222c1c2870d1d0e3e34b908b008a1d341fa90dc836b098c0a6847d24920ce446a8513071e160c0da89ec819314740644df5a18216a26f9c913254d36fe1318dbe9be3151c6e8c5431aef4c6c9c94bd182fe4bda001c11900062f42380c3eb24ee1c021dfc02b016203cc4fd4219877e08641524d6388360fda6aed0910b8534ce0798d15805627ea67ac5810bb133a62c092211fe1232e46590ca99cf04fc4ea4cb798c6316641a8c5e819303240334b03a38233ba571ceb723823aea0fec79110261d4c0fe4add84b2422a4ffc1cb13fe3bba537c84f0e8e28d2512cbf902ce2fda50ec4e313dd27fe23e8031027e0e7c58149ef87fe11c44f749fb845239724f7cbd9202d27662b7891893ab3d741cf90f30331273e20d8b74939b213c3ec92ee8ee346543b882ae8aa70fa48ff85529207240c76749bf8822104c09846c7a382341225ac4b50d8d26ee60e80f5188512d641c84b5208d26ce177829081b7004c06d499993d6006c861877892b305e44ac80da932f49748374449889222b24c2c16d15c52606233853892b33d8c06949558c7e340219bd2a5066d228645084611439251e0b29016925f08f411a939507f519e621384250cf1154e0bc922c8747154c72e42e9a3823b0a0fec2590bca15bc14084010bae0b4479c8839208e0c4c2e181fd24a600dc1d182e8921f49dc1f3490b80363aba481c75b03f523fe00f825922963f623f6c49d1e810afe8a78f47057d1af6919930a8d0b1a14370868707f5195e25285b083db48cc0f6462181e639722e2c2b5218d141e13589ba877b4bac35e42178fda3d2c310417584aa236a005c2810bce0ff4369800b04a24a6c7a7874f0e8e086410b879110261d4c15485670b8a411c1de86570a0e14fc0ba82e891b7417403346ff84d615ec37f934a8e1b1a6c91d46ff826e0be237dd2a523c10be617c88da8def02fc1fd43578df60d5c37b870d0dfe28b237bc3570df627ec37b89f691ab04dc9ac412f826e04ba466c57b04ce16b2465cf6d1187244c75e48b795924b221c9c25707251c761338a6e8e0b11dc497407da3b601f218ac7050629105615d84148cbf197c4a3466187f21c721b8c3710cc1) (ReplayFast.packedGroup 6 0x4240a182e3015a30541e1824f04d2058c0b686cf1832028c277906511d61e92134c281080228e48cb8c1d0bce26e2056c143015a108466c90d503b507866098b5f02860b8c056807481971ff40a185b318920a045af8c49033a312c1e1886310be2efc1d38ba0804320540448021033a00b40a882b90eda0784065819d005a054415c826914aa111c0b68c2d08ee24e2223ca39277a30c2134c281234e06740168151057216cc0b28a39208e1d5c3be8447175209a40799366888f4ef40ed426982ca09340ce83c3202e1e042238961046622f438280ef087507868d3824d02a200b42008c2704d209b403a8c610ade14740f085e10bc63ba4188476d82a200b40658c49184a059482387570efa312c4b1901701e6138c9b38705189d0086010876d02aa067408487e9100230340b28a3912d23072400c28102aa16cc07a88010842336461889698bfe1642400c19d02ca21644b0885e8fd306740848c27182605944fd80f510b231848a681928edb10046248c11184a0a040b7402192d210042d9802100ea30546148ec502dd008640080f500422ea41e18acb084205b466c8c2d229a30c2010c2c3004203d461389fb0fd21db4630868123563172400cc13181a0a0412783c3100249b427689b98af609b42af8c2092d31ff44b1cc4b18922ea461248f782da059461642e385c619243278b8e90030f0c140840102ca2ea48cb80f50bca30723fec0f5182102b607a80ac8f6b05947064781868a06740b289630bba23da20fc45d24d907860538165004a25a43fe880110061d4c79287810f7a1df48cd89b922fe4d8c003811708ae107c0f087b5034927ee76d8f670f11205640a89fb01122eac2008c5f050230bc0b78bb118352ea61e1816515972ea48234a1b89c62b2a40ac81513f70224602488581ea2fd240ac0890f96317c40a8281080209b42bd91a718360fec0b78898902b321451c8cd902da059420c8c7d185e13bc44247e982ca025479e475b82da3b3c8888ce283c7078c3ad881514361fa2487d1eb121e3f1a40ac75b03c6327409c8d0719d61fa45f485e5050215bc200805d033a00ac4fd91eb1f8e039429d85c322be462c40a8cbf08ca1e4c8228cf70c1a3c723f4c1e31a091d6e0f18c9d080204e4675875b195e340c0b68ecf09c61d5c3f4857b17d247ac1fd8cdf8866119425d4caf9a0a2fa455cd1b7156f47ac517c4bf1e811d6e66f8d070eb6340c0b68a388eb7337c6838d0517d22adc55c8cd9147232bc0b2868b197d078e09c81e3145e1d6a7a3c163251928be8f58afd1ee64c0c7e3802b13f608a427792d90a9e15540ce8fc5145e0f747a34f7789f24a627b9c02b0b6647ac7e3853307ce33be33b80411f8e47ac0ce85b3086a143a672c677194f14cc00c83e70826143e27784770a663e441fd93850a1e0bbc17d820713da47ec78d935a83c704e40f1875b833a023a389c6851161078e09c81e30eb62a8c5528713134317fc50347138eb6325c64c8aa51546078c65185e523d63f1c9818ca719b2375428e83c909da108422a8803192220244d087130da6327a3adc1e30eb6333e2ff92d9158347ac7e38677156b189c4ec4a079f8e27662a187d78af63d0490c90c68eb7078c3eb8281080247ac7e393030cee14ec2a1875b13b234642f38a071a1a3b3c8ae8566940f1004560828109de46d421a89ed0ada170c8af8815198a1e4c0a292a103b527662b785e50b86202c7d08b048eb70a042008ce50ade17942e189d9102a1e4c3ad9045208e406c66e47d78802078c0ce80fd19e22ad466d91eb1f8e4c0c219853b0622147427687d7195a268467690a90f8a32ea4d0c543260611dc27791b5080a10d43b489ed0a9e155421381531f2a281c34080c28faf178c276851d0ade03d42108edb0f821efc40288130fae4c9c2df86ed08c5078e65085b303c6268401491eb1f8e49dc7bb49a1880232c4677828102de26820f1c5b3008249dc0f18bcf0f9633bc6888cc302ca28e24eccce5197215bc8af41e38f9632c467781e31a21184623e8ce68b4b13bc3d243bd827e12aa0b7c1650f1205bc03c41c9979e3bbc56f81c924fd04e608a8139077a022461e43bd811604e2139c42113b231da09cc115199e02345f441159ee6045409c808904e600b40a882b9077a18445fc43bd8cee17fc2d291b7077a0fea308c273234e0994308465789de419431a87a48c2302241398c39050205449818611128601446238f6b187d184696c90650bc2106437d427381122fe433b930301123e1461c8611253e1ffc2ff91b704e643ec29586568fff3e2c3ff46118b661a147c685ff14b2311c6078c3f0842179c3698a150af618427c6cf831f17179c2f28e7a9f0b4c0c27792d9236e178461c8f83253e1ffe6218281188e30ec11283c50ffe42527c1cc0f08421bea66cc5e513b124e649c9064995341943d2864717973d9447346fb986e310c4ec8c38827332549818cd919960a0409c8cd50bfe46dc96c84d919a21bec86a8050827332546658be10ade4c0c66c85e7050210045558fc723d614ec2e1880b102a3e843af875b160a3324114802b1cba03cc79c8001105e072c1f3841325b21c142a780b9175a32a208ac08b1ee613ec09c91b7022904e60468bda822b3dcc04684fb080a4c0c7c184fb080a03742f0867717de2f945f9856f0502)) (q (ReplayFast.packedGroup 6 0x10a1cec14d0e09086600581e3073a023410c8f6e8813180c6bb421989ea46dc5f785e5147a19dc140840100ba4cac2048f5f04322f7c296846d237a49045f3853b0676456a204c5e508360a0420087c317ba07ec5ef817f09064c642698be70da22b5428141fb8ade106c200805d08da02540fd879f0ece1f6446a421997be11b47da8be7237a2fbc2ff871c822b19fc362400b822a00dc166821902e6002c2478409088e136c233841b236e140435f8b99111d111e2ff8e4f0836028494d8e430e9a14542bd8f45088d10260b98115006e0b3410c848f001612e423384db083633e42048e52897333e4737448f8016390423384db083638ec204c0a1111d002e2008e3f16962d3c73184090bfe393494d800b0e8e39ac61e857b0d7e1d4c3e991eb1f8e10141fd9047086610442a184d908ca23bc25c843b17721b44387866508b1102671f801d0f0105ce10c82cd006e04540f18cc919a2119c20d817319aa46dc2808be119a2119c20d817319aa17fc5558aad0b6647ac7e385430af61afc1fd8411139a10ec02882fd0e1e121c5dc86e90cca1ac439c4173880201742b7817284330b3401b8115043231042d98e65008249dc73684db0836392441d8051179e36ca166c037022a0b34347848f0b8e17fc20284d90836392420445c7957230f2247c4010e2600743c0841b19f2394c14080a1129a310c3a7874d0f22204c7a28fc70a761f1c73d84e70bce170c2e382a907ea1bcc24747c789e640623c0cb49169a399c6fe8e4c8e272cec59b8e45003e37f471d468f806e2f8401b8cc903c6106c166868f1572335237fc3fb097e47aa347ccd9199517be52d8a57188637f461c42cd822a00dc10c87cb059a3994728841b129a1d342bd8f4523560fec73b84650d1d10269dd8050859b399467c8e728433334c01bc115006e086420487130f02106c04682cd04a24a6c66c8e430e9a14547a290a118fe15ec2ff8447a36e0fec2d484d90bdd0b3620d801f14ca2984627844709b617fc7248c25236e1bfc27f8c4b059a315a3c0c781003a02346398269001646dc27f8c7a8f0302346264713850208642d981e30f02023420d8cd917d62fbc23384db0bfe46dc27f81bf17e6179c36986850e262854225880f21691e060468be28813045401b821901fa0e74204808d1892007420d867718ba119c26d87c70bfe46dc27f8e4906221c3403a86ff184d14167c98ec08813023462d439d811a2f9210cc567011a2fb463a87cb04a231f40b8c46709b6106c4474037822a100427a87810fd20a040468801003e209420d889904a24a6c66c8e430e9e1d1c3a5874d0ea21e443a98f250ec23d148db8f39208e2a3c5458035000a00e401b83ed07d610cc45e8f5f186211b49a18171216e125420485050f521e8c10c839c917b10ac60e80b1016a118422e81d9141615644c44899803e46dc2234825803e46dc134481b8cda3cd2400c1e308362f8c66c91b717dd1fa63c08115011a2f9462d87e918911f1e20d87c68fd3106c27a91b70f8f3e4c6304781822a159c0468bed0f96007463a8a871506106c6fe8c85235615ec6448f3709ce39246174567811a317a186d319184d0b8e6428a87150607f2134cc5b18ee29dc5398dfc842f48fc1f2407b8ea63c9403d8a85023505ce3e3917e822b085c1348173022a0b8c18685ff0ace25343a387531e7200d433b83ed07d64b6455a4567861a17fc07e8b41140e30e2186c401061a0a046fb894d18861d3c4098fc7260614ec73d85670bce39bc2e1856d23690c3600f8e530ade097c28e93030622178c8cc859685c7007c61b8e3b167a2cec59b8b391bfa26847224173822a13ec8db808d09f605241719303080a178406e80c918c23234140929b11421d1c0ed875314ce3ce48238c31006a05cc1f58c7f086a1c12134c115061a1e04728894d04d21d1a3c0cd6f0f020074226cb5716a639cc6fe8e50861b045418687cb011a317c140825100ce1d1c8a68f410ea631f423e91f8861b1f2c00e808d18be2a1c5418dfd19090b8e00f8446854f206c97180d6842f045417182a7042e007c6078a4b148e304c27d8dfd236e307210bc115054e0b8c047801f089a13ec40087e9236e0944140842100ce390c3a3874b0ea61d8498184051e7232342f080050072085c1868f4e8fd33f643a7874710261fa2400c4211f2631842ff914d0af619ec62e8b99162e40ec613444d9892111c140914d0af6313c226903b18491fa63a98401107212d482386d11e8e3b2a153c2e3022a0a9c04689731b5636b457b8af51bfa36d42ff92d91b62002c9818db88e3336ec6de8afb15f237f2153c11505c602343f48ccf00361c6414080a11bee10844a68e430e9e1d1c3a587910ea61d849818f391cf600142f382a68e331c6472947e9803638ec59e8b3b166e2ce40508dfd0842390c72285150bfe17162bd85c48f0338ec2eb8e448edb23cc03a471984be108438c42e3822a0b8c3e58c1b18be00745438a831bfa3214140857b229a31f4226889907f5111e6248c5314c6297c6fe42e3822a02347288db3014225342108e430e8e35bc134c753229a3d048238e6d08fa23ba0f0c26100c9032e6ea8cd91006115c227902c815b102c47340218272078c40a819d011200840a1847d015a250c29084ef1fae2092056c19d0212032c0f08b5f033a) (q (ReplayFast.packedGroup 6 0x24b425c8b82862b008c03781e303f632ec3328ced090615bc07a84e90a3a3b6c27887bf0ec61df48148415034d0b1e00384430e720b1c75c8dc3228a3e4c048882f1d010b1e003844308561ce401b84e9229e1d2c3a687610faa1df47a28491092e11ac28282c71b9203d405991eb035a10cc1aa8314858f453c3a68f45092e38148ba93730b260c4403a84f3125a26ac19e83730706277c4ed89d106160b1a282ce050a2a453c3a5876116ea007c39c85051d7e3714741822904bb03d45d6882e800f1ce4200806f000e078c67884e9083615bc0258cbb09fa33b4241877304ba336a3b9c40100de078c2b7804b19761d9e04d882e84bb0974948807489fb01bc0f1840100ba05b449e8b26800f1ce427e8eb90052001c75a914f1d6e1d3c40287670452424c03a938b0f8e0c423b3d14f0e9a1df475b8b8901fa3a047c9844f08ae3c4c3458e0a800f15bc20084e320fa382c04d816d003e453c884874f0e8e1d3400380350f0640ac3be80c108ca069c0e5929101e63a045be851d159913f639c80fd09d2106c8a78e051c921d347a284fd0ece2e54763868b1c211d9e274841b0922119424b8cf922ea4dcc2c6831100ea13cc3b38e1b0c1a383a3b3c603141224ec09e80c71a2a380227ec41b16ea1ce476084fd19f2026c4178e828e7300dc389c06f011d1ba620188968db3180477446bf80363ec43a3874b0ea61d84347caaf1e71199620e80f522d2190e00082d88c6b205462d42d981ea0b621cac0f51efe03a2163c395058d18ae9ad829105fa0bb408546179f8e010467291ea8bfb0a0412a85fd00ce00d4321443d89d205b47678b75066e1d5c3be843c866f10040b683371d9d17f61e1825502ea019c3a7874d0f221df45e445d5811231da2e3c851101516f67678ef28b63234c5f38a6d14e2162612c81fd00cd0b6e0b28fab22c6411a095c09b027a0ce40cf82db060a0bfc0954571976200822b3cd15105e02e47ae45659eba4c0c0a98311271601d2070ca671dde2b7c04d813f067e3d7407044fd9d8238342b78b2289e301d42de869f05862b5c2cd44b989e61b2a25ac41b1c090986130931e887f2ee41fd441581223dc2124c8a7080622b2121c2490baa090a1f6c485090e49648d742f99ea22ed203dcf2524d601ea0f2c13d05f102b620d825d0f95012e8718faa806f02b40ce806f00c200dc02581e4875b106c0f3d239214105ce018857b04ce0b947b681cb11960eb446185270a5e0a4484981ef06060bbc10681e7082a0fea056c0ad03ca01bc2d985fc815b0674037808b02e5012e05685b30af6099c1728f6d00960fec1d68df307de0a44208830108750e762bd826705ca3db40e590ff075a26ca0f2c08b015a0674037803703ca02341ce841b07da31fc23384db087e20ec7248c1d1862144c71e888e887f079421f43ed811a07945f7439d833a01bc01b81e5011a04e40568c7f18c20e7433b828118ee4c0c19d8c8d0bc222847b581db036a30c21cec1e5011a32120f2c19d00de00dc056840100ba15bc04681e508360e748b3801f097231721cec19d00de00dc04681e5083615bc056840100ba2fac23384db0f42468c40986910d2e1a7c5f98be717da2f9427f860307a64c5441c41e5833a01bc09c801f096a0fb40f2839d096a01bc0ce8139003e09a4535817d2606309c3e2831083cb0e7425a806f033a04e400f856f04d2304c53584fb03ca309c3b791ad260606d431a44b580de067409c801f015a12d425cca7f14f637f225ac0ad18b90e76037819d0272007c1ce8c5f07db3f643a78747102612d21cec0ad18f90cee27d8404866b100402e856f0d3e358a171c32d207d02b604580ac859b4b4c34f8dcc815b067403785b3059a02b40bb82e51eda0cd46f98291041a0fb210cc5ff030314ac5ae41778af6458479b84b8815b06040ce806f04320b3404680ad08360b8c0bb867705020754200806f2656098c98c833b2732453c702874f0e8e1d2c40987531e7200d400283ed07d614ec2198435061a18a45478a8b186218ac9a1846d0f9215c20bbc19d00de08640c080ad011a007c171841b050213d416681d5096210042d98e3d00ce390c3a787470e961d3440987531e4a1d847a28f3900f200d400283ed07d614ec2a38433061a2a3c54581db02ee3d7c618934308da12543e4858882ef2a2c5478005091601bc2158c1d016a02c4187845d02ee270c5df89de861b15bc58042e3830206740378219011a0b8c12c8c8485c70b8c03340ad833a01bc10c8181011a007c134847709ea01bc2d983fb0ada0c341268e3d2732053427884fd0e0a02b4255430d85021004033874f0e8e204c3a98f39080a00d42f08d5c8303060427a808d236e317a0c0c19d00de08640468401073a31842b781811ebe4d0c613418180de067410c84f50ace02345358c61073a106c245801f059a304c21581fb184e05fc24191dd246a134c21c830d003e03f403a8b7d16a223cc72185e1062214540c086d903f215ac3328564873b06740378219003e03f427a808d0b66317c1348c6126060c447b49161236a304c3cd88f3086a0e7403a4525961a14947da44b5880212d217cc26b05f10e2e92d838a84bb09743b941b5a74e06d21cbc46d072d140e5cc8c68854f3d5415344b984ce264a247c3f91c31111e29485b087a30f4479a40438c2e) (ReplayFast.packedGroup 6 0x1ce406281e31bf6389404d882f004e0314003806f03c637ec7128bbd17761ce416e80670e8e3bdc3a9868b0b79031639c8029004e001c274841b05b603141348cc51c0a17f40784269818a1d9c39c40c5800e13a420d82db0e72009c1408401018a09a46628b29165a381c6e7914f1c0a09443a7888f0c6614647e3881307ea11ac23487b10a7620f42e485c30dde1a8a134c739004e03140ed813d01361ce401492910906121406a81319e2247aa062c41b09d200a40138007050216cc037834507860eec13b89a724da03149cc85fd1586343466280ff81363b7414883010b6d03164c688dd131e262c06383a510f211844c840278b6601bc062806101fe122c40a8021253e2ec40138007018a01bc07f848b026201840108bb1253e0a042008c1502de2eac61441318bca15bc14084010786095c82291970f1e1e340b6816b1f421d4c3f28599212a3cb479c830d1072145c01c92bd0ff214fa07fc0c50112031400380ff026210ac2f28281006e10040848c1701ea10840b782731856313482c826518ce095c43e413181fe031400380890bca0a040988a39208e31343ac826f0f223aa2098c16302ca05b461591a518e503fe06280070bca15bc01b840109d2106c469804b19b203fc2158089021204c4507816989d203d41594131821213a43fe82b281ff234c04480ff04de1aac61440ff93923092062c0070bca15bc140840100de031424581e3003e3e9c2eb825905a23a647dd85c70e9e146c18688390f22494c33a8573104d03160038281080201bc06281e3003e09642e3813104d10316062842b000e179414080370b6601bc274841b0e7203fc0b482c70c560acc07a8d1519610b1e4e1840313890ace374889482d3001c14080ff0836336446984e9080232ac07a8fc723d614ec219830d10163c6440640ff800e0a042008168818b001c140840100de031407f81e302d309642e38131861a14ec7e340ff818a001c2b7840109d2106c469804b19b203fc09881690566424c1148cc285674be42eb416999722c6458d8588826332f458f8b210b1103fe00380ff083633640628029026204f40b4860d05a6120c141c95923d505a69a48ce116e62dc42c44131800e106c66c88d30ece2dac66e8b6d0b1103fe2338902818b01bc06281e3003e09a2062c56f000e1004274841b009603145ef8a4f14a61622062c0070b624d242d8841b19b2144c5f1843d189d001e00380c501123182062c00700c216cc03780c501fe122c40a802105be001c06280ff091601840378021253e205460980f51756309c0b287890ec21dec9818681034903fe00380f7080213a42b780c50886012c003842b006e01748b380ff011213a462e8c270212304c82c80f500ea225434f84f30d96226a07fc401088615bc274804b006e0224221842b184e04246098c4901ea1474432814109e10316003806100de05a400380ff000e022400380c5005a15bc2008c5b09d2012c613813b0136120c036813104bb08f41fd40c580c201bc0628169891615c2062c0c501ff106c07bc08918b5031602e84010ade022462e916718b5001e200806f0e72001c24581e3003e031407b8dc908423ec48a282d90e9e001476088131f8e46d488492d90a7615b40b185e1252e16fa07bc00701ee11dc1fd84ef00de122c0f180c50e7216cc8a7874f100a03fc12e8419084244bc6e3867f26061e6c0b4853684bb00ac8a7874f100a381428a8cef260608a4188938b13e105a623b84ef0b660c449c58075028a4c1c3608bcb20c903fe03780070916078c8a7874f100a03dc2b780c5003e03fc20c8421225e1c64348851d271103fe8a7874b0ec23e4c6dd87cb228a1e2498180911c020c44808876c81ef031403780070916078c8a7874d0efa03dc2108dc502da446207bc06f000e122c0f180c5229e1d343be81170e961d8400f87391f26381407b851501fd045e75f8f611b8d03fe11480ff09c605b469981a681ff09746e240f7818a01bc003848b03c6007c38c82d91d05031600380ff08ee13bc07b8b950e7200a407e8fc723d6101467785550aae10d42a78f5d0ed2397421380a9018a194207fc0f700de001c24581e30e7200dc760907d1c2211f4777813f073e066407691ea81ef001c07f847707f615bc39c802900de122c0f1914f0e9e1d1c4028753070603dc20c8909225e2df434883e30b3503de200914f0e8e1d4c0b4874d0efa15bc02e879f1e4a1d3c40988051c0a3e4c28d851725b2178498482c7082a05948cd847308ea01e400280390506045c15987b10c161e9c3d1832f01ee0f040d2441581fa159c707438388022b7c09f809b04823a7c00c42c781fa15943e540ff80de001c24581e30ade1ce40148037080201748a7874f0e8e1d34402879f0efa119416380ff07061064673841509c605b483e81a71a66383a20ac0fd171a3afc2928075062a4e2c1884383806e001c037848b03c61ce4014856f058e03fc8a7874f100a381428a89ff062a0c449c58b80862b0c5483e93031c1d0c569818ebe858f453c3a6877d0e9e201428e825f1f26166c20c844f08ae44643488b8b1e2605b470640ff81fa01bc741907d01c23802003c03700de001c2158443058e078c6568cf109d2008c07a866503f633b465d831519b60cf411085b30c56225420184f301fe225a19ec16100ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c01b84e90836009c16d803d01c2122c215841b09d202240848c0d02d2008c74a40e1800e00f40138281004a10042d9806f0af60e2c79b808901e21b5c12e8c18807b13a420d802705b60a04012848b085600dc20085b300de00f40ac892d11f203c4315840310ca24c407a85e71b4213cc6d4403d800e01bc01b8025004e0a04274841b091610ac20085b30af60e2c79b8161125a23e407885010c561b5c43283c308c2247c3998932804f13a40128027007a02246098ba7184d00f600380270af60094245842b083613a401b8f3701120424609802301ea26c444a86010a01009e20d84e9000e1004013803d04d60b7c19782c7184d00f61398027800e15ec012848b0856106c01b85b300de0e2c0b08f37004e23e4315886501ea32b45ba8dc4804f122c01b8025000e01bc2d9838b0836058421584e9125a15ec79b85010c0224c4200805d0b6a459c0138cec804b00940708007007a319413691a701ee0a040448c2b18ce2ea41e1841e804b106c27480e1000e00f420085b300de09b4197808902e6309401286f5136103860038327007b01bc00380370b6600f4389807b84d64e742bd8fc7008247ac37c8f4108220f4429992e11d3a4a9a01ec0e1007a01bc03d81e31bf6001c2d981730e7200a418a84e302da3b3c3aa87570e921df494d90171c050c566fd82810b663f1c02091eb0df2427c18a914d2356385c71485e71d310c5671086d707ce3a640e985330bc21f5a070c0070b6601bc10480070af601bc03d81e3007a16cc0b98f3701c20c5419bcffb1d9d0c5601482810dae140c1e18e9900ce17843a787470e9a1e443a9877d054a3ce401a840509b220fa070c00701c2138c0b68ecf0eaa1d5c3a4877d2536405c62540e18af63cdc86a8c7280f7038401e84e908360b6c18a8aa717be2aa403d80070af609ac8f58f4108220f446614315800e01ec2d9806f041304f42bd826b06722d1c104882280f7001c03d803d09d2106c16d80e108020a040788cc117be15ec1fd8cc323d612fc8db40e1800e029e8a7874d1e8a2cc481a407b800e029c01e809b00f613a42d9806f0af605cc79b80e1062a24f419b4315800e15ec79b80e1091600dc6858abb157a17fc7e38f41236e150c24384850a022ee4336857705931ac440b40e197ce0eec5f5407b88360a04003801f229e2dd43a787470e9a38143c887531e8a3ce482390350072058c2328133065a01ec9dd86d680f70f0c12a8a3305920a9201ec00700de1ce401e81e301c20c5407e8007080216cc037857b04d605cc03d86c302a619ec7ae8a0120d217fc2ad8f8706221b84201833280f715ec7058165229e1d1c1fd846500f50c56014809b027a1ad409e809b01fa09ac533833925222d1c4118b8905aa0e1c06a40e180de00f40f180e1000e453c3a38f250ea6100418a83a58af6453470583fb02ca466c232926a862b01d41c181ed062a0c420f6d14f0e9a1df40f687b526c50e0e705907d1d69038603780070b6605cc037803d03c61ce4003914f0e8e1f4c01480fd006e1004037857b01c23cdc75a84e302da47ac66f8f4085bf100416f432f82ca11b47d5807b0fb100f620d84e90e72001c200803d04e60b1c16fccbb02ca11b47d587d904d601ea163c41b09d2001c5ba8e491c1e2ae47064273883613a40038401004e32ec0b2846d139a2f6467681a923561a0201ec03d04e64d2409e809b09161ce40148ced09fa15b48f583fb067226fc78880d484e7453c3a68f4515e640d201ec007083613a439c8401004e00f407893bb19d903c60b692ef22c601e201ec00709d210042bd8f3719da05b423384fd25de16ec333402780ea453c702874d0a2a3d1424b87410d220c443008362800f16cc037803d00c203c4245881500422ec416f8037000e009c01e80f1091601840378021253e076c5d889bb17522eac61840f1807a009c07885d484bb0f0c274802323961de43bb875f0ea61a3a078c25d09d2009c07892450856001c01b89bb021230740b488950cca179c63f84f3191903c601e80270baa03c412ec089007903c601e8027000e13a420d82db18622d7c01e802d004e001c274841b05b630c409d806d03b60eec63f80c589060974290403d804e001c01b806f018a122c0f18dfb01e209a460e8b0b1b4a11f41398dbd0056072c01e82c720223f3c0a2822101460ecc3828198858f0a040ed8e990bc2179c20284f91bd909ce60e828108024a6c6f2874f10263f1c1fd93030a7615b46f685e70b8503c6003806f018a122c0f18dfb004e03c41398b2b165e0b1c2928e2e858f37ec14081db1d3217842f3840509f238da139ceef02c6411c3aa874900ce144c71e40f1800e01bc062848b03c637ec013828101e2381c128929b1c5e1d3c3c893031c6e0f247bd40f19dde026c0b190470eaa1d2403389051c790316013800700de031407881e31bb609a68a791450e8e00149da40f1804e0314922842b000e0a0401b85b300de13a439c80f104d200ac2748027000e1afc70285fd1bca145498081da81e300dc00380c50856009c922873909d20a042d9806f01e209a665980f50cca3434139862b056609a444a427393860b1c134c4f30bce3462078c027000e0a04200801f087a453c35f87191bc237943a782511f8e204c29c853b07ea170c2f387c71bd90316013800700de) (ReplayFast.packedGroup 6 0x21c2140c4e302da21d207bc025050203dc15a815104e6317a15ac2811826008c21082d918b90a060448025804a2f940128007160633ca139c50d0e0509a680380f6813b0274357425d81ea2f7207bc025000e03dc679800703f7022463140f7804a07ec07b825d004a02240fd425d98be428c8138f29086600d493a8c5d048712fc7f641fb96062f920f6d1c1196105ae0038c78804b00940b58ec7000e4704766416b98c2009600381ed004a05ac8a7907d0e961d343b0877d0f1207ec75f8ec903fb13bc8da8fc70b9610120fdc00705d213bc96c9303204e0c446e584ed1f8e00a478985430c4a18820b5c1ed02d600940038ec913fa383a0b5c1ed238207ec0038e1303da009423e8007173603f400f8fc723d60fec98185430ada0c440fe84ef25b210d42f089ed04c205aa0fec1ed004a001c0378ec313fe1cdc6e541fb83da00940378007238203f45cd8e131d123e4c2108dcb0d1642a2012c007004a453c3a68f4522b22b8a012c1fb1d6e001c12181d509d2453c20d821f004a1d347078ebf03fa371a121ce1b096a2b8a0fdd1c103f507f67a284830c1a25120fdc0071d7613a48a7841b043e3b24724874d1f260ba47098f4525fe009424193731b96183403a41ed80c21c4a0e4cda31c4638ac20e913522ea38ca0b7c3f1104201c20b5c14500e9030660b84ef183100e67c08066806f03d460f402589d203d47d8841d036e1d343be8f45035a069c7979175092e0c2c1be816b1f3500860b2876b0ef23c4a005c48b09d205840d383731c3d001e03785b3006e001c010813900c2002c0128039018205bc015894d0e8e1d4c79c80350af6099c7b681cb21fe18ac02c416f80de001c0108139006e018404740c18072001c03780210272018400580371872181c728403980de001c0108139006e007c226806f000e008409c816f006e0094030894d0e8e1d4c79c8039000a00d43a587610e9e204c3c882810142002c060802b03aa1004114805901e607242f285d705a20c34189821b0fea3dd20e4c01f1b6a1084058416f80de001c0108139006e007c2268037000e394c012806f004204e403081c90182002c2b78dad23d6345498180e50622042c2f18901059601d2012c00700de008409c8061001616cc0b9800700de008409c8061001600dc2d9802502de07240f680310c2d07b614084010cee3f1c981853b129a1d3c409830d16b639ec2f388a10a4a076a0e4c01f0f0105be01b8021000e39345a0806f027201840058025006216cc7e3804123d6329c01b800700de008409c8061001600940208fd11c9a394c5a080fd2606345418880fb039201443e281cb0a4a393c78d8656804b30e452b8a5b188607f44a64021804a0224010411785ca3db40e5836f073900860108007006e122c6208a5d14b200942d9806f01e33a2c7a0826d0bfe46dc2bc83eb1d561402010c02101120092010c0250042122c00380370802017461c81091886303c2b7841d01e20994215802322ce07ec61f805116be30ec3ff822509e621f422e89aa81e300dc0038c43187217940108f8281c317fc1148d151d5a03949a040c181c230e2012c00700de002c01080370b66072c012857b04ce3db474e90ff273218ac148830305de1ce401591fa804b001c037800b0042122c01b85b3004a0a0407080c102b210ac20d88f90c5600ac0208d150e01030601b800700420094070806f0016122c215841b00560a040e585b300de3f1c8f583e701e203046d78ccd168a2d0c74240f1868a08940b088e511f208d4953818b11d903865f08a5714b6310c73f8c0e804b00dc00380211b5a332c729801b004a07ec0284025806e001c729856f004236b420e806f001630e401581cb0916100402e842b22ce393c01280750183098c19c82cb091a072c7e38d15048500966d6841d1996006c729848b068a1f3419e874b08ba1d848a44021804a001c01b80210af609b419391db0112014452e89cd187e4584194881b188100860128089083600940108007006e310c2f286fb1fea09bc09d8c3b12b60cd201ec0411eb10096003806f001616cc0b9800700de002c010803708020174012805108da00f466a8be1237a3334849822919a500f620d80310042001c01b80a1003e390c2f78515089a009e11488f5204100960e580310136030401a8025105e2f82012c0a111263ce2010c007006e30e40448037000e332c037800b187210042d9805d02e6394c2b7876700a211b420d801f066a1e7c03a87bb26223ed2003c0e101e200f41408027004a10040038089182e05bc615400781c203c40308027000e01bc40a858f00410386078806101c2001c01e8027004a15ec79b808918e61d6c60b40f1807a009c01280070b6601bc0f18dfb04d203c46cf8c0d229a3684271816d1d9e1d5c3be807b202e3672078c03d004e01bc0f18269004a001c2bd8f3721aa0cdc6eb40e1804e01bc0f180070042050c87d403d804e01bc01e81e3000e09b42bd808918b618d432a8020807b009401e800701c2110c210914d1b3641f46e240e1800e15ec01e8027004a10048a78e050e8e1d3428a87531e4a1df41d28383022e280418c807503da0c4201ec007004a00f486a8442807b0094003914f0e9a1df42bd8f3701fa00dc7028515022e0ad42ff91b70cee3d045dc90c70b521ac42804027804a)) (q (ReplayFast.packedGroup 6 0x239c7e3840505b6150c30241a380d2005c0a98021004a001c0378193045e0cf41e4834f011e0e0c27c8373034622fa1c1ce3920fa3c1a1b9c007045e054c27c921f10b20dbe7b191ea869f054c6878d1b09c613e445f433d832622e2060cd0f09c625c427c84031a3617a44ba406994ce005e0108025000e005c1dc806901820dcc6f540c1800e008403480f5002e0ee41a7802480d3005c0108f7700d23ddc0a2847d033101a63d9806f0c463f3a00bc021004a001c03780171a2e37ac03491471c6901a66f580f51eee03041e48f0c802f00840128007002e0dbc1e4806902df37bc9818de680d300941e48021000e03d41c183a504b23ec400d87470e961d4c3b0833d02ca05bc034910d00f20fd420c829d21a10cf6003833c874b00841cfc007073b346c1c3d3031a250e0e003802106fa1cdc8a38e2c86fb001c07a8cc71436343a1b7c01700420094003836f06e7369c65a81651f4e1d343be903686df005c0108025000e03d41a7c3351f621d343be834387b606940b2833d9c724c0c7184335800e03d466382d182ca06943bc875f0f1108be0b2816d1c59005e0108025000e11f40a28017045e0f247bb8d1b0e6e3c1c0ccc4ef1951005e0a2847d0f3201bc5888fcf0672404400b809f01461c140cc83b3201620a482186af269e193c1c6422f8042009403780f5018107a627785a50d7606ac47340c1828a218c0478ba300ae18ac085834b0656100c11740ad89d203d420e81fa804302b4010832f05a202240568021018200940f489b5066a1b2c18b833d13e6409c48b433d880626d419b8cf50d9632240e092e31eaa1c1c22b891711210cde9d684c30ba60fa219ac1510cad07a601685fb09e607a40a882b90afd0b4605680210182009403782d0865f44d41ee42d1a00e0b444d38277226a26d41ee910102ba238a18bc4ed09d231ea168d007011e47ac02091c11fa244d433989b507ba44047f6815d097e08be493845b124102b61688021018200940568089045e1b5c63f8c4f04ae0c6418b8c7286331a7c20d8742862f05441398c7c845f02b4044802101820094271816d045e076c4f78c31027609cc642422f82da138c16880ad011203040108025045e0c5c4c289ef185604ec1398c74862f319c625841b22fe0d0c3dd422f82da01bc0a8894304e631ac4f78c2e815b0b443898021015a076c0128277134e4704117831909d22f5c77f40ad804a008413b89a723d6470411783170dae02b4778431788664704271816d062e26147728cfa862f3b5418b86c686333bcc68384e302da0c5e80b8f7f00cd0b46060802105a2099613281cb1fea3fb409d8660862b059450e42d185a21c4a16fcb7d04ae2f9a10fc067043e1b5a117c021045e0092168cafd23d508be4fe806f03264c344da83dd0daa2592010c0c10042053e0a79286804301bc010808e813313a408c402185a213a424580c1004a01bc02091c1096e0b7c04c8315004238bc08cc41b1c91008601484e909160964033874d1e8a0c640b2802102323eac07980910832016418b822f01b10c663ed91351c650c568f5843305a20264772806f0182122c16f91c109d238ac01084571c91026603780c105a2122c16f91c119862afc04c8d1086274dd4174cf7d1059026633b91c1083645643ee87bd22fe02643e542df896e19dc8f5809b027a067c35a81ed05be0c1c0c58fda85a301bc04782e905a2470477b42e985d20b4406080250d8e470471181651f4e1d343be91191c1214547da8e1a86170d3c1fd42e985a203049a4813d01361ad4037819f05bf00a47e391eb0cba152c21b843b060e12141cf42d18182054c0148fc723d619742a482d105b7169421a92d901ba1aba168c15312b2189c16b896e858f1a7c6e7426991c6177445a424396d23df44a341ed805203ec87990e51481072610f80668357419477585a48283409c24c8fec818305040f680c11836409c60b90a31e5210cc01a927504863062060c1ed0282122c9868c1b1842428c2fc902713fa13b421992d926660304606856d07fe45420a0c1c9004a03d421081ed021206ac2158269204e13640a08c770cca07fc63f91011861050681384d901ea10842fc88970bd20504163913518f607fc61a42c780de064c47b8872828303d421085f9112e17a481384d9028244d463d81fb1da221920a0c0f5084217e444b85e9204e008c16c84d918e607ec432814105f109a607a8c75190a13a433281ff112a0acc0fd886518fa30bc27985e91da106ae0f68109084203d4012806f261a06ac2fc902725b209a46468c7f0a8a14341e4816d23fe222c4e5887284d317e496c930d084203d403789fd0326143444b88730bd2059461a41aba61a07b407a802519120f2427689fd185e05943c48fe1035507ee1e1920283db02240e4c02500de03dc0e4808f03da47042158de51bb213a46e7841b0fb612d45ba8de90b1a377c2fd84f314110726037808f2382108407a80f7004a09a47d891451c0a1cdc3a68091012a1df47a281fb07b6072489a8f0a839344040e441fb83f63bfa134c0f501ee09a436384e903fe440466142b587921a5c7cc42698d8e199468541fb905e386a07bd00700de023c4fe91c101ee377c658907d1b4503de011842105b238ac04a91451a150096003802503f609a407b428182da0a0427c868107ba) (ReplayFast.packedGroup 6 0x1cc09e8099000e38d412c87db039238e471687c71c6104f600380250042005c0278011000201bc047807309d2345c66381650626346c05c813d09e621d4014804100b2115c23087c712f2261c4bd413d800e00840128017009e0044000806f011e01cc6638d1702ca0c4c68d80b909e62b1c01491eb1f8e010421c843500b2064410383a91a26180c6e840b9800e331c687884f0fb204aa039c0291df634240b48e271f4e3f1c020874f0e8e01643c18845042a4bc47da801f1d2e14740ef4063800e30ca01dc00717e1000601080170022001c027802500de03cc000808f01f600ec03184d909da13a477e8efb178234247138fa702ca1d343be91eb1f8e069421a83b91df2180c6f84063820603ec02b805301e6001c0318073018e02e409e877901d2069c0d6816507722ccc6638e390836373c2798e3107761a44301865b0e7504f600387491fde453c095d159198d01ce02b804d00a603cc003807302ca38d466382590fb6019c71c874d09e61df4468883f1276180c7184073834e22fc459877908061d2446082a105360a8c033926d198d018e68481691c4e059401c403b809e0094037808f01f6000401080170022001c4b0819105ea0bec1d483af0076136427684e91dfa47ac7e38435201610242a6403b82c6015c0798007034e01543bc80c70e9206bc20d8efb1f4e3422000c06f011e001c0108017069e0044117806f032603cc0278025005203ec081803b0172069c000805700c60da41bf82d5273219dc18383cf0a02259c149895e80c709e44a58403025500063bb87530ef21d2403c807307fe00040318d0e8077001c0108017069e0044117806f0326013c012804d00ae00ec02a813d116a22e414f88b2827b00a4119801902f247aa01dc02900760a0a095c9710532257a02ac34b0806248447e829911a10046027813d01360084037805525220ce41fc92d50342402c125812b002243920d0c3b31c960c041484055809e4d2403780551f5a013c09e8ba525bd0156027805526920dba098cefb1f26342202ac04f26920152038c8e311ba015c14c88c880ab013c09e806f13aa1214098404f802e0084003804f000601546ee80711b4e13a40b2846d17b2069c044803680ab001c0108017009e000c07a8055011201bc2158421013e01ac43e81a1110225844398165186506861a28025000e0a5414b82931116225c159887706d213b41908889109a227202ac017009e000c044810880070084012800700aa37740388deb196a369c12c800280ab00840ac802500de03d402a8069013f10ac443406982b2023c329862b085607a421093690f66039427984d50e42280a02ac06f004a0084003815901ea023c0c9822f069e216445f804d00ae18ac20183eb0f160d2a027cb5f00d2005c0108025000e013c6ee8deb196a13a43ed82591bde13cc6ee842b08363e4c6df89aa809f027c00b8021004a01bc0278055011d05a677d82591a11015607a842b084221941c0837b06d20dfc44d8883111221f402a8881177e080c2be887705ba0a840b44055852e0d4415987a909da13a44208330809f008400b809f00d20094037808f01ea120c1a2800700de10ac210886511160f24027888106722224426889d076a3af443b829f10fa08dc1fd404f89060a5414e829910fa0acc43b81a107f6015402788730476047c00c409f80d2120c00b8021004a001c03780f302124d6c315809f07822c3c6ee8b111bd632d427487db04b200e46f781630672402c2798133173a028c08586a91f8e0cac39f86030a990f0600380250042005c034810900de18ac04f848308561084029804d00ae3ef41e084d707d2136427684e909a6134477d8d091dfa1b740728e0902163be428a832b0c0618b21f4c00708420e941e483bb09e6346c7868f9304423a9a1e0c10900ae10ac0378021004a18ac0038d01065606bc26c84ed09d2280c77e84cd0e7a180c77c41af874a06bc1ddc9c3053226220d7c4c523d5027e0d79369013e25aa0f4c42b084223e448f829900ae233a034cb5f0042005c012806907d20dfc1e0800703d203d41a7806f085610841dd887d04060acc150887687d3008400b80250782001c0f480f5069e0d14037842b08420eec44583c905660ce4151888910ee213475e83b511390f060108017004a07a4037862b077703d421083bb0c8644521ddc00708423c0c6878f9304423a6a1d2c983137a0dce4ef829b080627821a7c4e309d23bd2034c021002e00940f480f500de023c0348021002e00940f480f50856108443281af26d2027c94941e9800e37746f58cb51bc609640e4406980de005c010802500d20084003842b03d221641a7886483d310ac0108025000e01bc31581e900ae0d2c201837302da06846f18ef5083a24b21b9c8bb089e22fa1a7c16d1bc6107477a41e980de0084012862b0856015c1a584031242113c48f406992aa10ac431886500d2100c227886880d321ac03482a31462216a034c85f053a21aa00bc0172512005c0aa802100d211dc0f4406980d2005c0aa80890212001c010803700de068e0c9822f10b101a65af8017804201bc00b815300d20cf40d1834f0f66023c8f580290876256401d9366869f01bc010801700d20cf4003822f0326054c27c808f06e6117445f433d82a611dc506808f05b711dc27785a50d76))) (q (q (ReplayFast.packedGroup 6 0x1c01280210002000c008804f00a601340b58c8b09d2001c1218c3280a7001c0448c6e809f000c029802d027601b4062804d004a013c0088021000e05ac6458007130a3202029c04d0042001c60f8021009a001c645804f004a0084008804d000e02b463c4011800601340388011005a054415c8f5c80230094010804d00a6000400883c3000e00dc0038c3305a2307a038c053009a0084012804f000e30cc18a8c8080a70134001800100420094003814300a6169432b8071006e042400883c310c61cb496c4071828624447ae4053809a000c0008021004a001c0378943006e042402783c30286218c1ee870f209a13e40968f2310d2219c799844510d9013e003804d00420004637404d8112000e0378003011d00460038c6e800700040108025000e0044026804f00a6000c77d8e3509d205943b58779128d000e012800700420004008804d009e38f402983c3000600a40ae806f00ce1d3c3a687910efa01c42748e2702ca010413481a51f7209dc0798d15105501c60038947058e389a029ced901323872027c0071a2e34246638cff09d2090a026c011000200840128007009a13bc027802900a638f403883c300e638d40b2914f0e9e1d343c8877d008210144a380eb034901ce1e1807308ba034a075c5e11f71034e033874d0efa1d3c3f583c3000e251c0d48e3102c64c0c9468e390da247a2039c0670e9a1df4003834280e3001c70e81db02ca3e9c3a68ee70efa4c0c4da90331769014e01484ef08ee001c68b8cc719fe0f0c12b8053203e3f1c02084050c4a0162029c165158e13bc23b80f3034a1de47d08f5d07f6031c202856d225e17847db404f80de00940108001002201340278e3d000e055c832841900a6034c033874d0efa01cc276847700e20fea069c15709de11dc32981ab09a101ce003894713d6369a029cdd31c3a076c07a8add00361d2c3b0910c809f001c67f8cb507860cd2026c011000200840128007045e013471e804f0786408c033404f9c3a41f436b404d800e331c67f83151a1d005e003837d196900460008021004a001c00880170906013402780290136014c71e80731df62f545e981db09d2019c1e1874f0e9a1eb43be83c7202e3c340b184f3163a13441968edd06820d841ad8691058203640208bcf039e072c11c81d31d460d4c32f897f0e1e088c8764073800e014c71e848300ce1d3c3a687ad0efa01cc1e180d302c6062c0c281a909b213a47eb8bc11dc200f2069c09b0052001c58e832d06c20d6c34f82c101b210640208bcf039604c474b4073800e3b6425a851d1dce345474740539a2e342467f84e90d3e095c7d483c30fc21f8c3d6877f06c23d3480b404f809e38f40298efb1bd6076c274899880a7058425880670e9e1d343d6877d00a601cc2748ddd018303d404f4073878627ac80b8ddd02c61a7c8be88ec80a73b646e984e90fb603d417c8868809f345c6848cff015a32d2026c01700de013c09f804c809f009400080070042004400b804f1c7a014c6f580f5003601943a6877d07b604f2029c007000200840128011002e013c71e8f370906014c276807182de01c41e180670e9a1df427780f5034a058c26881ab00ce1d343be80f5034a058c946914501224b646e083b10e4608f443d4071976a4c0c7734053800e38f4033874d0efa3cdc2b680530786472c00f8de7260637bc02ac5e904c1014e24184ef1e6e374c07a803910fe058c11e813301224512027cac7009e04fc7ae404f99fe0f0c65a80f5009e13b41ce404f9a2e33fc12b84ef10fe21a444683872545005e0008021004a001c00b804f1c7a014c02a8efb03923c0a02ac007069e019c3a6877d1e8a405c0b68ef508364dca029c007043e3b62027cd1700a6342200bc011000201bc00b8029013604fc77785d10c22034c31f80eb21c22c9402c40178042001c039800100420094003804f1c7a005c03380f50e9a374c6f1877d1789013e0008021004a001c65a8cff1a1e03d41e188d7239500460008021004a001c03780f3002213a4027805500e2345c0ed8e3d1236019a038c4830962026c01484e901e601c471e80670fb600e43a681630efa2c7426b8fdb035a0aec07f80c707860be420d8057077501c62748cff083607ea02ac00100420094003805500a6345a02ac4e90002009471e806703921d3436b877d078606b2029ccff130a343a027c4e909160004010802500de18ac385816100ae0152008c0f300020084012800700de0044014809b01f6040c0278bc11a122f0c0b48ed90786019c3a6877d035a06941a7816301fe2c7419f8307039e08041088212809f04fc2e8804d833e3d72008c00100420094003806f0c561c2c008816103d23772008c02500021c2c03780210c56001c029804d00ae00442778f3725b215b42f0804f0d1a13b41cf8e3d00e20494060813d9e1a4c0c78440c180ce1d3c3a588050f7a165c2cc85150d2244bc96681f106920302092c241024903066e98edb1d1d013e277847d1fae3cdc7de82770476123400c831d014628dc3b4864b10b9004601280010e1603cc010800700de2554008804f00e7138c2768f0726063c02027c0010042009471e8017800e00e4033816d0e9a378c36b877d13d500460038d1719fe343c1e1816d01810006027814f0022013c00b8021004a001c0378001011e) (ReplayFast.packedGroup 6 0x1c643404d8112000e00b80110006000402685ff236e46ac96c84d900d2001c03c80a71c4d01e68a7874d0efa001c0b2811903523aec1e48efc80d3001c6638cf31a12346c0b282e9025501360018011009a001c03c914f0e9a3d1471891591df10136000914d002f005c0348001002201bc0268089000e4ef40a88677152a03c2026c0170002000c008806918ca01341fc806f277a05440b9826d039a16bc2d580be80d3013423280010006005c008809f0e2646dc0698069000e453c5e387471dea213c71340d388f2126424e90f3017310ec8f5409f80de023c00b80110052243a034c00701723422008c001277e027c00084f309de136400885f50aea005c001806918ca45849d6832f0bb215144e0861d0bea463c13c8681106207049368c34818317d413591ba813f00049df80010aea0fec04f866301571044851409f800201a42fa89c1000600042ba806907f6005c008809f18ca09940e6409f8aea0fec01685f5240a054427c92eb08f211ec24c90fb05723d5c24785a90cda142429a83eb0c9a036a034c0110e25018e24e83fa80230224008403784d63cea008c00101ee000401b80030022057400b857523d605e40f682050875004601b800100224efa027c5f50aea3cec1c485a8806f00042ba91b5000200dc2fa8405093a3cfa01bc0010006013c01b405389b24efa01bc06f0326470498683dd0d021b5445c40178006027c0348017000e018c60f8007176631e200bc001229a005c02981550006027c0348007006e0424037819305023202034c08900a71c4c04f80010006005c0ab806f00f5005e04f8007002e0224084803700a610ac06080d310c9014e003809f0002005c0018089006e042403780530345005e04f80030002001c00b805300d213a47138d09228e3772034c001013e000c00b8053000e01bc05580eb01ea03040348ebb03fe384a075cddd0232369a055c007198e32d45d98d0880a711dc0298198802f000c04f8001000e01bc0c9822f0156014c00b86c307ba1a0445c401781d617fc029812525c6040c00383fb002e12641c18685066504960758403095d040e07583f90b3e100c25540eb8af603ac1fd8053000e08bc24d8017070613b445f40eb80a6001c1178685002e0e0c46088c70dde2312055c42b1176108406940538c021adc27c84ab00a6467204fc0010aea03ac1fd85f5240a000c04f8477065210ac055815b04ea268c04481090206476c1e841038bea46ec0448f3b0aea0fec902861d024a176409f802f046211fa055c0010aea03ac1fd809f08ee10ac08191ab015615d4194916107f611dc2fa8131138102ae8d58089021243ec2ba832922c20fec2fa9205237616a413a85290cda437c197868105d602ac3378b15024a0702081c089021243ec2ba83fb08ee10ac2fa91ab0c3a040c09285d9138204fe32285090a690496260813e820702242fa91bb04ea0cbc3408168813f00040758003013e062c2ba83fb0bea061204fc0010206027c0968001020615d42fa816d024a16a20b6c001020615d42fa816d277e1c7c18d416d8a2a01bc00080eb02060224084809f0856000c0c9857507f611941a693bf02ca05b426c8e210fbe368204fc5750bea027c9994103800203ac001816f0206062e0ad89a30259040e0b7842b00de000c0c980010aea03ac1fd85f521f602240e681091e7616a413a867f0912040c7c4416f800215d407583fb0bea05bc0c2c49f00d646ea0b7c00101d617d4001859082d3042443180f5183504fe2638440827b0d1c5da41318aea17d49028831273a19b2075c00100de03ac04780f78aea1bfc9df40eb81ee0004075812d8a024efa092c5f50aea46dc2a2871b0bb103ae037808f2382000c07b842b000215d4075812507f61a9c244841123d5049603780030326056408481038daa0d3442c88bb0e52114c45f40eb800217d42ba85a9119a03aa07fd1eb07ce3f1a075c00301ee0004062c575039a0fea04fc5f30d6e13e4029c4ab095e228c206842e809f17d433d400380a6000419380030002027c02793bb0189034e20d8ddc818b001c60f8c810cca31e204fc08900a501e60038d1280a7000c0008053009e4eec01d80071902273c63c4073a36e321a029c0012776013c001800100a601cc003834f229e1d343be80a71d762f1477a4073800e0d3c6848d0f17ae33ca029c053009e000c00080730002000c003806f0412007c76c83ad0dad01ce003806f041233fa029c04f0006000402983452776058400380730856001c03780f50842027c4aa88bb0c561c2c0b681e91d85014e0008003009e4eec003805300e7377465a89cf1bc5014e037842100460b641c586d6809f11f4026cf410001000e00180010aea0fec23e848508ca4414193804f011201cc274857507f61194026404f8002022463984e302da00843bb8ce3182d000e000857507f611948828003009e014c5e38bea80e7198c63e4053800244142ba83fb08ca000c5e3805280e3115c0d640538002013c8e08d0a809b05b4026404f82da13a4026d03500421f62001c0010aea0fec23e8465220a000c63984e302da00843a38025a29e2fa2001c0010aea0fec232847d004a44142ba83fb08fa000a012c00109c605b4363886100430ffc2fa87530fa601e425e82790da2463a008c6370a01000e8e08ef08003)) (q (ReplayFast.packedGroup 6 0x15d42fa801701a600cc2d491b905fa000404682ed021a0eac56d86910022071426c80c08067005c00080030bea02340698011091615d4902803323761a4433e91b915b60eac32282fd05ea0bb451d862f021a152409f86290b4600dc1b381ef002a1bc479f40378a2a071426c87c308360f941fd87bf08ca4682019c0170002000c04680d30c3a0044245842b0aea00cc01b815f07f624d424282fd05da10ec08681bb088100de00180110916034c00b8001006609c409b80c480673de42ba82671f0e1b947f683b7076a24740e6401781a600cc008848b002e3e2400180bb000218742158037074e0f6417883230386484201bc0d30066004400186910bea0004046861d1fda119401b84d9017d00de1ab8c88802f000c00b8036818329a405f40178066000c2fa85750bb2000404692050b4e04fc2d18231216600cc32280030b4e0044000806f0182005c1b58e908183000c01985a706ed005e2fa8575240a176409f85a7011a168c11880170a2a1a4410780bb05ca072c7f6828b01ce103c23281ef1eb6071426c87c30836085a05fc5eb17d900ce00185f50aea176405d8001011a034c30e8011091610ac8dd85a9017e030401990df051608d411983e701b603ac1ec832303861102075c1c10279036e0dd93be81830304001401181a6000c2ba85f5266600440108c7481a735cc00040bf8bea2332008c0030bea0042001c003009b022c000404984b21a5c27380670e9e1d344028f45210a427201ac41d2706422a008c33b000100368138f29001a15140df81bb0aa5000e0088003004200d40248c5318c231dc128841b1c86321428a804c8093000c01080010092013405f866309ea409a05fc6132149013625b85450bf233f47988560809300d400880210092013462f4049802200840698c5e806b008400084fb204e3214001800109f6409c1f080110042000427d90271c3602fc70486a10842113c22a8c1b143e05241534011800600845f78be30a3a28f4000801117d2106c8bf87c10f761efc4028f45006a17e4794854517ca12dc795804904a6429c5f98581103e13fc2fb873117d61a4404fc2bd0c3100d60108bec802313ec8138bec8007027c01080030b022a34548801118fe12dc64285f903ba3ca42a290a3009228ec2ec84350dbe158a008c01f00220eb463b4011800213ec8138c848007008404f8003003e00447ec87470ea61d3c40282590b0246d425b8677009a17e40ee8f290a8a3ecc2fb90a3006a012451d85d904f210d436f807707e6158c53a909d1539013600f8fd90e9a3d140268c7481571a5c27387f6809b440489a8c2f0cd63222008c00109ea02aa001c01f00223f643a387530b02000402684b70cee034c2fc8f290a8a428c3319333001a012451d86270c26187c27f873100061b32069c01f1fb21d347a2874718ea31f420d84db08ce186429e8e08809b13ec4fe9027185e31f453790eb0d5a31aa008c00118ba0ffc53580fd0396160402e80d318b6004460980311bf2317c85186630bf21514999804d01de184c30f8a3b09fe1b3439840d3800202fe27d80aba04e317a04fc001013e02345f7409f8b0200040108a3d147e2f945f690a31e5215142fc8013001a012451d85d90bb60cec32d800303f22fa45f3856908361a7c3348717175e2fcc2f48a12809b00c45c980028043023400040038396098c94785828003001c0008021188a00040038021013e00040018007004239a420d804d1caa028473a91b709b22cc44478e68809b00040038021188a001c0008021009a027e0448cd6809b00040038021188a00040018007004239a420d8e751cf239547c98e091c8e14541148d1501e6484c16088f5036e36da010c581009a17d49028fed004209b48ed89c1011246ec33f809f015619b204fc00118810086389804d1fda11942c080212382106c2fa800119a63944050894d1c861d3428a8f45277e278c2d4404d8b0200040268fed188201e62a290270bf2428c2ec91ff066e4daa034c26f04c9013604480010042106c02680692382334c7288d6f1c110136000804c80d3008403491c10056072c20d800119a62d645aa801f129a20bc8f5874b0e9a024407787611e8a01e472d869f092a125c236845d00a202c404d8db280f30b2c2c1406980024704728402180060004010404da38239ca010d1c11cc9005e1f686388023119c26d841b0fbe3d242c591668007001c0008011000602246224011a00e0004001930d01122e7c6204003800e00040018c450022001c000800300de39d466b8e55129a1d2c3b092d90bc2028427791b71cf24c0c73e801f16c22d8c8f58fc7086a150c2aa8557002e0084014833d1cba0f7472f83c501be031c33c402180a2007c5e88db71f2602541df8e46802f2d845b1903b0ada27b47dd81450d32397a008c0070002000c5b08b631f8e39d42a180111cf217fc3eb4011800600040038e711caa335c4a687471cea4c0c73e84e123d605e421987d30e9e20141ff806f0bd220bc7238f93160a10645e883f50c2223bc25d40038e26470400889fd00064e940008051277e39b472884d911de11c44a680210e8d00468e09007000627f40008051003e4c347398e6d1ca239dc7ec83ff11de11c48f584e1212e1d1a001ccd3000300440008007002e013400180690bfe2a5454c857880d3) (ReplayFast.packedGroup 6 0x1ec0868be880f701ec63b856f00fa0b84626410381ea0f6a03ec00100f631dc0128fa70e9e20147968c750a2e2044319851510261e443a381d50ade29d453c8a7314ee300499593a9223e151c03e82a9055a09e413d82151e1e03b4081830904361e1c08d8c7b212a1a4c6338745080e089a08dc6030cd215aa081c00114ea29e46008187031a30ac93d8c7280fb00043488061180201f413c8087187a0f0c1e48c6718f6098c7da82210c060564904407d80020ee460093a90a8e14ec88f86910ade29d476f85c118e61bcc21c890718f501ee012807b0002300453a8a790af60fec0418be9020630f4033874f0e9a1e443d6877d055209e463a807d0bfe034463380f7185641e48008c7281ef1214243866d06c61a44358836117720cb4805407d800201f46268c0101062fa400e857b07f6119407b826b168e4b847498c2b002a0cb403280810e8e058c792811a81ef00040818c01010615ec1fd83dd18ea17fc492815d0246049c07b8080820700040438c0081ef00544a7407d800229e4600807d1eda2fa413c88da80f7000403d8c671802034463d8087079230f203dc00118020f0c0438c3c804b009403d800101ee31dc600808317d2095463380d118f60f2408f407b810a00042d9807a804b00042d98025010a01ee0448c9d04aa09646b8807b1b01009608180250556085408e811717d1047607b8c7704aa09446338c4d24b6424c2bd82e51856305c1fd832d012a11941ae811c804b1e3c3a481170049047e04380a0822f0004086c0831801040e00080f718ee300413c8f6d189a09441d040f78002300412c83a081c303841fd40f1833a04e2035c3dd05862434035899481df437c9b88e8681d7205409c40e78da613944fa4033833a122c5da84eb006503863cd84cf0902266a06dc11721f5034630080d081a7179c59a40d18af609ac95640198c0215ec7b682e504ce233448985ab0d721a9c82885a310860062055c56f015503260338f211021005e3018016818b3e9c8ef830c80333db40e589130032083414840c1987a311c9a88c3a817f03848f540a5839600ac8f580ef008220bc05284830826427c37c8fc709de4b643828ca7023e34549818fe902160bb42e640bb8036417a055c5e31cc1027e19c8074812700046c7407789c6453c7fc87470fa6112c5b74073a6e60f54969406fa6fe211c13c85e505520e64838405d8f1245048ac405384f222da027d2d30d3e0f0c0278803042a1eac3648fea809f179496983c3167d013615285b5055900ee12c825f189100de2a288f10be100362fc8017001900d66448c5f0fb631d2019c6cb07ba1a045da86970bd2415c4f9402180a63922001c2590005004627582b4800f0f743658928800b0f0c34f8360800717a41c74001800a000c0008007011600cc0108c5517e2004463c841b18c6094494d8e430e8e1d3464385151e8a17fc8db84f51902186446f809e806700cc002800300de05ca019c033000a000c00080070116008460f8bf11076320464384f5236d00ce0018001000e00440468c78802300140018001000e13ec0108072800b01340088033009e00843488005000e00040018c8b18f2318c20d8fa70e8e1d347a2809f19023d7c9ae8c32800b001c0008003003e14440ce9305006e307c01d8c79152e382456e883b04b2146c28b87470e961d3401a87530ec23d1422e849501620fc4234846d08d60014049910900ee1f4413e8774809f00cc0088021000e000c64580010d22013c0a48007000613ec19d86770bc203740648f6918c6315464088ff02fa1454001800718aa30cc7da8a6f18dd013e00380010006007c01d803704b20cec2f08fbb0ada40ec60f8c33162e46d46404011802200040468037800e000c6454011802200dc019804f0002000c003808d18c631e46438fa704b2106c301874f0e9a323c4028f450155013e000876f003e000c003808d009e11dc3d2912f029a052420c914f0076321c3a7874b186631bc60f86030f5a1d84584910d0372323c160845d0d32395c1c9404f800202343b780dd0bc2000c0038c6318663204643825914de2c5c3018c6f183e491c0a682cf0192315201dc003000e318a01bc011080900ce000808d000600ea008c40309b2001c000800309ea13fc27d802117e200440e181bb037e06cc1fd868508ca000c0008007006e106c08c91ef009e38d46f58f0d179a070438380d10065013e8f7811908363e4c60f8c3318aa00c45e64037800605aa008c00109ea13fc26c856d09f60234008403381ae19045d7842d10950046001800700ba31e46458c8f1902106c34b93348007000404580030aea0fec00880030aea01e2008c0030002004427a93be8023000c9df8011000617d42ba800109f613fc0198135028e00dc37b85a8806f00040198011026a000c27d8037039a3d0201bc0030022000401981350bea051c38e40338006000427f84fb002217d42ba80331e7616a40df81b3006e035c1fd8647085100de1c2837112a63e244ce8fec806713fc27d85f5037e00cc9b280d70e1219342a48534806717d4018852f10960b4c0f583592375004600185f50002004400bc4f508090046001801101a615d42fa93328023000c069861d0022122c21585f50aea00040468017006616a48dc82fd05da043401b804f1f1206ec90840378006)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0c0ad40f790c621ac30183dc81cb138c276818a81ab018409c80d500e202242b782430bca33645828421089e11544018185029e202498189b503f21c540ad40d580e603ac026407383a647ac0e981bb03b205b40df80f7047603540e6841b03aa345411480e5011a09f4274807304020b2c849810a837707548e081d282db075410c80d4827b0cec04740f781ee075207fc52d0d823b5a07bc1d30916078c8e081d881ab074c0b680d503aa3f1c2a281d903c60a0420e81d9039a33640df808d04fa017410980f7277606ea07bc28100ba084c20e81d9039a33640df91d70fba1d841c589c7040103560ea808d04fa05b415284e9091600a48f58fc7027a07242a281cd03b2106c66c81bf236e17fc15381bb02f2140423380d11e8203fc10084110786093c78885770922035411987e102ba1eb407b42a7839a05b47e3854503b20a9420d8cd9157206fa152c1e303b247040ea422b8d2e13ac2f48a4912760e04511411b8456046a151c25916fa0874948820e8543112c5d78a18853f09647d7411781ea453c8a2874d01221df408b429d93ae407481d40bd817a016214dc4ed053317a44ae40018002221214bc00126ad0a560008b86852700044f4429180024872088c00102210a2e0008ae48507000457342818002324213ec001192909ee0008d4084eb0004603426980023022132c0011ad5092e0008d4e848700045fe424180022b6211dc001193908e60008d3084630004696422f800234a2111c0011a39087e0008d1e843b0004691421b8002349210bc0011af1084e0008c928423000469f420f800234da106c00117ed08260008d34840b000469d4203800235a2100c001193507fe0008d5483f7000460041f980022ffa0fac001148907be0008d5683db00045fd41eb800234820f4c00117f1077e0008d5283bb00046a241d9800232920eac0011941074e0008bda839b000464c41c980022a920e3c0011a7907160008d848387000469541c1800234ba0dfc001194506ee0008c9e837300046c541b3800235b20d7c0011b3106a60008d50834b00046c141a3800235d20d0c0011a8d067e0008d66833700046a541998002361a0c9c001180506360008d88831700046c64187800236520c2c00117e906060008d9082fb000460241738002364a0b7c0011a9905b60008c9682d700046af41698002350a0b2c0011ac1057e0008d9682b7000460541558002356a0a8c0011485051e0008aee827f0004568413d80022a8a09ac00115d904c60008aea82570004574412580022b3a091c25509c6266208fc1632231047620e89ae800b095c00287ad0f561f844019086822f45ac367410d88ca2f1a071c9e508aa115c45640c9945a118445840af84b2032203dc07100c6178420280010bc24b642f285e709f2364c6cb8d8d07fa01ec04481e280f7000427c92d91b1a02346a984d900f6128c252914f00ee1d346a0877d1716051469889eb176901ee00084f915e22bb40468d5300f61c9436183dd0d0220cc47185a7124501ee00084f915e22bb40468d5325b21064250807b1a62038c2d4821d0b5901ee00084f91b1a136407a8ff91a8247ac85e90ba80c701c40428063000202346a28d69000206742f092d91ace2b6407e85b300f6101498183110d0a178c3698d6b0fda1c9436183dd0d0224aa03dc0010bc24b646b38ad901fa16cc20293030946126425083110d0a0fec2f186d31ad6038c69180f5033621bc1bc895680c7000456c80fd0b66018c23b84ef011232641fd856d00f60c440708d69236e35ac00f80af04c201d40a2930720ca1b042058768815f00040468d450112326469b84ef1ad246dc6b5847706220fec2b6801f229e09843a580750ec2000456c87891a46054c16d407b800201ea03ec7611d5d018e0008063062201ee9818d6880c700046b386d30dd60ff42d984e101123f1c8f5808d193214ec219843100c640ec854856d1a4616fc8aa880a80c700046a28d67032634dc0b39151118e25f42b6806280e3000400c8025010a3592012cc5b003301ec00c85e5004a02140008071005617942b78089039632740268229003e019c7dd874f100a3cb428a8fc503ea37fc301856b11ea0c7a038c089010a00042f2856f1ab20b8464e401980f60064042804d800235fa00cc00100f60064012804d1b0217fc044857b193a019c3a7879100fa09e4038826b015e3a4c2d6836b134901c600085ff011a35240448c9d00ce1d3c3c8807d04f21d343be87ad0f06007c3038d590af635c41e1868300e20d945198691065a16a40e3894e80e300043038d59011232740ec8e05089e01c203ec0010c0e356415480af1ae24a8403e40af800203446c283c900fb02346a4404d810a01ea00cc0190bc2101200cc089010a000426c85e70b6636046c28c9d011a13cc6a48d7d07fa006401580291ab2349c94d80f50e9601dc3b0807d1a7100660008d7d0bce361457085b3003200041fe85e71b0a02346a48c9d00b63564128929b0e9e1d343a887910efa03446b883c300823d0441f8465009a1f3a03ec0af071635c203dcc75022e000408e84d900fa29d453c8c0117d201ec2f385e518f631dc04384f3021a30f463980670e8e1f4c9d4911f0a8610cc89c8c2b0af60604068843f088e14a4164411d80fa1012086c25501a2319a03ec5e10002) (ReplayFast.packedGroup 6 0x13fc19d81510326056c0fd801f08ce20ec3868119030a07e40f2820c815b020c02285ff005a0004024808f223e4ea431385430fae029e7a0810d005d020e8db8001000603540474045a36e0004039911f145e000403993a90a86447c2ff8087147a46dc01680450af60fec04184110d0e19b40344083a752150c88f85ff010e0fec208843b00d21544068870f08b101a639a8df4808b000451e87d70a01005e00b8f3e805b0c1417982ff0606186c32c933d03a214ac1164011848600440438048802315ec1fd80fd14d6004462d847918be17fc76985c4802300040538be48003020c1218083003209d4082808b009201140fd802d041a01a40c28001083a31440088193226a056a034c0830116012402281fb005a0834082801904ea106c8ac87dd0f7a45fc03481ec805b020c08980f1010601140fd801904ea022c024810503f2095c1e1869f015a0614016813b2202026c0c990671fee1eba078c345052501160418105261a011420184ef140a05f2022c105204e05f200ac46507f209141238015065a461c04040178bea2124146863704d6161c4b6904f002a4152001c087000613d404691b702f9000e0438003011a090a001c003010e04aa001c087011601cc0a580171ebe021c022812f011a061407880870846000c0ad412f810e0b9c0468268808b007c12c80f1010e16cc2b785e516a2011404686031f761a440fc84f523ba3d7c27b83d30e5d011627a848302fe134c7af80f1010e0ec409788d9008a086a00bc087002e02341064017810e022c03981cd04b203c400f841b160e139c046817d002e056a05dc023083a025412c8b0700ca11743a58761017504be5da83b1025d03c60d280f1010e4c0c095c08d02f903c604384f5034a11dc7f69161025603c40e782eb05ea185406e81350cde1b8c1ab81b12519073e0e7812b09ea11dc7f680e11ed206ac0a68087003e2df4032874f100a02340ad909503f1073e8a681cd810e052e046827481e3021c078412b88ee0fec2b684f51fda03848a68087035e061c0958f69039a01cc0a581aa839b021c0e081b30bd2240410b814d03550696043808d03f501c603881a48393238470a41c58c7a1b120dfc1f703e506ee0ad81930da609a20c5cc83010a062a0b6c6910bd5053e188857b003201cc20c816d02ca053c34886c3037505b600c807304e205b42d78b130d2206ee6e781c482db106400c80730a2a38120a7c01900e6094472185150b5217fc0b94105820a013c1344105803209d2035c06b17be020c106406b984e453c3a68f450e9e204c5278a53041a30bc0358c2b083638140828dcf178e18cc1f883f508d211ac41a93a9186614ec0a78c310fb6145c2c680c5103a16fc13f88472579053e617806b014e30aa035c20d14aa29440a78c310bfe01aa0a7d303186a453c3a6877d0e9e1e4412c820d0273011c14d40f798fa260463a40ef8d4209a2075c5fb1f810306424848309962bfa036c2592185012662080b5016230fc0608c4503d246dc2ff808317c2012461e84f900da311a05ac0c1188a02c40758c428163030462281e914ae296c0418c3917c202840248c3d236a11dc277856d003e019c3a7874b100a1d840778c430bca3eec6ea8f2d0d2218cc6208517225e4b642d286030832311c07090950d2610cc61d814502a601446078095016a02c418782c50f2a1d1423987c881df07a40608c4501062f84024914d1879036e2418189172103060f480471e523102024c0c10092036c62191ab187d03060f48c39229e1d347a2874f102620140508c470bce4cc462180ef0182139c20d81190922014402393a907e20fd49bf853b20ed030662385b3091630fc34280c10da6141a077cc390142453c3a78805188e4cc462185ff1881036e1af914e8093012406d40eb83d230e40418be10142179461f83fd0ade007c06d8fa71f7630f43a78747100a204c1588dd500a2310461b9303188e1a64055932d1875036e61f83fd0ade016c562908e8093310430192d9187a10142798c390092311a06aca2f223d01b60f484050dd6297452c84b10a0201ae4ec93a880c30f241ef80d2805f01c463c4019803215d41fd807901a9006600c808904d1006609c826d011200646328c7100c2072c14a826d011204e400c8c6518e200b40fc808b03d20f0c036806b1d2600bc78b8f41073605f44d485ff0b722692035c26d011204e400c8c6518e201840e781f9011607a41e1820d02a207d42d98961177e05f44b285ff02ce15e40c940618cc23d02017c57b1d26262c291906907b9006604480f7011206140118139005e0064211817d0bfe0174106857b13623cdc26f8192805f018413685b3005e04e4136808901b607e41e18185033a07b414a857b01de157c03540db8112061409c80d50bfe022c0f480db0cf6006206dc3450112017414940d5811205f2017c02f01b50186245806101d5013e027851d0112013c09c82530bca03542b7816d030a053c18c81f882db094c84d41398112090a027c089048605b409c80d50112013a0b6c13901aa02245af816d04de083402e818482db02240f6404f83f207b412b804e8287067c66c81548273022407bc08b03d1035606a808900c204e40ce8071102a07b4121929f0bca07e412b83c31762042400081850046108407b8143041a44343b28805212a)) (q (ReplayFast.packedGroup 6 0x19fc08a81c50c8e037a030c045005a00040078bf30d2e2f942f4800301620f242458011045601844fc867f244607144f0845513ed01863d98f15070222bc230845714560c945094045805a00040078bf30d2e2f942f4800301620f242748011008a08ac4a889250cfe1ecc78a8f332446038a022c403124224fc3d98f151e661e5c43440358a2a094c7da8be280670564084825d10d10016000800f17ca01cc01680030162498c9bc8be7065a0012007c02d001e096412f8c4901fa29ac1218b7d18be4ea478f911e801f003c3e380030002023c00780350bf217840168033008a318c2b78061005e1a5c98e406180ce000c05884ef005a15bc3a7874b100a1d842cc938b0d2201d489787a502a64c1c20c8c13121601aa022c003016200b4030874f0e9a1e443be8138806700d40168311008a00cc001803501ba11dc277800f0bf203848da8aa1191e0c4401680011e5a204428a8691225e1e9420580472752155c41b8dd518ae07c4131901d046e109c037d37f02ad011600180b1001e17e4647831700de00ba01ac40525b2136401a802f00ce1d3c4028045191e01be0168311000602c405786950d3a019c3a788051e5a2a7c54d88130f2212c408c8bc70a2e01ac1f88469103a011c0374045805a000c05893310fb6318a01ac835001f003c89a8045005a000c01a80b0808b000c000808f001e13bc0228404801f317c0078c8680c33e9c016400f805a003c019c8070ea23e9a007c02d0bca15bc2cb8515151205f401980030162018401787db191213cc03e8c2f090606243f786dd1c360ce411081cb04c604cc142800f037d01f600180b100ce1d347a2915880c300b42f2856f0b321a440198003016213bc98387a5225e01ac0a9841900ce306c3a5801b00f900ce00180b1005a0004019806108ee4b647eb85e101ba023c8da856d18d60f0c0ba806704f21d3c40285990d221e948978047223e10d49bf901d084e055a030c02f00ce1d3c4028c6b005a4b4c6434033800602c4016801109b213bc279802f0226265c019402d802200b46424045a4a24ea488f91c70b960c2c787402d8022318400180b1005a180c64683c908060114030889f1d6202da030c061000200445f78003016200b43018c8d18c248cc1ed40a7911a21a412488ab07ba0e0437688a880c3004400180b1005a100c13a91610bf2180c64684ed008a10d40c786e30fde30c45488a8d2752150c314800117de26ec22b84611416109c08c8c76808b00b400882750aaa4ea2016c011000602c496c8c77005a322c630800117de09d4274914f178e04643a783f107ea30c4409804727524dfc29d82790b8617242f386d1191a13cc3f7402d805a004441a8274805b0044642401780920004039805b00d61ee423887b6802b136c20b4011805a005413391d9020a00440688a892165004608280d5002a3db41448011002e030405380f1009201141798aa1153201845404105802a3db400880170182029c07880490c0201141798aa115322a0408383c909ca1b4c0974045808a029c0008beb01e201245f984e500220f2400b8bf10da60ff400a82e5065a15ec1fd80c10ee22f7c92d812707ba24aa022c02d014e31f400a82670af603c40248017021a16bc02284df0209043600a826723b20b9419680f1009215ec1fd85270a5e2ee4035914f1f1e0aba022c01504ce15ec00b85af008a041601786c316fd030600a80a70fe60b92053c0a7002b005401687ca815b1a6c12a80c0814f03c40248001002e029c51f8a3d0af605dc81f914d01a2496c1fd832d005e2fcc035847f09d63ed41cb8bdc814f45340788049002e029a022c3fb0b5e11940b64015805a005200ec06b09b2046200ac10d18d60344022817d0022007400180b10af63cdc03580ad003a000c94d87471e4a1d3c3c885b3016204140898251191215ec1e4801507f5007663e80ad003a0094008835f253502b600b8c86803b1b64008817d002e02b40248113008a04142bd8251003a40ec1fd806b00ca1d3c3a387911e4a00541e48c88802b0aa413c8014820b0124008812b020904360be800117da04d4086800318f904d6008801704b60d14043804907863d0423281350c02101427c8bc7005d04d600b8c8709621a141ee8c89020a1b4c4d4410d8092096c1a280110786000463e91ab07ba04142bd914d11c63cdc0ae4105805a005c6438049005a005c082810d191231f436984e50d0a04bc9518403128104be20189f4825b0d7c032410d800602c408285a1002e000420191b51e6e00bc08684eb04d60f740ae89208227044c644412b84d626d2082c405005a00045f68017020a13bc01780030162093401680110002019c3a7874d0f221df408683c9105a058c08982a904f23c3c04741138bce321a082c105021b00b46444105802e00b4643801101e201241e48017005a179c342810501a631f2082cf530f663c5407190bb089103c601680ac81ab00b40be40c189d6497a041c67f1e85005e016817d002e000404180030aea17d41fd80c1011d020e0168083015b021c0be4083805a012404180ad005a0112056cf3f261a11945e38c74810700b46448011005a0124022812d13ba01ac35e8c7c808b00045f640378002023a016c0010bfe00b42ba8037266620d46b9808e805b01148db84d90bfe00b404180ad010e) (ReplayFast.packedGroup 6 0x14c05a804b09f601bc01a8007000a0044043833b04ea064c13485e10ade096400f8fa71f761d1c348927b0ede0832029c053000a064c01a806f002231fc12c911f08164ea40038c81150229f4025841919b23e9c627874f18fa20143c893030a86151c0c5938b0ae61b5c13c9391044d014e029800704d2011c03780350022322c12c804b1f4e1d3c3a68c870f221df49818c8f09ca0a62029c3fd006a01bc0258007000a004402982750ade17947d3874f02fa204c98181bb22ae42d2029c06f07fa00d4002807d0ade17947d3874f0e8e204c93d93a9223e01ac29d8627081610ec02985c280fb00445468ac9008e01bc01a800500fa447c3f3840b08761d2417880ed1f624a6c0408c1d079a314a03ec01109c62a34564819d0096001400093a9223e32142198179081610ec2a3913905e203b40358ffd116e1b3c7e7903b047e3702037c06f0fca00040038bf1000a2fac1fe801117de15bc51e8073006a49ec5ef93a9223e14ec205843b061a014e178830100a501be000801100e600cc000841900222fbc01a800717e233645f1800517d6138c1fe856f00e6012c0378425223e00c4002800117d628f451f8073086605e421d9151211a0bc49c0406f80021d740258073147a106400287c317ba09748868bdf17da11f481d93a9223e151c205843b144a0bc411f88b68097001c01780350832001400880010096322c6408bf104b2260405a808704d1012e0028011009631fc003802f00022fbc00f841903cd012e215856f083200d466c8007005e0014008800100fa2fac5f18467059a2f9c02580b5010e01ca025c00500022fac1fe84df009601ba03ec0350bca106466c8007005e001400f8259008a2d447218c4f25f21b5a037c51317bd00d60038419000a00440008c5d17ca31846318035008a00ba030c00518ba0ff40088c610ade00045f2805b000a459c62e404588ce0ff42b7805b003e423c90683f70ea21eec032859307c900d60028c5d000e318c1fe801118c215bc0008be50832007c01a8049008a01ac7c98b670562312460987470f76019436d83e4808b0114609824308fa001c631801118c200045f2800518be4c0c88f8311081623cc04f8a24808b090c0028eef030642ec88f4035810e090a019c087016900363448c1a800f00cc0068049000e00b420c8005006a20d407b403580664c340a08c59006600340248007005a0014008806719121d3c564911f0f22189c205843b05e20bf4076879d04f215cc6424033806e0036043800102fa17e409e800d085500b6008824d005a09d46308fe704a2314a016c24d04b2097c9588242801f00140088c6118fe1af4646400780022fb428680058002003c0028be908ee3fb40168001001e2f945f885e5000a2fa423b8003016213bc51e8a3f00e6458400380330ed21904213810904ba2fb4981818f17e61b8c1e484ed014d00ce000800f000a2fa40039161236a13bc205879b26062fb2003c001001e00145f480332606001c000800f000a2fa423b84ef086a0382003c0030162001c0198001001e00145f4912f0d22419423b901f005a2f945f885e5147a28fc03980110d5e1da40418be705be1acc32483c322662fcc40387930ae60ab413c821501fe3a94018806e806700cc000800f000a2fa4008860525b100ce000800f000600145f4912f20ca00b45f28bf10bca01cc8da8477147a28fc35d86b3203a00cc11e803518da055a01ac189156100ce000800f17ca000c058800517d244bc35d8be7078600b416f84ef006626944cf8727018500ce000800f17ca000c058800517d244bc35d8be7078600b416f869100221cb439584c9135a11444db40078002003c5f680070002003c5f2800301622fcc1e4802d17c6032c5f840078002003c002930317d10016000800f17da018401a8001001e01cc01680050d3e2f9c019926317be000c05884e900fa3eac3ee87bd008a001c27986eb0916180c49d80cf22fe274c0cb82a1144100d6000800f000602c4274807d000e13cc030803480fb115c022c41b0002003c039802d000a1a7c5f3803324c62f7c34880030162001c27984e91f561f8c3bf81ad034e0ee40b18061008a01f401ac035141101f6000800f00e6031c066838d072208d47874045914a00d63018bec8067000c058800709e613a4007848b00022f74084825d083a10ac44a4005800602c400384f309d2003c245800100e600145ee810904ba00cc20e88a926fa22542058f04800b00040078be5000602c400283c317ce001c274807324c62f7c23684930fc2201401a80eb17e100d6000800f17ca00b42b785e50069001600180b1000e13cc274800f00022f94039802d016e01f40028921127e1cb40758045127502de00180b109d2003c0008bdd04ba10747cc407d800e000c05884e9001e00b40008be500e6498c5ef846d09261f84402806101d62fc42b780358b3200d42ca4061800e003c0008be500e600b42f085e51f822fc2002c007000602c4274848b0002003c5f28073005a05840ae80db000a01162f28bf0800f000c05884e9001e122c0008be5005a00445f983c90bd21a5c022800702c200140ae4045805a00040078bf30d2e2f9400180b1079213a42458011008a0184201807d0f660dfc78a837b0702043c454825304ba11845f18a2700621b9c801407d93e6))) (q (q (ReplayFast.packedGroup 6 0x136427d8017271a35ea009c00d002209d40ad80130ade09a40be85f9000a2812009c00d000201cc00882750d32090c12c85e90b32201c3a88a34801f17a4480400d800200440098bef001a2f940028beb001e00545f8856f0bca0ff45f6800500022fac5f484db000e106c8b3805f10ae21544298bdf0c0604dc28040158002004c0238f2917d9004e0438015003e004c01d80650e9a1df4006801d189a3e4c0028c730092009403581672231009600e800d0092005400f8013007601943a6877d189a3e4c017800f0672047c7f9401d802a004c01d801f000a01943a68f45003a4bbc627401d99f20052009c00f20c200340178263003e0054009841b003a05ec024810903ce001c0028c5d183209645bc401d803a318c61980bb183d007620d8005008a018460c80bb1859004e0079061001a00bc0038b971f6a424c009855d010e101400e80488027003c7da803105a6098c0e590611dc6424c0028011122a004c932850b0a62184c21d8a928027001c00282851eb60364009817907dd0056008800d18ee00140088c7f08ce021c5e38048801f003400a8025000a0044000800f17de2fac5f28be70ade0b7c2f28b650065003e0068015004a016c007801f005a0194002874f0e8e20149068c5d25a61b5a016c01f001e003400a8025000a00440968c7e802b003400380050022000400a8bef18c231fc63b8c8b03b600b4233828d010e3fc4024801f229e0cb426f83c3015a1d347a48a33191a1df460e82c10bf6405c0d68ce902c603cc04d92f520a900560068001002a010c126802d1fce3c9a021c0010022021c024828d1fe20cb4006800500862fac5f28be917ce1a7c92183c30fe21f82021c835003e0034043804900ca1d347a28005002231d448b92e518f900560028001005e32046378bf108ce007c00a400d810e0032007c0111c7a2df4630400d8096003400280110002012400784d909f21a1434083dd0086014c5f78be517e22fcc5f382df0bca1b4c388405389f2010c008801f00a631bc6458c63191e1af42f4826100d615b481d40538022014c630807511f60c42029c68109b2001c0088e3d00ce1d3c402879100a63234369812f01a5014e26c85e51e5a0ab415483e306e5010e002801100022fac0298c7e801f012c0068007000a0044000800f07f6129c348804317d631fc62e80af1901010e00384a70d2216142b68049000a0044021868107ba1b8403b801f00fa31bc6458c6300aa323a03ec04901ce004464680af062101de0008bf101ce2fca021c007094e1a44024804300d62ddc03b800117ba0124003810901ea138c210889480ef01dc03e930318bd01f600880af183a048c0ed407798de318c0918c1e808715b4024801100be11c403b8043003e38f403287470e9a49ec3be807e808700440008bef17e20b7c925400f8092012c006846508fa01ac007807d008601da03fd07918dd01de02f801100022f94630807518c6007c2b783fd21a60782021c00d00960124232847d00d6003c03e805f07f20044000840526064ea493b85e10a761984126892f04ee3f2c13c82850512173c8e3807f24e20854021806f00ed01fe008800117de2fc41fe924080fb00149818c7c801f012400683dd08fa01ac007847b000a012c370800d00be11941fc8011000201f40b380811f9601fc3408007000225c44a4897709ca12cc28a8bf30622323c4198e58810311ec23e8129215e3c3a03ec00500022fac029cc5d0dae062c6408699015d012e006801100020a347f68ff1219204a4147400d800a003427c804b0806212437e8f791fe5012e00684fb0092012c00380050002014c6bd806b00ee01bc03e4077800a01dc6404053801a13ec02484d90096001400084a500a6320403b8bf1183e045c61940538d220014008800100a62fac63f80af18b9014e360800d094a13ec024804b00de01ac80880a315920a72006c04b000e014c00684af235212a434886bb0d8240ec2329215010202740418087009201bc0354083800e46a481d80110002322c6318c1f1866020c5f8409da09e0dd48674083802209647d78032810300043e1800500222fac63f8c5d183230b464182590bd2482c7dd832d0ade433c640400d80960014000814d028a0124035800d00fb2fac8a38c18801b05140a6804900d60004025816700de01dc0068be517ba1a247928777170a4c345f9400da29e1d1c7929027001901de008800119162fc4631829f183d01be0248011000201bc5f785ed17b901be238804902ce0044037856f10423072037d27b10c1014e0258007000a00440008a3f1522177c54c8a8114d6293402d856f0bca0ff412c91b10ff6051452a404b810e001c01a815314ce0014000804900d6017c007804b147e2fac5f2847100a601bc256934f08f201dc7ee922517c60b5c90a836d051a495c5f84077800a3c4488f406f80022f940028beb147a28fc24d8fed203e2fc404e83fd23062f8a029c04914ce01ac0038035009600140008beb17e6139451f8be50792059c0a984af235212a4360921511d248940ca8fad037a25c2025c007006a299c0a9804900d6003c00280470096317464182591f4e1d3c3a687910efa0a6a025c04900d6001402586bd00ee32241fe8273191d012e024806b00ee0ff465b400f802200040078bee806b13e490f40078022) (ReplayFast.packedGroup 6 0x9940048011002613ac0188073002a000c02e8fb123de0afc10780f5228a1d34232824d007202443be816300163f6a009c00303b90046006803100e6005400480030022092c050800716623d22008c03100e6007400a400d802a00c40398001001a108c7c980110bf2180c00981af02ca02bc015822921ee49a44f34011802a00040188073001200342118f93000600440b2802b045247ac72e8439021643dc1958bb680234004004400d806201cc00680150846454a006c0012382000400484b1002a00c4039800308463e4c0088229005606a40ee914f014217945598e4324d2003200ac21d0002022403991c103823f1c29d80090006087c002811109d2453c3a78e49178e201411183f108ca3d041188f93018a4b4c0f582790442086a004c001005a000400a8009045e119c0468bc7043d002600a80050222002441d819e801343dc8a7883b0e961d3401b87d50efa47ac0468433033603d4274914507b606b45e38dcf13d606dc231800908d618c47468785145100560028015008a013200ac071000b001400a8023807e0772002c0150076008c0028033008600d401f821f02de066c0d4856f0ff601440d4819b003e01b4405842119b205a4023930303bd011e47980ab265a068201ac015006a01168e08000806b00d40004043849600fe04680008047008c01f80730116092c112825303424a7c0b4403f8046001412c8e3d014209440c68283046205ac0da81c708e200fc0c3914f0e8e3c9493d8fcd0ada0b8a01fc283036a071c00f8581207e0cb449b8fcc8047001412081dd043a09940cf808b004601cc5be825f03fe06d410790b108e23c947e6832d207e15b42c0927b036500ee0008015007617fc0468125027e281a01dc015006b02340b74015802a00040188073000a08bc01a82310076088c10e86bd0db208e201dc03521aa08c201ac1c3006a088c23e803100e6007c15180650e9e204c002822f09163f1c81d91c1260614ec2b681c104720ff403d845e806b00c40398005045e070c981821d0d7a08e200ac001000a00542d98035006f0a5c0cc403598a227f48e08204802b001400a80f5003201cc245800f229e1b648a2874d01ca02543be81ad07b61a0413d814f16f50056016848b000a005400793030842453c3a5876101ea02cc3de81d70c76451404b82b70e9a1df41ed874700b6057c0d780e50316051c057851708de27ac3524015811201cc7e3914f0e961d8400a8789270a40ec102400f80c606ca002c4ef0006001410f803500e600040ee8037204e46dc0d4800f049500de001800502dd003e2b78003084233640b4816f005608a498181df001e382493481a0806b000c00284770032092c0278fed03510016002803380e600c60448000800b00c40198fb10e9a1df43a788052606401c07a8035000a06ca01ac001260613bc8db80030916018c1ed815f1baa02940b24033806200047d8874b0e9a1ef43be92d9006645140eb8601012220bc14840338406040c0b94031800213bc202821d229e1d3c3a688050efa07f40e081c30bfe4c0c11882391baa0f6c69981ea805f13a408e401d872a3ec200ac547007e082c00e8bcf005a023400a802582de081404c804c802b023400e802d005200fc1058bcf002a151c10382fb05de01640b78205040603cc8a7874d0efa0f6c0b984f9006a0f5c0d183c320f2037c0cc8025225d00b60448072803b00742a384210385007601780150a8e0bbc180801d0ce20094309912f01710076016802f091600542a384b7003a100c071807b030100768f58207007e0164015808900e60c042028031087611e400e84a6806344bc23b801d87960072017c02d0a8e081c01f808900b201cc015808d009a070c7d8874d0efa1d2c3de883b0c1206640b78203052246ac07a80e902e500b6046935a804b18f43384015811a009400a935a804b081c044807305de151c17d82f7060647ec046802b005210ac20c82fb05de0c048f584b71eca42ec30786470c9e4b640d591b5003a46ac2d083df0dc64a340c881211dda0d240d1401d8522381200ac207007e005200bc1b90286063200ac20b005202f2009c3110c06080a008c155000605a2006c6d700060682003c4d9236d00161ed81ae800300340008017030a023c009801509f2003400391ad01de00040068073002209d41218259000a064c106856f0ff5005e009801509f200340008073002209d4121825900b600140c98007002e052435082690ade17941fe91b0802f003401b4015801a07ec0028193000201cc0088275048609640b84013801a0004039801104ea090c12c80050326056c2f4801303f200540fd84670d2e13745698ea1041a061428981ed0a3a4c5a00ac01100020034039801303f2090c0ad8005032605440fa8007002a16047f689fd08f2083435e80b509f6053492386c10d5e48544748017030a035c08080f9050e05f42a08eb2802f003400981f9000e0044121800100e6056c0028193002a27f410686bd016a13ec92386911fda11942c082750bd20964845920b0e9e0cb4402903f0b3a14740f64015801a004c0fc801104ea090c0ad85e9000201cc12c805b000a064c00382690ade0ff400a91b102a605140a6806f04190056002800d032609a41fe801104ea15bc0dd800100e6007c00981f90486056c2f48259000e)) (q (ReplayFast.packedGroup 5 0xf40124007807e001400c8007001617fc8db84ef1582023a005c005003201cc10190d5229a0022003c6d9000b00140058001040647040074005800202340008007001a00144fe8033261a4704004c16f033205cc35e8204800b003400080070066004400980150012061c0d481b9035e00142f4801c8013005400980110066002c03d801d0012092c0e3815f0d7a0632004c0110026002c03d80330012006c00b8003005247ac0208fc7103215643378e5d0c263c4200bc01700ae019c2b5874f0a2a498200bc56f001601ec0718449083234542188919002e03243698164803b000c77786110ba218fc50893ab01f6112200dc56f003e000c0b7819902e61af4130820514ce068a00ac0110809004e77480118066002400f805b0006178400884f90c06024c0cc81811f4e15bc1fe87471f7649ec3cf8691040a11941de4011800600a430291eb1f8e150c3128e5d08063d8c788847920da0722006c001000e00cc004801f200e0034277840501ba178423b8fd7000600a48f58fc7086a150c3128e5d002244bc06385a480231a4435783fb142e15b47dd80a8801b001c000900709de11dc7eb8003005200cc004801f012606042b785e51f761a4489780411f8e109428740098006093412c8e3d00124e6414185250125001e000800b000e0132005c033001600340088001011a33e40b4401180160034008803f03ba106c0008041002606848a78ab302de179479481a88027106c00192f91c85004612c8022801b010c005d14f0e9a3d140058003001a0a2c14192ef22b20634000868b038d00368a7874d1e8a002c00184e9083640d425a91591f264dcc2328515000200a4006802703dd003600192911f6a0822005d14f0e9a3d14049819d0916000c274841b206a12d49b9802500021194148860d03450026132825102d500160d786bd0421000e0048005000607ea004c003000a01340018005000f4704038400380160024001800702dd002e000802d000e070c07a8009003600bc1028483003603d4017820509d210747d881b70e961d343b0877d1e8a40a40d681a7092e02440b1835502660ce40d140078012000c00a803100e6003400386030bfe0994125801d02bd001e0038001006201cc004801521ee145408d8423001a000c8d5824b09e600148f5842b087213a407a810b1129001e0008009000e002c0088405002a003421180090006092c27580010452001421591eb238234543c5862b04ca0f241d24011800602fa005c00d0002002400180bf02bd001e0048015006201cc00680030016077c0af8147026205940038c2321ee47bc6e7851f0a323d2a005c00d0022) (q (ReplayFast.packedGroup 2 0x4b64004400b800e0014001841b001608148828199003201cc00f81e68017001400c802100e5001e00280030aea01e479f4003807e001c002800b236e00340008fc70a8600148d591eb0c4e000c01486770bfe15ec7a084111e220e8c034400b80160002006c007000a140455b80008017001400c80730006) (ReplayFast.packedGroup 1 0x3010a0002001c007000a000c2fa8575003201cc005804d207600040468203261a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31338 : (runProg 6 (evenMask 217) (s31338,get4 s31338 0) p31338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h72 h85 h88 h98 h99 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),Z5752,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1974 37),(R Z6742 u4 4),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2899 104),(R Z7308 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4970,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1158,(R Z6012 u4 4),Z1158,Z1158⟩,⟨(R u101 Z2316 101),(R Z6876 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),(R Z7506 u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z603,(R Z5110 u14 14),Z603,Z603⟩,⟨(R u91 Z1390 91),Z6189,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2484 u108 108),Z6991,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3275,(R Z7844 u52 52),Z3275,Z3275⟩⟩,⟨⟨Z760,Z5333,Z760,Z760⟩,⟨Z1542,(R Z6450 u88 88),Z1542,Z1542⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7160,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z5847,Z1019,Z1019⟩,⟨(R u44 (R u34 Z2132 34) 44),(R Z6763 u4 4),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u121 Z2941 121),Z7383,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z447 65),Z5032,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1214,(R Z6028 u4 4),Z1214,Z1214⟩,⟨Z2367,(R Z6897 u52 52),Z2367,Z2367⟩,⟨Z3179,(R Z7563 u52 52),Z3179,Z3179⟩⟩,⟨⟨Z647,(R Z5141 u14 14),Z647,Z647⟩,⟨(R u91 Z1425 91),Z6251,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2563 u52 52),Z7039,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3297⟩,⟨⟨Z787,Z5457,Z787,Z787⟩,⟨(R u27 Z1571 27),(R Z6492 u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2783,Z7183,Z2783,Z2783⟩,Z3577⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3879,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 Z1086 85),(R Z5957 u4 4),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u44 Z2227 44),(R (R Z6789 u4 4) u52 52),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z7406,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z495,(R Z5069 u14 14),Z495,Z495⟩,⟨Z1307,Z6090,Z1307,Z1307⟩,⟨Z2411,Z6927,Z2411,Z2411⟩,⟨Z3203,(R Z7679 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z705,(R Z5177 u14 14),Z705,Z705⟩,⟨(R u85 Z1493 85),(R Z6304 u88 88),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2621,Z7067,Z2621,Z2621⟩,Z3317⟩,⟨⟨Z822,Z5540,Z822,Z822⟩,⟨Z1618,Z6666,Z1618,Z1618⟩,⟨Z2828,(R Z7227 u88 88),Z2828,Z2828⟩,Z3639⟩⟩,⟨⟨⟨Z247,(R Z4908 u14 14),Z247,Z247⟩,⟨Z1115,(R Z5974 u4 4),Z1115,Z1115⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6826 u4 4) u88 88),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3052,Z7443,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z544 91),(R Z5090 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,Z6148,Z1357,Z1357⟩,⟨(R u44 Z2441 44),Z6954,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3258,Z7725,Z3258,Z3258⟩⟩,⟨⟨Z723,Z5204,Z723,Z723⟩,⟨(R Z1524 u14 14),Z6342,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R Z2694 u100 100),Z7094,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3415⟩,⟨⟨Z908,Z5721,Z908,Z908⟩,⟨(R Z1658 u88 88),(R Z6716 u4 4),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2859,Z7284,Z2859,Z2859⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z5798,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2086 u33 33),(R Z6746 u4 4),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2925 57),(R Z7332 u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4993,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u85 Z1188 85),(R (R Z6016 u4 4) u52 52),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2325,(R (R Z6880 u4 4) u52 52),Z2325,Z2325⟩,⟨(R u121 Z3144 121),(R Z7510 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z5114 u14 14),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1394,Z6221,Z1394,Z1394⟩,⟨(R u121 Z2516 121),Z7025,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,(R Z7849 u52 52),Z3281,Z3281⟩⟩,⟨⟨Z765,Z5383,Z765,Z765⟩,⟨Z1546,(R Z6472 u88 88),Z1546,Z1546⟩,⟨Z2758,Z7164,Z2758,Z2758⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z5851,Z1031,Z1031⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6768 u4 4),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),Z7387,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z469,Z5040,Z469,Z469⟩,⟨(R Z1225 u8 8),Z6040,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2377 u102 102),Z6902,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3188,(R Z7637 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z660,(R Z5146 u14 14),Z660,Z660⟩,⟨(R u91 Z1429 91),Z6281,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2578,Z7048,Z2578,Z2578⟩,Z3302⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5463,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1585 91),Z6516,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2800 u102 102),Z7187,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3883,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5962 u4 4),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6794 u4 4) u88 88),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2979 121),Z7410,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z499,(R Z5073 u14 14),Z499,Z499⟩,⟨Z1331,Z6101,Z1331,Z1331⟩,⟨Z2421,Z6932,Z2421,Z2421⟩,⟨Z3207,(R (R Z7683 u52 52) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z710,(R Z5181 u14 14),Z710,Z710⟩,⟨Z1502,Z6325,Z1502,Z1502⟩,⟨(R u99 Z2632 99),Z7076,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3373⟩,⟨⟨(R u65 Z859 65),Z5591,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,(R Z6690 u52 52),Z1626,Z1626⟩,⟨Z2832,(R Z7235 u88 88),Z2832,Z2832⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),(R Z4914 u14 14),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u85 Z1129 85),(R (R Z5982 u4 4) u88 88),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z2281 37),(R Z6834 u4 4),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3096,Z7477,Z3096,Z3096⟩⟩,⟨⟨(R u91 Z554 91),(R Z5096 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z6162,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2448 44),(R Z6971 u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3263,(R Z7729 u52 52),Z3263,Z3263⟩⟩,⟨⟨Z729,Z5216,Z729,Z729⟩,⟨Z1529,(R Z6354 u88 88),Z1529,Z1529⟩,⟨(R Z2698 u100 100),(R (R Z7114 u52 52) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3441⟩,⟨⟨Z920,Z5725,Z920,Z920⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R Z6725 u4 4),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,⟨Z2874,(R Z7289 u52 52),Z2874,Z2874⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z5811,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2102 121),(R Z6750 u4 4),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),(R Z7340 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z406,Z5010,Z406,Z406⟩,⟨(R Z1199 u88 88),(R Z6020 u4 4),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6884,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3158,Z7521,Z3158,Z3158⟩⟩,⟨⟨(R Z617 u108 108),(R Z5127 u14 14),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1398 27),Z6228,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2529 121),(R Z7031 u52 52),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3288⟩,⟨⟨Z771,Z5428,Z771,Z771⟩,⟨Z1552,(R (R Z6478 u52 52) u88 88),Z1552,Z1552⟩,⟨Z2768,(R Z7168 u52 52),Z2768,Z2768⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),Z5872,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6776 u4 4),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z7393 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z481 u14 14),Z5053,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6048,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2382,(R Z6913 u52 52),Z2382,Z2382⟩,⟨Z3195,(R Z7641 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z669 u69 69),(R Z5161 u14 14),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1470,Z6285,Z1470,Z1470⟩,⟨(R Z2588 u98 98),Z7052,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3308⟩,⟨⟨(R u72 Z811 72),Z5490,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1592 91),Z6525,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2805 u102 102),Z7197,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3613⟩⟩,⟨⟨⟨Z175,Z3891,Z175,Z175⟩,⟨Z1107,(R Z5966 u4 4),Z1107,Z1107⟩,⟨(R u44 Z2235 44),(R (R Z6802 u4 4) u52 52),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2998,(R (R Z7430 u52 52) u88 88),Z2998,Z2998⟩⟩,⟨⟨Z505,(R Z5081 u14 14),Z505,Z505⟩,⟨Z1348,Z6112,Z1348,Z1348⟩,⟨(R Z2430 u103 103),Z6941,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3211,(R Z7687 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z715,(R Z5188 u14 14),Z715,Z715⟩,⟨Z1509,Z6329,Z1509,Z1509⟩,⟨Z2675,Z7080,Z2675,Z2675⟩,Z3380⟩,⟨⟨(R u65 Z872 65),Z5618,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1642,Z6701,Z1642,Z1642⟩,⟨Z2841,Z7245,Z2841,Z2841⟩,Z3701⟩⟩,⟨⟨⟨Z320,Z4926,Z320,Z320⟩,⟨Z1139,(R Z5987 u4 4),Z1139,Z1139⟩,⟨(R u37 Z2291 37),(R Z6838 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3102 u108 108),Z7481,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z560,(R Z5100 u14 14),Z560,Z560⟩,⟨(R u91 Z1381 91),Z6168,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2465,(R Z6979 u88 88),Z2465,Z2465⟩,⟨Z3267,(R Z7833 u52 52),Z3267,Z3267⟩⟩,⟨⟨Z738,Z5261,Z738,Z738⟩,⟨Z1533,Z6381,Z1533,Z1533⟩,⟨(R u37 Z2712 37),Z7122,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3449⟩,⟨⟨Z931,Z5735,Z931,Z931⟩,⟨(R u37 Z1879 37),(R Z6729 u4 4),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2886,Z7293,Z2886,Z2886⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3830,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1000,Z5819,Z1000,Z1000⟩,⟨Z2117,(R Z6759 u4 4),Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7348,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z434 65),Z5026,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,(R Z6024 u4 4),Z1206,Z1206⟩,⟨Z2356,(R Z6889 u88 88),Z2356,Z2356⟩,⟨Z3173,(R Z7557 u52 52),Z3173,Z3173⟩⟩,⟨⟨(R Z640 u14 14),(R Z5134 u14 14),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1421 91),Z6237,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u34 Z2551 34),Z7035,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3292⟩,⟨⟨Z775,Z5441,Z775,Z775⟩,⟨(R u27 Z1560 27),(R Z6486 u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2777 u38 38),Z7172,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1073 85),(R Z5938 u52 52),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u99 Z2214 99),(R (R Z6781 u4 4) u88 88),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 Z2954 57),Z7397,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z486,(R Z5062 u14 14),Z486,Z486⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6080,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2403,Z6918,Z2403,Z2403⟩,⟨Z3199,(R Z7675 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z701,(R Z5172 u14 14),Z701,Z701⟩,⟨(R u85 Z1481 85),Z6294,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2593 u98 98),Z7062,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3312⟩,⟨⟨(R u72 Z817 72),Z5504,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1606,(R Z6657 u52 52),Z1606,Z1606⟩,⟨Z2815,Z7201,Z2815,Z2815⟩,Z3620⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4904 u14 14),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1111,(R Z5970 u4 4),Z1111,Z1111⟩,⟨(R u44 Z2239 44),(R (R Z6818 u4 4) u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7439,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z509,(R Z5086 u14 14),Z509,Z509⟩,⟨Z1353,(R Z6124 u88 88),Z1353,Z1353⟩,⟨Z2435,Z6945,Z2435,Z2435⟩,⟨Z3240,Z7721,Z3240,Z3240⟩⟩,⟨⟨Z719,(R Z5192 u14 14),Z719,Z719⟩,⟨Z1518,(R Z6336 u52 52),Z1518,Z1518⟩,⟨Z2682,Z7089,Z2682,Z2682⟩,Z3388⟩,⟨⟨Z898,Z5661,Z898,Z898⟩,⟨(R Z1654 u88 88),Z6710,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2853 u103 103),(R Z7279 u52 52),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3742⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4952,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,(R Z6008 u4 4),Z1148,Z1148⟩,⟨(R u101 Z2307 101),(R Z6872 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),Z7486,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z592,(R Z5106 u14 14),Z592,Z592⟩,⟨(R u91 Z1385 91),Z6177,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u104 Z2475 104),Z6987,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3271,(R Z7838 u52 52),Z3271,Z3271⟩⟩,⟨⟨Z751,Z5278,Z751,Z751⟩,⟨Z1537,Z6390,Z1537,Z1537⟩,⟨(R u101 Z2734 101),Z7126,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3470⟩,⟨⟨Z935,Z5748,Z935,Z935⟩,⟨(R u101 Z1901 101),(R Z6733 u4 4),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2891 104),(R Z7303 u52 52),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z5789,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z6743 u4 4),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u104 Z2902 104),Z7309,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4982,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1168,(R (R Z6013 u4 4) u52 52),Z1168,Z1168⟩,⟨(R u101 Z2317 101),(R Z6877 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),(R Z7507 u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z605,(R Z5111 u14 14),Z605,Z605⟩,⟨(R u91 Z1391 91),Z6209,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2490 57),Z7022,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,Z7846,Z3276,Z3276⟩⟩,⟨⟨Z761,Z5364,Z761,Z761⟩,⟨Z1543,(R Z6452 u88 88),Z1543,Z1543⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7161,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3495⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3840,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1025,Z5848,Z1025,Z1025⟩,⟨(R u34 Z2135 34),(R Z6764 u4 4),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2942 121),(R Z7384 u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5033,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1219,Z6030,Z1219,Z1219⟩,⟨Z2368,Z6898,Z2368,Z2368⟩,⟨Z3180,Z7564,Z3180,Z3180⟩⟩,⟨⟨Z648,(R Z5142 u14 14),Z648,Z648⟩,⟨(R u91 Z1426 91),Z6269,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2568,(R Z7041 u88 88),Z2568,Z2568⟩,Z3299⟩,⟨⟨Z796,Z5458,Z796,Z796⟩,⟨(R u27 Z1572 27),Z6509,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2784,(R Z7184 u52 52),Z2784,Z2784⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5958 u4 4),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6790 u4 4),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2976 121),(R Z7407 u52 52),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z496,(R Z5070 u14 14),Z496,Z496⟩,⟨Z1324,Z6092,Z1324,Z1324⟩,⟨Z2414,(R Z6928 u52 52),Z2414,Z2414⟩,⟨Z3204,(R Z7680 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z706,(R Z5178 u14 14),Z706,Z706⟩,⟨Z1496,Z6305,Z1496,Z1496⟩,⟨(R u99 Z2623 99),Z7068,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3321⟩,⟨⟨(R u72 Z823 72),Z5552,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1620,Z6668,Z1620,Z1620⟩,⟨Z2829,(R Z7232 u88 88),Z2829,Z2829⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4910 u14 14),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1126 85),(R Z5975 u4 4),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2246 44),(R (R Z6827 u4 4) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3074 u52 52),Z7474,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z546 91),(R Z5091 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1358,Z6149,Z1358,Z1358⟩,⟨(R u44 Z2442 44),(R Z6955 u52 52),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3259,Z7726,Z3259,Z3259⟩⟩,⟨⟨Z724,Z5208,Z724,Z724⟩,⟨(R Z1525 u14 14),Z6344,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2695,(R Z7107 u88 88),Z2695,Z2695⟩,Z3417⟩,⟨⟨Z911,Z5722,Z911,Z911⟩,⟨(R u36 (R u34 Z1726 34) 36),(R Z6717 u4 4),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2861,Z7285,Z2861,Z2861⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3820,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z977 91),Z5799,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2093 121),(R Z6747 u4 4),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R Z7337 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z5003,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u85 Z1189 85),(R Z6017 u4 4),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2329,(R Z6881 u4 4),Z2329,Z2329⟩,⟨(R u121 Z3149 121),(R Z7511 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z5115 u14 14),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1395 27),Z6222,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2519 121),(R Z7027 u52 52),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3282,(R Z7850 u52 52),Z3282,Z3282⟩⟩,⟨⟨Z766,Z5420,Z766,Z766⟩,⟨Z1548,(R Z6473 u88 88),Z1548,Z1548⟩,⟨Z2760,Z7165,Z2760,Z2760⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z5869,Z1035,Z1035⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6773 u4 4),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2946,(R Z7388 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z475,Z5041,Z475,Z475⟩,⟨(R Z1226 u8 8),Z6042,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2379 u102 102),Z6903,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3192,(R Z7638 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R Z665 u69 69),(R Z5147 u14 14),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z6282,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2580,(R Z7049 u52 52),Z2580,Z2580⟩,Z3303⟩,⟨⟨(R Z802 u8 8),Z5474,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),(R Z6517 u52 52),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2802 u102 102),Z7188,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3602⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3884,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5963 u4 4),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6795 u4 4),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2980 121),(R Z7423 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z500,(R Z5074 u14 14),Z500,Z500⟩,⟨Z1344,Z6105,Z1344,Z1344⟩,⟨Z2424,(R Z6934 u88 88),Z2424,Z2424⟩,⟨Z3208,(R (R Z7684 u52 52) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z712,(R Z5182 u14 14),Z712,Z712⟩,⟨Z1504,Z6326,Z1504,Z1504⟩,⟨(R u99 Z2639 99),Z7077,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3375⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5596,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1628,(R Z6693 u52 52),Z1628,Z1628⟩,⟨Z2833,(R Z7236 u88 88),Z2833,Z2833⟩,Z3666⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4917 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 Z1130 85),(R (R Z5984 u4 4) u88 88),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z2284 37),(R (R Z6835 u4 4) u52 52),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3099 u108 108),Z7478,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),(R Z5097 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z6165,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2451,(R Z6976 u88 88),Z2451,Z2451⟩,⟨Z3264,Z7730,Z3264,Z3264⟩⟩,⟨⟨Z732,Z5224,Z732,Z732⟩,⟨Z1530,Z6357,Z1530,Z1530⟩,⟨(R Z2699 u100 100),(R Z7115 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3443⟩,⟨⟨Z927,Z5729,Z927,Z927⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R Z6726 u4 4),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7290,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5812,Z985,Z985⟩,⟨(R u121 Z2106 121),(R (R Z6752 u4 4) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),(R Z7341 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z408 1),Z5021,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1202,(R Z6021 u4 4),Z1202,Z1202⟩,⟨(R (R Z2353 u14 14) u38 38),Z6885,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3160,(R Z7553 u52 52),Z3160,Z3160⟩⟩,⟨⟨Z618,(R Z5129 u14 14),Z618,Z618⟩,⟨(R u27 Z1399 27),Z6229,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2537 u97 97),(R Z7032 u52 52),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3289⟩,⟨⟨Z772,Z5431,Z772,Z772⟩,⟨Z1553,(R Z6482 u88 88),Z1553,Z1553⟩,⟨Z2771,(R Z7169 u52 52),Z2771,Z2771⟩,Z3551⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3866,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u85 Z1069 85),Z5894,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2170,(R Z6777 u4 4),Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z7394 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z482 u14 14),(R Z5057 u14 14),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6054 u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2390,Z6914,Z2390,Z2390⟩,⟨Z3196,(R Z7642 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z670 u69 69),(R Z5162 u14 14),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1473 u21 21),Z6286,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2590 u98 98),Z7053,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3309⟩,⟨⟨(R u72 Z812 72),Z5492,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1596 91),Z6526,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,(R Z7198 u52 52),Z2806,Z2806⟩,Z3614⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4153 u14 14),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1108,(R Z5967 u4 4),Z1108,Z1108⟩,⟨(R u44 Z2236 44),(R Z6803 u4 4),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7431 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z506,(R Z5082 u14 14),Z506,Z506⟩,⟨Z1350,Z6113,Z1350,Z1350⟩,⟨(R Z2432 u103 103),(R Z6942 u52 52),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3219,Z7718,Z3219,Z3219⟩⟩,⟨⟨Z716,(R Z5189 u14 14),Z716,Z716⟩,⟨Z1511,(R Z6333 u52 52),Z1511,Z1511⟩,⟨Z2677,Z7081,Z2677,Z2677⟩,Z3382⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5634,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1648,Z6702,Z1648,Z1648⟩,⟨Z2843,Z7246,Z2843,Z2843⟩,Z3706⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4928,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1140,(R Z6005 u4 4),Z1140,Z1140⟩,⟨(R u37 Z2294 37),(R Z6869 u4 4),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3103 u108 108),(R Z7483 u52 52),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z565,(R Z5101 u14 14),Z565,Z565⟩,⟨(R u91 Z1382 91),Z6169,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 Z2469 104),(R Z6980 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3268,Z7834,Z3268,Z3268⟩⟩,⟨⟨Z739,Z5262,Z739,Z739⟩,⟨Z1534,Z6383,Z1534,Z1534⟩,⟨(R u37 Z2714 37),Z7123,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3463⟩,⟨⟨Z932,Z5736,Z932,Z932⟩,⟨(R u37 Z1880 37),(R Z6730 u4 4),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2887,(R Z7295 u88 88),Z2887,Z2887⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5820,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z6760 u4 4) u52 52),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2938 121),Z7350,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z437 65),Z5027,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1208,(R Z6025 u4 4),Z1208,Z1208⟩,⟨Z2358,Z6890,Z2358,Z2358⟩,⟨Z3174,Z7559,Z3174,Z3174⟩⟩,⟨⟨(R Z642 u14 14),(R Z5135 u14 14),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1422 91),Z6239,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u34 Z2558 34),Z7036,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3293⟩,⟨⟨Z776,Z5443,Z776,Z776⟩,⟨(R u27 Z1564 27),(R Z6488 u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2778 u38 38),(R Z7176 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1075 85),Z5946,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R Z2219 u108 108),(R Z6782 u4 4),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),(R Z7399 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z488,(R Z5064 u14 14),Z488,Z488⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6082,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2404,(R Z6920 u88 88),Z2404,Z2404⟩,⟨Z3200,(R Z7676 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z702,(R Z5174 u14 14),Z702,Z702⟩,⟨(R u85 Z1482 85),Z6295,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2594,(R Z7064 u52 52),Z2594,Z2594⟩,Z3314⟩,⟨⟨(R u72 Z818 72),Z5505,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1608,Z6662,Z1608,Z1608⟩,⟨Z2821,(R Z7203 u88 88),Z2821,Z2821⟩,Z3632⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4905 u14 14),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1112,(R Z5971 u4 4),Z1112,Z1112⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6823 u4 4) u88 88),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7440 u52 52),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z510,(R Z5087 u14 14),Z510,Z510⟩,⟨Z1354,Z6125,Z1354,Z1354⟩,⟨(R u44 Z2436 44),(R Z6947 u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3245,Z7722,Z3245,Z3245⟩⟩,⟨⟨Z720,Z5194,Z720,Z720⟩,⟨(R Z1521 u14 14),Z6338,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2684,Z7090,Z2684,Z2684⟩,Z3390⟩,⟨⟨Z901,Z5673,Z901,Z901⟩,⟨Z1655,(R Z6713 u4 4),Z1655,Z1655⟩,⟨(R Z2855 u103 103),Z7280,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3743⟩⟩,⟨⟨⟨Z326,Z4955,Z326,Z326⟩,⟨Z1155,(R Z6009 u4 4),Z1155,Z1155⟩,⟨(R u101 Z2310 101),(R Z6873 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z7487,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z593,(R Z5107 u14 14),Z593,Z593⟩,⟨(R u91 Z1387 91),Z6179,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u104 Z2476 104),(R Z6988 u52 52),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3272,Z7840,Z3272,Z3272⟩⟩,⟨⟨Z752,Z5295,Z752,Z752⟩,⟨Z1538,Z6393,Z1538,Z1538⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7127,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3471⟩,⟨⟨(R u27 Z941 27),Z5749,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6734 u4 4),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u104 Z2893 104),Z7304,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z5793,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R (R Z6744 u4 4) u52 52),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104)⟩,⟨(R Z2907 u88 88),(R Z7316 u52 52),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4984,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u85 Z1186 85),(R (R Z6014 u4 4) u52 52),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2320 101),(R (R Z6878 u4 4) u52 52),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),(R (R Z7508 u52 52) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z608,(R Z5112 u14 14),Z608,Z608⟩,⟨(R u91 Z1392 91),Z6213,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2493 57),(R Z7023 u52 52),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3277,Z7847,Z3277,Z3277⟩⟩,⟨⟨Z763,Z5366,Z763,Z763⟩,⟨Z1544,(R Z6469 u88 88),Z1544,Z1544⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7162,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3496⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3841,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1029,Z5849,Z1029,Z1029⟩,⟨Z2150,(R Z6765 u4 4),Z2150,Z2150⟩,⟨(R u121 Z2943 121),Z7385,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z455,Z5038,Z455,Z455⟩,⟨(R Z1222 u8 8),Z6032,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2371,Z6899,Z2371,Z2371⟩,⟨Z3181,Z7565,Z3181,Z3181⟩⟩,⟨⟨Z650,(R Z5144 u14 14),Z650,Z650⟩,⟨(R u91 Z1427 91),Z6273,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2571,Z7042,Z2571,Z2571⟩,Z3300⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5460,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u91 Z1580 91),Z6513,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2788,Z7185,Z2788,Z2788⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5960 u4 4),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2229 44),(R Z6791 u4 4),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),Z7408,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z497,(R Z5071 u14 14),Z497,Z497⟩,⟨Z1329,Z6093,Z1329,Z1329⟩,⟨Z2415,Z6929,Z2415,Z2415⟩,⟨Z3205,(R Z7681 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z707,(R Z5179 u14 14),Z707,Z707⟩,⟨Z1500,Z6307,Z1500,Z1500⟩,⟨(R u99 Z2626 99),(R Z7070 u88 88),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3341⟩,⟨⟨Z826,Z5555,Z826,Z826⟩,⟨Z1621,Z6678,Z1621,Z1621⟩,⟨Z2830,(R Z7233 u88 88),Z2830,Z2830⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4912 u14 14),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),(R Z5976 u4 4),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2276,(R (R Z6828 u4 4) u88 88),Z2276,Z2276⟩,⟨Z3089,(R Z7475 u52 52),Z3089,Z3089⟩⟩,⟨⟨(R u91 Z548 91),(R Z5093 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1362 27),Z6158,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2445,Z6956,Z2445,Z2445⟩,⟨Z3260,(R Z7727 u52 52),Z3260,Z3260⟩⟩,⟨⟨Z726,Z5211,Z726,Z726⟩,⟨(R Z1526 u14 14),Z6345,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2696 u100 100),(R Z7112 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3418⟩,⟨⟨Z914,Z5723,Z914,Z914⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z6719 u4 4) u88 88),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2863,(R Z7287 u52 52),Z2863,Z2863⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z5800,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2096 121),(R Z6748 u4 4),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R Z7338 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z5005,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u85 Z1190 85),(R Z6018 u4 4),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2341,(R Z6882 u4 4),Z2341,Z2341⟩,⟨(R u121 Z3150 121),Z7519,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z5116 u14 14),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1396 27),Z6225,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2523 121),Z7028,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3283,Z7852,Z3283,Z3283⟩⟩,⟨⟨Z768,Z5422,Z768,Z768⟩,⟨Z1549,(R Z6476 u88 88),Z1549,Z1549⟩,⟨Z2764,Z7166,Z2764,Z2764⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),Z5870,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2166 u108 108),(R Z6774 u4 4),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2947 57),Z7390,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z479,Z5051,Z479,Z479⟩,⟨(R Z1227 u8 8),Z6044,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2380 u102 102),(R Z6905 u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3193,(R (R Z7639 u52 52) u88 88),Z3193,Z3193⟩⟩,⟨⟨(R Z666 u69 69),(R Z5158 u14 14),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1447,Z6283,Z1447,Z1447⟩,⟨Z2582,Z7050,Z2582,Z2582⟩,Z3305⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5477,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1590 91),Z6522,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2803 u102 102),(R Z7190 u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3603⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3886,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1095,(R Z5964 u4 4),Z1095,Z1095⟩,⟨(R u44 Z2233 44),(R Z6800 u4 4),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),(R Z7428 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z501,(R Z5077 u14 14),Z501,Z501⟩,⟨Z1345,Z6109,Z1345,Z1345⟩,⟨Z2427,Z6935,Z2427,Z2427⟩,⟨Z3209,(R Z7685 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z713,(R Z5184 u14 14),Z713,Z713⟩,⟨Z1505,Z6327,Z1505,Z1505⟩,⟨Z2642,(R Z7078 u52 52),Z2642,Z2642⟩,Z3376⟩,⟨⟨(R u65 Z866 65),Z5601,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1635,(R Z6697 u52 52),Z1635,Z1635⟩,⟨Z2834,(R Z7237 u88 88),Z2834,Z2834⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4918 u14 14),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1131 85),(R Z5985 u4 4),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z2285 37),(R Z6836 u4 4),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3100,(R Z7479 u52 52),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z557 91),(R Z5098 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z6166,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2454 44),(R Z6977 u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3265,Z7731,Z3265,Z3265⟩⟩,⟨⟨Z733,Z5231,Z733,Z733⟩,⟨Z1531,Z6359,Z1531,Z1531⟩,⟨Z2700,(R Z7116 u88 88),Z2700,Z2700⟩,Z3445⟩,⟨⟨Z929,Z5732,Z929,Z929⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R Z6727 u4 4) u52 52),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,⟨(R Z2881 u52 52),Z7291,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z5813,Z989,Z989⟩,⟨(R u121 Z2109 121),(R Z6753 u4 4),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),(R Z7342 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5022,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1203,(R Z6022 u4 4),Z1203,Z1203⟩,⟨(R (R Z2354 u14 14) u38 38),Z6886,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3166,Z7554,Z3166,Z3166⟩⟩,⟨⟨Z634,(R Z5131 u14 14),Z634,Z634⟩,⟨(R u27 Z1401 27),Z6230,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2541,(R Z7033 u52 52),Z2541,Z2541⟩,Z3290⟩,⟨⟨Z773,Z5432,Z773,Z773⟩,⟨(R u27 Z1554 27),(R Z6484 u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2774 u38 38),Z7170,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u85 Z1070 85),(R Z5906 u88 88),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 Z2207 99),(R Z6778 u4 4),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z2952 57),Z7395,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z484 u14 14),(R Z5058 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6056 u88 88),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2398,Z6915,Z2398,Z2398⟩,⟨Z3197,(R Z7673 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z698,(R Z5163 u14 14),Z698,Z698⟩,⟨(R u85 Z1475 85),Z6289,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2591 u98 98),Z7054,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3310⟩,⟨⟨Z813,Z5497,Z813,Z813⟩,⟨(R u91 Z1597 91),Z6530,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2810,Z7199,Z2810,Z2810⟩,Z3615⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4593,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1109,(R Z5968 u4 4),Z1109,Z1109⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6804 u4 4),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7432 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z507,(R Z5084 u14 14),Z507,Z507⟩,⟨Z1351,Z6114,Z1351,Z1351⟩,⟨(R Z2433 u103 103),Z6943,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3233,(R Z7719 u52 52),Z3233,Z3233⟩⟩,⟨⟨Z717,(R Z5190 u14 14),Z717,Z717⟩,⟨Z1513,(R Z6334 u52 52),Z1513,Z1513⟩,⟨Z2678,(R Z7083 u88 88),Z2678,Z2678⟩,Z3384⟩,⟨⟨Z883,Z5636,Z883,Z883⟩,⟨Z1651,Z6704,Z1651,Z1651⟩,⟨Z2845,Z7247,Z2845,Z2845⟩,Z3727⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4930,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1141,(R Z6006 u4 4),Z1141,Z1141⟩,⟨(R u37 Z2296 37),(R (R Z6870 u4 4) u52 52),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3106 57),(R Z7484 u52 52),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u44 Z578 44),(R Z5103 u14 14),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1383 91),Z6173,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u104 Z2470 104),(R Z6981 u88 88),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3269,Z7835,Z3269,Z3269⟩⟩,⟨⟨Z742,Z5264,Z742,Z742⟩,⟨Z1535,(R Z6385 u52 52),Z1535,Z1535⟩,⟨(R u101 Z2729 101),(R Z7124 u52 52),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3465⟩,⟨⟨Z933,Z5737,Z933,Z933⟩,⟨(R u37 Z1885 37),(R Z6731 u4 4),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u104 Z2888 104),Z7301,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5832,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u44 Z2130 44),(R Z6761 u4 4),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2939 121),Z7351,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z441 65),Z5028,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1210,(R Z6026 u4 4),Z1210,Z1210⟩,⟨Z2359,Z6895,Z2359,Z2359⟩,⟨Z3175,(R Z7561 u52 52),Z3175,Z3175⟩⟩,⟨⟨(R Z643 u14 14),(R Z5136 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1423 91),(R Z6245 u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u34 Z2560 34),Z7037,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3294⟩,⟨⟨Z777,Z5452,Z777,Z777⟩,⟨(R u27 Z1565 27),(R Z6489 u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2779 u38 38),Z7177,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1077 85),(R Z5954 u4 4),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u44 Z2224 44),(R Z6787 u4 4),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),Z7400,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z489,(R Z5065 u14 14),Z489,Z489⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6084,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2406,Z6921,Z2406,Z2406⟩,⟨Z3201,(R Z7677 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z703,(R Z5175 u14 14),Z703,Z703⟩,⟨Z1483,Z6296,Z1483,Z1483⟩,⟨(R Z2616 u52 52),Z7065,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3315⟩,⟨⟨(R u72 Z820 72),Z5533,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1615,Z6664,Z1615,Z1615⟩,⟨Z2824,Z7212,Z2824,Z2824⟩,Z3635⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4906 u14 14),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1113,(R Z5972 u4 4),Z1113,Z1113⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6824 u4 4) u88 88),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7441,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z511,(R Z5088 u14 14),Z511,Z511⟩,⟨Z1355,Z6126,Z1355,Z1355⟩,⟨Z2438,Z6948,Z2438,Z2438⟩,⟨Z3247,(R Z7723 u52 52),Z3247,Z3247⟩⟩,⟨⟨Z721,Z5197,Z721,Z721⟩,⟨Z1522,Z6340,Z1522,Z1522⟩,⟨Z2686,(R Z7091 u52 52),Z2686,Z2686⟩,Z3412⟩,⟨⟨Z904,Z5691,Z904,Z904⟩,⟨(R Z1656 u88 88),(R Z6714 u4 4),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2856 u103 103),Z7281,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3745⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4957,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1156,(R Z6010 u4 4),Z1156,Z1156⟩,⟨(R u101 Z2311 101),(R (R Z6874 u4 4) u52 52),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z7488,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z596,(R Z5108 u14 14),Z596,Z596⟩,⟨(R u91 Z1388 91),(R Z6185 u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2477,Z6989,Z2477,Z2477⟩,⟨Z3273,Z7842,Z3273,Z3273⟩⟩,⟨⟨Z753,Z5297,Z753,Z753⟩,⟨Z1539,Z6394,Z1539,Z1539⟩,⟨(R u101 Z2738 101),Z7158,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3472⟩,⟨⟨(R u27 Z945 27),Z5750,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),(R (R Z6736 u4 4) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2896,Z7305,Z2896,Z2896⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3817,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z5796,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2064,(R Z6745 u4 4),Z2064,Z2064⟩,⟨(R u57 Z2918 57),Z7317,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4988,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u85 Z1187 85),(R (R Z6015 u4 4) u52 52),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2322 101),(R (R Z6879 u4 4) u52 52),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),(R Z7509 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z612,(R Z5113 u14 14),Z612,Z612⟩,⟨(R u91 Z1393 91),(R Z6217 u52 52),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2499 57),Z7024,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3279,Z7848,Z3279,Z3279⟩⟩,⟨⟨Z764,Z5370,Z764,Z764⟩,⟨Z1545,(R Z6470 u88 88),Z1545,Z1545⟩,⟨Z2753,(R Z7163 u52 52),Z2753,Z2753⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z5850,Z1030,Z1030⟩,⟨Z2162,(R (R Z6767 u4 4) u88 88),Z2162,Z2162⟩,⟨(R u121 Z2944 121),Z7386,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z459,Z5039,Z459,Z459⟩,⟨(R Z1224 u8 8),Z6038,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2376 u102 102),Z6900,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3186,Z7566,Z3186,Z3186⟩⟩,⟨⟨Z654,(R Z5145 u14 14),Z654,Z654⟩,⟨(R u91 Z1428 91),(R Z6277 u52 52),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2574,Z7047,Z2574,Z2574⟩,Z3301⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5462,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1584 91),Z6514,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,Z7186,Z2797,Z2797⟩,Z3593⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3882,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5961 u4 4),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2230 44),(R Z6792 u4 4),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),Z7409,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z498,(R Z5072 u14 14),Z498,Z498⟩,⟨Z1330,Z6094,Z1330,Z1330⟩,⟨Z2420,Z6930,Z2420,Z2420⟩,⟨Z3206,(R (R Z7682 u52 52) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z709,(R Z5180 u14 14),Z709,Z709⟩,⟨Z1501,Z6308,Z1501,Z1501⟩,⟨(R u99 Z2630 99),Z7071,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3372⟩,⟨⟨Z830,Z5587,Z830,Z830⟩,⟨Z1622,Z6681,Z1622,Z1622⟩,⟨Z2831,(R (R Z7234 u52 52) u88 88),Z2831,Z2831⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z4913 u14 14),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1128 85),(R (R Z5981 u4 4) u88 88),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z2278 37),(R Z6833 u4 4),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3093,Z7476,Z3093,Z3093⟩⟩,⟨⟨(R u91 Z550 91),(R Z5095 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1368 27),Z6160,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2447 44),Z6958,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3262,(R Z7728 u52 52),Z3262,Z3262⟩⟩,⟨⟨Z728,Z5215,Z728,Z728⟩,⟨Z1527,(R Z6353 u88 88),Z1527,Z1527⟩,⟨(R Z2697 u100 100),(R Z7113 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3420⟩,⟨⟨Z918,Z5724,Z918,Z918⟩,⟨(R u99 Z1811 99),(R Z6720 u4 4),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2868,(R Z7288 u52 52),Z2868,Z2868⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5804,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2100 121),(R Z6749 u4 4),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),(R (R Z7339 u52 52) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z5009,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1194,(R Z6019 u4 4),Z1194,Z1194⟩,⟨(R Z2350 u38 38),(R Z6883 u4 4),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,Z7520,Z3155,Z3155⟩⟩,⟨⟨(R Z616 u108 108),(R Z5125 u14 14),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1397 27),Z6226,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2525 121),Z7029,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3284⟩,⟨⟨Z770,Z5424,Z770,Z770⟩,⟨Z1550,(R (R Z6477 u52 52) u88 88),Z1550,Z1550⟩,⟨Z2766,(R Z7167 u52 52),Z2766,Z2766⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),Z5871,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6775 u4 4) u52 52),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R Z7392 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z480 u14 14),Z5052,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1254,Z6046,Z1254,Z1254⟩,⟨(R Z2381 u102 102),Z6911,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3194,(R Z7640 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z668 u69 69),(R Z5159 u14 14),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1469 u21 21),Z6284,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2585,Z7051,Z2585,Z2585⟩,Z3306⟩,⟨⟨Z809,Z5488,Z809,Z809⟩,⟨(R u91 Z1591 91),Z6524,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2804 u102 102),Z7191,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3604⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3890,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1106,(R Z5965 u4 4),Z1106,Z1106⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6801 u4 4),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2982 121),(R Z7429 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z504,(R Z5079 u14 14),Z504,Z504⟩,⟨Z1347,Z6110,Z1347,Z1347⟩,⟨(R Z2429 u103 103),Z6940,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3210,(R Z7686 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z714,(R Z5187 u14 14),Z714,Z714⟩,⟨Z1507,Z6328,Z1507,Z1507⟩,⟨Z2674,Z7079,Z2674,Z2674⟩,Z3378⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5606,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1636,(R Z6698 u52 52),Z1636,Z1636⟩,⟨Z2839,Z7243,Z2839,Z2839⟩,Z3670⟩⟩,⟨⟨⟨Z300,(R Z4920 u14 14),Z300,Z300⟩,⟨Z1138,(R Z5986 u4 4),Z1138,Z1138⟩,⟨(R u37 Z2290 37),(R Z6837 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3101 u108 108),Z7480,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),(R Z5099 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z6167,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u104 Z2463 104),(R (R Z6978 u52 52) u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3266,Z7732,Z3266,Z3266⟩⟩,⟨⟨Z737,Z5259,Z737,Z737⟩,⟨Z1532,Z6377,Z1532,Z1532⟩,⟨(R u37 Z2703 37),(R Z7117 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3446⟩,⟨⟨Z930,Z5734,Z930,Z930⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z6728 u4 4),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R (R Z2884 u40 40) u52 52),Z7292,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z5816,Z990,Z990⟩,⟨(R Z2112 u97 97),(R Z6758 u4 4),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2936 121),Z7347,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z415 1),Z5025,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1205,(R Z6023 u4 4),Z1205,Z1205⟩,⟨(R (R Z2355 u14 14) u38 38),Z6887,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3172,Z7555,Z3172,Z3172⟩⟩,⟨⟨(R Z639 u14 14),(R Z5132 u14 14),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1403 27),Z6233,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u34 Z2547 34),Z7034,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3291⟩,⟨⟨Z774,Z5436,Z774,Z774⟩,⟨(R u27 Z1559 27),(R Z6485 u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2776 u38 38),Z7171,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1072 85),Z5930,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u99 Z2211 99),(R Z6779 u4 4),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z2953 57),Z7396,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z485 u14 14),(R Z5059 u14 14),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6078,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,Z6917,Z2401,Z2401⟩,⟨Z3198,(R (R Z7674 u52 52) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z700,(R Z5165 u14 14),Z700,Z700⟩,⟨Z1476,Z6293,Z1476,Z1476⟩,⟨(R Z2592 u98 98),(R Z7056 u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3311⟩,⟨⟨Z815,Z5503,Z815,Z815⟩,⟨(R u91 Z1598 91),Z6532,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2811,Z7200,Z2811,Z2811⟩,Z3616⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4605,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1110,(R Z5969 u4 4),Z1110,Z1110⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6805 u4 4),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7433 u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z508,(R Z5085 u14 14),Z508,Z508⟩,⟨Z1352,(R Z6121 u88 88),Z1352,Z1352⟩,⟨(R Z2434 u103 103),Z6944,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3234,Z7720,Z3234,Z3234⟩⟩,⟨⟨Z718,(R Z5191 u14 14),Z718,Z718⟩,⟨Z1515,(R Z6335 u52 52),Z1515,Z1515⟩,⟨Z2680,Z7084,Z2680,Z2680⟩,Z3386⟩,⟨⟨Z896,Z5656,Z896,Z896⟩,⟨(R Z1653 u88 88),Z6706,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2847,Z7278,Z2847,Z2847⟩,Z3729⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4943,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1147 u88 88),(R Z6007 u4 4),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z2304 101),(R Z6871 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3110 57),(R Z7485 u52 52),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u44 Z584 44),(R Z5104 u14 14),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1384 91),Z6175,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2471,Z6986,Z2471,Z2471⟩,⟨Z3270,(R Z7837 u52 52),Z3270,Z3270⟩⟩,⟨⟨Z747,Z5267,Z747,Z747⟩,⟨Z1536,(R Z6387 u52 52),Z1536,Z1536⟩,⟨(R u101 Z2732 101),Z7125,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3469⟩,⟨⟨Z934,Z5747,Z934,Z934⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6732 u4 4),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2890,Z7302,Z2890,Z2890⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3837,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1018,Z5840,Z1018,Z1018⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z6762 u4 4),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2940 121),Z7352,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z443 65),Z5029,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1212,(R Z6027 u4 4),Z1212,Z1212⟩,⟨Z2365,Z6896,Z2365,Z2365⟩,⟨Z3178,(R Z7562 u52 52),Z3178,Z3178⟩⟩,⟨⟨Z645,(R Z5139 u14 14),Z645,Z645⟩,⟨(R u91 Z1424 91),Z6249,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u34 Z2561 34),Z7038,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3296⟩,⟨⟨Z783,Z5455,Z783,Z783⟩,⟨(R u27 Z1566 27),(R Z6490 u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2781,Z7182,Z2781,Z2781⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1083 85),(R Z5956 u4 4),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u44 Z2226 44),(R Z6788 u4 4),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),Z7405,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z491,(R Z5066 u14 14),Z491,Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6086 u52 52),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2409,Z6926,Z2409,Z2409⟩,⟨Z3202,(R (R Z7678 u52 52) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z704,(R Z5176 u14 14),Z704,Z704⟩,⟨(R u85 Z1487 85),(R Z6301 u88 88),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2618 u35 35) u52 52),Z7066,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3316⟩,⟨⟨(R u72 Z821 72),Z5535,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1617,Z6665,Z1617,Z1617⟩,⟨Z2827,Z7213,Z2827,Z2827⟩,Z3637⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4907 u14 14),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,(R Z5973 u4 4),Z1114,Z1114⟩,⟨(R u44 Z2242 44),(R (R (R Z6825 u4 4) u52 52) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7442,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z5089 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1356,Z6145,Z1356,Z1356⟩,⟨Z2439,Z6953,Z2439,Z2439⟩,⟨Z3251,Z7724,Z3251,Z3251⟩⟩,⟨⟨Z722,Z5201,Z722,Z722⟩,⟨(R Z1523 u14 14),Z6341,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2691,Z7092,Z2691,Z2691⟩,Z3413⟩,⟨⟨Z906,Z5718,Z906,Z906⟩,⟨(R Z1657 u88 88),(R Z6715 u4 4),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2858 u103 103),(R Z7283 u52 52),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3746⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4959,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1157,(R Z6011 u4 4),Z1157,Z1157⟩,⟨(R u101 Z2313 101),(R Z6875 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R Z7501 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z602,(R Z5109 u14 14),Z602,Z602⟩,⟨(R u91 Z1389 91),(R Z6186 u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u104 Z2481 104),Z6990,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3274,(R Z7843 u52 52),Z3274,Z3274⟩⟩,⟨⟨Z754,Z5320,Z754,Z754⟩,⟨Z1540,(R Z6449 u88 88),Z1540,Z1540⟩,⟨(R u101 Z2740 101),(R Z7159 u52 52),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3475⟩,⟨⟨(R u27 Z954 27),Z5751,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1973 37),(R Z6737 u4 4),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u104 Z2897 104),Z7306,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31338 ok31338)
