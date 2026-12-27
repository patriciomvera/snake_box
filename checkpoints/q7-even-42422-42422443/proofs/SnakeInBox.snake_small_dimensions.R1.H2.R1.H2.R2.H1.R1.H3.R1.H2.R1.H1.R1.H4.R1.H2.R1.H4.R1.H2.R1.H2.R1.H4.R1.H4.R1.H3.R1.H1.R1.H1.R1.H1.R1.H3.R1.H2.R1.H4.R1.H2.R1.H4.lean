import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s23634 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131954818678848) (lf 90117) (lf 90117)) (node (lf 9002857885867424759972) (lf 8707800028486463782924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9298167940976811278492) (lf 9445872513900345131228)) (node (node (lf 1269899) (lf 806222408020246540) (lf 1269899) (lf 1269899)) (node (lf 1135012671898730652) (lf 8707854072781503954958) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16443613413) (lf 3260687)) (node (node (lf 6241624093) (lf 6051162634893771505672) (lf 6241624093) (lf 6241624093)) (node (lf 876635) (lf 7674737337554715590692) (lf 876635) (lf 876635)) (lf 139104396091627) (lf 3449251)) (node (node (lf 7046766629) (lf 8707854069482969071624) (lf 7046766629) (lf 7046766629)) (node (lf 14832804051) (lf 8560226102284798001212) (lf 14832804051) (lf 14832804051)) (lf 8389566565) (lf 8264952078723155656732))) (node (node (node (lf 1335431) (lf 1144037464077221984) (lf 1335431) (lf 1335431)) (node (lf 1368215) (lf 9445795892225754628108) (lf 1368215) (lf 1368215)) (lf 8265145767599913156766) (lf 9445881518900173848766)) (node (node (lf 1712271) (lf 1062947927746248716) (lf 1712271) (lf 1712271)) (node (lf 17114325151) (lf 846761396367867930) (lf 17114325151) (lf 17114325151)) (lf 127008828350631) (lf 3473719)) (node (node (lf 10551960982613777367054) (lf 8117206978352254140424) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1810637) (lf 8781641061171104284708) (lf 1810637) (lf 1810637)) (lf 132507192090799) (lf 1116978478823964700)) (node (node (lf 3959775267) (lf 9445372553860781031436) (lf 3959775267) (lf 3959775267)) (node (lf 5839167513) (lf 9445669823322025230406) (lf 5839167513) (lf 5839167513)) (lf 2040055) (lf 8264925063722461151272))) (node (node (node (lf 1006706695) (lf 1080987070233313366) (lf 1006706695) (lf 1006706695)) (node (lf 16711622809) (lf 8560027918612425900046) (lf 16711622809) (lf 16711622809)) (lf 123710025212113) (lf 141304359002361)) (node (node (lf 10182981059645284696068) (lf 936847139790258212) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 15369576581) (lf 8117459189826991996954) (lf 15369576581) (lf 15369576581)) (lf 132506789404901) (lf 3244363)) (node (node (lf 1843359) (lf 7305649318299359805448) (lf 1843359) (lf 1843359)) (node (lf 7449731087) (lf 1062952873400696874) (lf 7449731087) (lf 7449731087)) (lf 141303419363565) (lf 1117009265149542484)) (node (node (lf 892989) (lf 8191093036038052151308) (lf 892989) (lf 892989)) (node (lf 8255168603) (lf 8707863116264642429008) (lf 8255168603) (lf 8255168603)) (lf 8389615675) (lf 1117002670025932840))) (node (node (node (lf 1122313) (lf 1135043461646352504) (lf 1122313) (lf 1122313)) (node (lf 68723570860085) (lf 8707709957593427836942) (lf 68723570860085) (lf 68723570860085)) (lf 15504007331) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 1153024870713393212) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1035941177416278150) (lf 891802890870800420) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449976939) (lf 3162463)) (node (node (lf 125905424130181) (lf 7674692286165279014920) (lf 125905424130181) (lf 125905424130181)) (node (lf 184724396580942) (lf 1062970465587003434) (lf 184724396580942) (lf 184724396580942)) (lf 2023669) (lf 1135017067461705752)) (node (node (lf 385065) (lf 8117414146134136815628) (lf 385065) (lf 385065)) (node (lf 12839492372788973043740) (lf 9445804943405474496604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792886373586534460) (lf 9372062974519473537064)))) (node (node (node (node (lf 90119) (lf 1117024661869101120) (lf 90119) (lf 90119)) (node (lf 93696104730989123072213014) (lf 8560280119092047478796) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 69825364451415) (lf 70927023726687)) (node (node (lf 918820095354028164) (lf 1112479277309526028) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8523358271) (lf 8707863079980758712334) (lf 8523358271) (lf 8523358271)) (lf 9003074085041039229092) (lf 3227925)) (node (node (lf 14832345243) (lf 7674476113383164837896) (lf 14832345243) (lf 14832345243)) (node (lf 1925325) (lf 8707755005684329529380) (lf 1925325) (lf 1925325)) (lf 1135039063399416036) (lf 3539325)) (node (node (lf 128104447402149) (lf 8781713103371979554824) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839151175) (lf 9445723861019995635772) (lf 5839151175) (lf 5839151175)) (lf 16712114389) (lf 1035937875927810076))) (node (node (node (lf 729663413244969092) (lf 131956832010342) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 4362543157) (lf 7305604285601620901902) (lf 4362543157) (lf 4362543157)) (lf 9371950412022486253726) (lf 70927023841377)) (node (node (lf 1712265) (lf 1153019920293822476) (lf 1712265) (lf 1712265)) (node (lf 11806492703664705601592) (lf 1044919782924959770) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9076843046387410583718) (lf 3375425)) (node (node (lf 14966579355) (lf 6051225685288554807304) (lf 14966579355) (lf 14966579355)) (node (lf 14832738445) (lf 8781650068370359042084) (lf 14832738445) (lf 14832738445)) (lf 132507191861423) (lf 131952670761000)) (node (node (lf 352269) (lf 7305604284502109274124) (lf 352269) (lf 352269)) (node (lf 8120967253) (lf 8707863110767084290118) (lf 8120967253) (lf 8120967253)) (lf 2039929) (lf 9371729708147047514152))) (node (node (node (lf 2617368583) (lf 1080989269927690336) (lf 2617368583) (lf 2617368583)) (node (lf 105016045559963) (lf 891790796242894862) (lf 105016045559963) (lf 105016045559963)) (lf 15101321425) (lf 141304358969585)) (node (node (lf 14429659287) (lf 1112516662316040228) (lf 14429659287) (lf 14429659287)) (node (lf 125358554284164) (lf 8560226083593100328986) (lf 125358554284164) (lf 125358554284164)) (lf 132506789404841) (lf 3260753)) (node (node (lf 1581209) (lf 8560027915313891016712) (lf 1581209) (lf 1581209)) (node (lf 14966972615) (lf 990900775847247914) (lf 14966972615) (lf 14966972615)) (lf 141303419363537) (lf 136355549110392)) (node (node (lf 1433647) (lf 9445471633052583362572) (lf 1433647) (lf 1433647)) (node (lf 16846135515) (lf 8781695128555888640080) (lf 16846135515) (lf 16846135515)) (lf 16980599003) (lf 8265105207707556298792))) (node (node (node (lf 9740061028098481635332) (lf 1112466082901360648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 68723839311925) (lf 8191246159524894654478) (lf 68723839311925) (lf 68723839311925)) (lf 59930430971941) (lf 3227913)) (node (node (lf 8043618172539944263818) (lf 1112519963132674118) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15638012103) (lf 1044925280483098660) (lf 15638012103) (lf 15638012103)) (lf 8255266859) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 8707709954294892953608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16175079633) (lf 1071978764487606314) (lf 16175079633) (lf 16175079633)) (lf 2007219) (lf 8265105198911463276568)) (node (node (lf 167130062766120) (lf 8781496932788888633356) (lf 167130062766120) (lf 167130062766120)) (node (lf 139103053766869) (lf 8781713156148537688168) (lf 139103053766869) (lf 139103053766869)) (lf 139105067180253) (lf 1080987067548958766)))) (node (node (node (node (lf 286739) (lf 1008923977697722454) (lf 286739) (lf 286739)) (node (lf 1515671) (lf 8560289126291302236172) (lf 1515671) (lf 1515671)) (lf 105785658228184424395685918) (lf 141304358985951)) (node (node (lf 9961593105864873598986) (lf 891811141905858572) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953575611) (lf 8781695092272004923406) (lf 12953575611) (lf 12953575611)) (lf 57731273252903) (lf 3195163)) (node (node (lf 14832345229) (lf 8707493781512778776584) (lf 14832345229) (lf 14832345229)) (node (lf 1695883) (lf 8191291207615796346916) (lf 1695883) (lf 1695883)) (lf 1135039063399366860) (lf 3277185)) (node (node (lf 128104447385737) (lf 6936615359831718608908) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211661586583) (lf 9445777904215524180028) (lf 118211661586583) (lf 118211661586583)) (lf 16980549813) (lf 1080990364875931676))) (node (node (node (lf 2483101701) (lf 139654084493438) (lf 2483101701) (lf 2483101701)) (node (lf 12953526453) (lf 8559982882616152113166) (lf 12953526453) (lf 12953526453)) (lf 70925010329693) (lf 70927023611969)) (node (node (lf 10403111059) (lf 806234502782550030) (lf 10403111059) (lf 10403111059)) (node (lf 17248559293) (lf 7305757414586021543962) (lf 17248559293) (lf 17248559293)) (lf 66527500755045) (lf 3547567)) (node (node (lf 14966579343) (lf 8117261021547782684680) (lf 14966579343) (lf 14966579343)) (node (lf 6376005711) (lf 8781713118765142343716) (lf 6376005711) (lf 6376005711)) (lf 140203773255855) (lf 131954281373760)) (node (node (lf 7315218469) (lf 8559982881516640485388) (lf 7315218469) (lf 7315218469)) (node (lf 1549304248956272724) (lf 9445795924111591833670) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1153058410315284712) (lf 1080966176425066536))) (node (node (node (lf 9597689991) (lf 1144046261780856928) (lf 9597689991) (lf 9597689991)) (node (lf 9224227824150620029082) (lf 1044913185855193102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17248821469) (lf 9482770506747171700928)) (node (node (lf 14429642887) (lf 135802974158890) (lf 14429642887) (lf 14429642887)) (node (lf 12027664488512300269574) (lf 8707854079378573721626) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132506789388457) (lf 3227993)) (node (node (lf 1335331) (lf 891787497708011528) (lf 1335331) (lf 1335331)) (node (lf 14966972559) (lf 1153030364848504874) (lf 14966972559) (lf 14966972559)) (lf 141303419314385) (lf 900815593186639896)) (node (node (lf 61026049810447) (lf 990868890009813004) (lf 61026049810447) (lf 61026049810447)) (node (lf 14967070875) (lf 9445804936808404729936) (lf 14967070875) (lf 14967070875)) (lf 17114816699) (lf 1080987067146305576))) (node (node (node (lf 13490266249) (lf 1112473779482869768) (lf 13490266249) (lf 13490266249)) (node (lf 139101174472891) (lf 8117504219226196017166) (lf 139101174472891) (lf 139101174472891)) (lf 15906676963) (lf 3178765)) (node (node (lf 1946378253) (lf 1062963873282097232) (lf 1946378253) (lf 1946378253)) (node (lf 128106595147913) (lf 7305757420083579682852) (lf 128106595147913) (lf 128106595147913)) (lf 16846266603) (lf 3162479)) (node (node (lf 11745435815) (lf 8560181037701221892104) (lf 11745435815) (lf 11745435815)) (node (lf 14698586323) (lf 1071986461069115434) (lf 14698586323) (lf 14698586323)) (lf 2023603) (lf 9371954879332323426328)) (node (node (lf 1532083) (lf 8191246158425383026700) (lf 1532083) (lf 1532083)) (lf 139103322218709) (lf 141304224719037) (lf 1080966177230372916)))) (node (node (node (node (lf 1204357) (lf 1035951073020133472) (lf 1204357) (lf 1204357)) (node (lf 1466519) (lf 8707908114877520871436) (lf 1466519) (lf 1466519)) (lf 140202833862863) (lf 140203773386943)) (node (node (lf 1171597) (lf 999897532962947084) (lf 1171597) (lf 1171597)) (node (lf 12819325087) (lf 7674584209669826576410) (lf 12819325087) (lf 12819325087)) (lf 131407277777095) (lf 3522869)) (node (node (lf 1302559) (lf 6051171642093026263048) (lf 1302559) (lf 1302559)) (node (lf 1053962173398220938) (lf 9445669804630327558180) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 13503516619794991923246) (lf 1116976279800709144)) (node (node (lf 1044928033423917192) (lf 8190993956846249820172) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1108003719927611542) (lf 8117504250012521594950) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 991351) (lf 1080956280149180446))) (node (node (node (lf 11074117765) (lf 1080987070099095636) (lf 11074117765) (lf 11074117765)) (node (lf 12953526441) (lf 7305649321597894688782) (lf 12953526441) (lf 12953526441)) (lf 6510321745) (lf 70926620958785)) (node (node (lf 3557007385) (lf 1062947927880466446) (lf 3557007385) (lf 3557007385)) (node (lf 680003) (lf 8560136011600552755226) (lf 680003) (lf 680003)) (lf 1621353597059760168) (lf 3293511)) (node (node (lf 8191210140077751713934) (lf 8781343808202534502408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7449731143) (lf 936852081955274794) (lf 7449731143) (lf 7449731143)) (lf 9372026984762365821102) (lf 16107765899)) (node (node (lf 499749) (lf 6936714439023520940044) (lf 499749) (lf 499749)) (node (lf 1549304248956256280) (lf 8707854109065387671632) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1153058410315186360) (lf 1008916278968844328))) (node (node (node (lf 13355835527) (lf 1080990369707769956) (lf 13355835527) (lf 13355835527)) (node (lf 35738222026805) (lf 7674692289463813898254) (lf 35738222026805) (lf 35738222026805)) (lf 15504023779) (lf 9482761497348356702400)) (node (node (lf 12416393353) (lf 135805524607018) (lf 12416393353) (lf 12416393353)) (node (lf 127007083520135) (lf 9445777885523826507802) (lf 127007083520135) (lf 127007083520135)) (lf 9150634525732254580904) (lf 3244381)) (node (node (lf 15235080355) (lf 1062924286098227208) (lf 15235080355) (lf 15235080355)) (node (lf 184724396580942) (lf 1062963868517138474) (lf 184724396580942) (lf 184724396580942)) (lf 1153054011731804368) (lf 1026930676404617240)) (node (node (lf 130854635823270) (lf 1071933684510441484) (lf 130854635823270) (lf 130854635823270)) (node (lf 1810525) (lf 8707908158857985982556) (lf 1810525) (lf 1810525)) (lf 70926889492573) (lf 1080989266169593896))) (node (node (node (lf 221195) (lf 1044933528968298504) (lf 221195) (lf 221195)) (node (lf 139100905971869) (lf 8781587005880947834894) (lf 139100905971869) (lf 139100905971869)) (lf 15906709733) (lf 3326221)) (node (node (lf 51129237069837) (lf 1062977067421630568) (lf 51129237069837) (lf 51129237069837)) (node (lf 1044949476249747592) (lf 8560136017098110894116) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941613) (lf 3482023)) (node (node (lf 11745419399) (lf 8560226073697495678984) (lf 11745419399) (lf 11745419399)) (node (lf 14698569875) (lf 8707755018878469062716) (lf 14698569875) (lf 14698569875)) (lf 1859795) (lf 900812294920142876)) (node (node (lf 4094074917) (lf 9445624755439914237964) (lf 4094074917) (lf 4094074917)) (lf 139103053717661) (lf 139104664527069) (lf 1080990366486544436))))) (node (node (node (node (node (lf 155653) (lf 1080987068756918336) (lf 155653) (lf 155653)) (node (lf 1098981675520925874) (lf 8781587004781436207116) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9298154428528259072156) (lf 9445872513900345131196)) (node (node (lf 1155085) (lf 639588120886624268) (lf 1155085) (lf 1155085)) (node (lf 1135012671898681500) (lf 8781641049076476379150) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 134706081079461) (lf 3293455)) (node (node (lf 51131384569869) (lf 630578717441228808) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063621130) (lf 8117459195324550135844) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 139104127639781) (lf 3187075)) (node (node (lf 57727112224777) (lf 8560289124092278980616) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443482325) (lf 8707800054874742849596) (lf 16443482325) (lf 16443482325)) (lf 8389566517) (lf 7084387479601361141788))) (node (node (node (lf 1204363) (lf 1035953272043389028) (lf 1204363) (lf 1204363)) (node (lf 2023591) (lf 9445804899425009385484) (lf 2023591) (lf 2023591)) (lf 9371954918371161194654) (lf 9408965512754617893054)) (node (node (lf 1155209) (lf 1062926485860220940) (lf 1155209) (lf 1155209)) (node (lf 1581121) (lf 891797393312661530) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 3522871)) (node (node (lf 10671579287) (lf 8559928836122088685576) (lf 10671579287) (lf 10671579287)) (node (lf 1941709) (lf 9445723847825856102436) (lf 1941709) (lf 1941709)) (lf 140203907735783) (lf 109962438205480)) (node (node (lf 90068884532267569981440010) (lf 6051225687487578062860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120967255) (lf 8191345269503022563398) (lf 8120967255) (lf 8120967255)) (lf 2089207) (lf 1080959579355201576))) (node (node (node (lf 1543577607) (lf 9150593984532266614870) (lf 1543577607) (lf 1543577607)) (node (lf 1531963) (lf 8707601871202370748430) (lf 1531963) (lf 1531963)) (lf 141302345490653) (lf 141304359002353)) (node (node (lf 10182981059645553131524) (lf 1112503468176310308) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 125358554317000) (lf 8707755000186771390490) (lf 125358554317000) (lf 125358554317000)) (lf 136904835916005) (lf 3178833)) (node (node (lf 1286297) (lf 7674584199774221926408) (lf 1286297) (lf 1286297)) (node (lf 14027448519) (lf 1071960072789655594) (lf 14027448519) (lf 14027448519)) (lf 132507192107217) (lf 131956428857440)) (node (node (lf 892941) (lf 8560027917512914272268) (lf 892941) (lf 892941)) (node (lf 6376087579) (lf 8781650092559614853200) (lf 6376087579) (lf 6376087579)) (lf 8523833451) (lf 7896161319033439420456))) (node (node (node (lf 9740061028098481635332) (lf 1144050660901109880) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094124061) (lf 9445579720543152078862) (lf 4094124061) (lf 4094124061)) (lf 15772442787) (lf 3383707)) (node (node (lf 120407060603027) (lf 1153057306910392380) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035945575462789254) (lf 936838887815594020) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315742763) (lf 3277151)) (node (node (lf 810740302977712260) (lf 8117414143935113560072) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 22549364817) (lf 1071977664975962154) (lf 22549364817) (lf 22549364817)) (lf 2056437) (lf 7896161310237346398232)) (node (node (lf 532527) (lf 8191201122429109239820) (lf 532527) (lf 532527)) (node (lf 12839492374438441811996) (lf 8707908159957497610334) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224768237) (lf 8265006131814288850990)))) (node (node (node (node (lf 155655) (lf 1135039060378615872) (lf 155655) (lf 155655)) (node (lf 1515699) (lf 8707854071681992327180) (lf 1515699) (lf 1515699)) (lf 105785658228184424664186958) (lf 70927023595583)) (node (node (lf 1171471) (lf 76969236840460) (lf 1171471) (lf 1171471)) (node (lf 8523341883) (lf 8781650056275731136526) (lf 8523341883) (lf 8523341883)) (lf 1892455) (lf 3277077)) (node (node (lf 103914386186381) (lf 8117197971152999383048) (lf 103914386186381) (lf 103914386186381)) (node (lf 1679499) (lf 8781541981979301953572) (lf 1679499) (lf 1679499)) (lf 1080994218402152652) (lf 3408255)) (node (node (lf 128104447402121) (lf 5682236762817187397644) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376054855) (lf 8707863105269526151228) (lf 6376054855) (lf 6376054855)) (lf 16712114357) (lf 1117002669220626460))) (node (node (node (lf 1089541) (lf 1117019164847833190) (lf 1089541) (lf 1089541)) (node (lf 8120639541) (lf 7674539167076483022862) (lf 8120639541) (lf 8120639541)) (lf 1843297) (lf 70927023841345)) (node (node (lf 114358739894408) (lf 1153057303689166860) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953575613) (lf 1062934181702877210) (lf 12953575613) (lf 12953575613)) (lf 9076870068535266164902) (lf 3408193)) (node (node (lf 10671546511) (lf 693629112224530440) (lf 10671546511) (lf 10671546511)) (node (lf 15906480269) (lf 9445732855025110859812) (lf 15906480269) (lf 15906480269)) (lf 131407411994799) (lf 1116985075893731368)) (node (node (lf 892971) (lf 7674539165976971395084) (lf 892971) (lf 892971)) (node (lf 6510256153) (lf 8781650087062056714310) (lf 6510256153) (lf 6510256153)) (lf 8121131113) (lf 8264952085320225423400))) (node (node (node (lf 4764852231) (lf 1080990369439334496) (lf 4764852231) (lf 4764852231)) (node (lf 138001394393243) (lf 936826793187688462) (lf 138001394393243) (lf 138001394393243)) (lf 17248821471) (lf 141304358969569)) (node (node (lf 10671546515) (lf 1062947929356861476) (lf 10671546515) (lf 10671546515)) (node (lf 125358554316932) (lf 8707800036183045177370) (lf 125358554316932) (lf 125358554316932)) (lf 136904835915977) (lf 3293521)) (node (node (lf 1843353) (lf 8707601867903835865096) (lf 1843353) (lf 1843353)) (node (lf 16040714439) (lf 1044943972181000234) (lf 16040714439) (lf 16040714439)) (lf 141303419347177) (lf 138554572365948)) (node (node (lf 3154468879) (lf 846753699786473484) (lf 3154468879) (lf 3154468879)) (node (lf 14832853147) (lf 9445777915210640457808) (lf 14832853147) (lf 14832853147)) (lf 16980598971) (lf 9150548923247225389096))) (node (node (node (lf 1188972293469052932) (lf 806222407751811080) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362575901) (lf 8560181040999756775438) (lf 4362575901) (lf 4362575901)) (lf 130307766132963) (lf 3260681)) (node (node (lf 8043618171440365453450) (lf 999913478498795600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490512009) (lf 1062939679261016100) (lf 13490512009) (lf 13490512009)) (lf 109412288176133265261609002) (lf 3178857)) (node (node (lf 1026919682161262724) (lf 9445579717244617195528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8855446076609906966728) (lf 1062977062656868394) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2056439) (lf 9150548914451132366872)) (node (node (lf 434227) (lf 9445579719443640451084) (lf 434227) (lf 434227)) (lf 121510733455517) (lf 139105067180221) (lf 1117024660661141550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945575461994582) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2023609) (lf 8707863078881247084556) (lf 2023609) (lf 2023609)) (lf 123710025195735) (lf 141304358887647)) (node (node (lf 81605370723245044522893318) (lf 1112497969007476748) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953575599) (lf 8781713106670514438158) (lf 12953575599) (lf 12953575599)) (lf 108203214782563847118569510) (lf 3490079)) (node (node (lf 14832607389) (lf 8781280757807751200776) (lf 14832607389) (lf 14832607389)) (node (lf 1925339) (lf 8560226089090658467876) (lf 1925339) (lf 1925339)) (lf 1957999) (lf 3309953)) (node (node (lf 128105521160329) (lf 7305550241306580729868) (lf 128105521160329) (lf 128105521160329)) (node (lf 122609976533143) (lf 8781713131959281877052) (lf 122609976533143) (lf 122609976533143)) (lf 16443547861) (lf 1117024659453181980))) (node (node (node (lf 106501) (lf 1135043458961997944) (lf 106501) (lf 106501)) (node (lf 12416622761) (lf 8707556835206096961550) (lf 12416622761) (lf 12416622761)) (lf 6510338129) (lf 70926889590881)) (node (node (lf 14161240211) (lf 98415820488718) (lf 14161240211) (lf 14161240211)) (node (lf 17248559289) (lf 7674692296060883664922) (lf 17248559289) (lf 17248559289)) (lf 57731273498665) (lf 3162439)) (node (node (lf 14966841503) (lf 8191047997842755108872) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 9445795905419894161444) (lf 7449747535) (lf 7449747535)) (lf 9372026984762366017742) (lf 131954280783936)) (node (node (lf 4093992973) (lf 8707556834106585333772) (lf 4093992973) (lf 4093992973)) (node (lf 1549291054145634328) (lf 9445804931310846591046) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 9445854497302812360888) (lf 9371783751342576058408))) (node (node (node (lf 13355786375) (lf 9298276029010826690656) (lf 13355786375) (lf 13355786375)) (node (lf 1126003273486450842) (lf 1062927584633110542) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 17248821457) (lf 9482770506747171569856)) (node (node (lf 1253401) (lf 114361222430762) (lf 1253401) (lf 1253401)) (node (lf 12027736546106338197510) (lf 8781641055673546145818) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136904835899561) (lf 3277145)) (node (node (lf 2885984291) (lf 936823494652805128) (lf 2885984291) (lf 2885984291)) (node (lf 16040714383) (lf 990906273405468714) (lf 16040714383) (lf 16040714383)) (lf 1153054011731837160) (lf 9371810764144247308312)) (node (node (lf 131403384938639) (lf 999876089398771724) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569883) (lf 8707863122861712195676) (lf 14698569883) (lf 14698569883)) (lf 16846119099) (lf 9150593959243499175976))) (node (node (node (lf 7379454317793297612932) (lf 806234502379896840) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 139100906021045) (lf 8191291195521168441358) (lf 139100906021045) (lf 139100906021045)) (lf 130307497681061) (lf 3195149)) (node (node (lf 4093878299) (lf 1112518864292118608) (lf 4093878299) (lf 4093878299)) (node (lf 15638077641) (lf 7674692301558441803812) (lf 15638077641) (lf 15638077641)) (lf 16040943843) (lf 3260783)) (node (node (lf 15503532199) (lf 8707754990291166740488) (lf 15503532199) (lf 15503532199)) (node (lf 14295916691) (lf 1153051255569743914) (lf 14295916691) (lf 14295916691)) (lf 2056419) (lf 1135039057694261272)) (node (node (lf 1466531) (lf 8560181039900245147660) (lf 1466531) (lf 1466531)) (lf 123709890928797) (lf 141304224653533) (lf 1080969475765305396)))) (node (node (node (node (lf 1335429) (lf 131956429357152) (lf 1335429) (lf 1335429)) (node (lf 1564839) (lf 8781695091172493295628) (lf 1564839) (lf 1564839)) (lf 140202699612375) (lf 9445881521099734106334)) (node (node (lf 14026924173) (lf 1112511163147206668) (lf 14026924173) (lf 14026924173)) (node (lf 17114325179) (lf 8117306067439661121562) (lf 17114325179) (lf 17114325179)) (lf 128108608413863) (lf 3359031)) (node (node (lf 52228882915343) (lf 639585916695986184) (lf 52228882915343) (lf 52228882915343)) (node (lf 1712333) (lf 8191345250811324891172) (lf 1712333) (lf 1712333)) (lf 13503584176538449985582) (lf 954848892238331932)) (node (node (lf 1044936279962468488) (lf 8559928838321111941132) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108007568553853078) (lf 8191291226307494019142) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1040503) (lf 131954818400286))) (node (node (node (lf 1155205) (lf 9150593983432754987092) (lf 1155205) (lf 1155205)) (node (lf 16711688377) (lf 7674584203072756809742) (lf 16711688377) (lf 16711688377)) (lf 8657838173) (lf 14167680482238421467232)) (node (node (lf 5704491033) (lf 1112519959374577678) (lf 5704491033) (lf 5704491033)) (node (lf 15369609417) (lf 8707709964190497603610) (lf 15369609417) (lf 15369609417)) (lf 13282196222757368004648) (lf 3342663)) (node (node (lf 1302685) (lf 9445426594857286320136) (lf 1302685) (lf 1302685)) (node (lf 5302181903) (lf 990895278289027114) (lf 5302181903) (lf 5302181903)) (lf 9372026984762097385646) (lf 16107765827)) (node (node (lf 303117) (lf 7305649320498383061004) (lf 303117) (lf 303117)) (node (lf 1794139) (lf 8781641085360360095824) (lf 1794139) (lf 1794139)) (lf 2056315) (lf 1026930677478359080))) (node (node (node (lf 13355901063) (lf 1117024664285020260) (lf 13355901063) (lf 13355901063)) (node (lf 4362575931) (lf 8117414147233648443406) (lf 4362575931) (lf 4362575931)) (lf 15772459235) (lf 3162371)) (node (node (lf 101165338640520) (lf 135805658841130) (lf 101165338640520) (lf 101165338640520)) (node (lf 127008023044231) (lf 8781713113267584204826) (lf 127008023044231) (lf 127008023044231)) (lf 9150666052579047833768) (lf 3277149)) (node (node (lf 1017911383462019235) (lf 1071931485487185928) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 184724396580942) (lf 1071971067906097194) (lf 184724396580942) (lf 184724396580942)) (lf 1153054011597586640) (lf 1035937875659374616)) (node (node (lf 130853629116558) (lf 1152998479011069964) (lf 130853629116558) (lf 130853629116558)) (node (lf 12839492374438441861204) (lf 8781695135152958406748) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889361469) (lf 1080990365681238056))) (node (node (node (lf 352267) (lf 1112516660436992008) (lf 352267) (lf 352267)) (node (lf 864795044787683484) (lf 9445669792535699652622) (lf 864795044787683484) (lf 864795044787683484)) (lf 130307766132901) (lf 3162383)) (node (node (lf 51131384569883) (lf 1071984262045827123) (lf 51131384569883) (lf 51131384569883)) (node (lf 745551) (lf 8707709969688055742500) (lf 745551) (lf 745551)) (lf 68726792478821) (lf 3391859)) (node (node (lf 15503581351) (lf 8707800026287440527368) (lf 15503581351) (lf 15503581351)) (node (lf 981902380739747986) (lf 8781541995173441486908) (lf 981902380739747986) (lf 981902380739747986)) (lf 1859763) (lf 1080956280014962716)) (node (node (lf 93091568025198314593337380) (lf 8117504218126684389388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9298167940976811344076) (lf 139104664527037) (lf 1135039059573309492))))) (node (node (node (node (node (lf 286725) (lf 9298167925027583557696) (lf 286725) (lf 286725)) (node (lf 1098979476296319140) (lf 9445669791436188024844) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9298167940976408625308) (lf 9445872513900345000124)) (node (node (lf 1206980094170578948) (lf 1112467182681440268) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362592315) (lf 9445723835731228196878) (lf 4362592315) (lf 4362592315)) (lf 15906676901) (lf 3326223)) (node (node (lf 10537361549) (lf 6936606350433440595976) (lf 10537361549) (lf 10537361549)) (node (lf 1695949) (lf 8191246171619522560036) (lf 1695949) (lf 1695949)) (lf 139104396091621) (lf 3219847)) (node (node (lf 7046766601) (lf 8707908112678497615880) (lf 7046766601) (lf 7046766601)) (node (lf 134155184283858) (lf 9445669817824467091516) (lf 134155184283858) (lf 134155184283858)) (lf 16980582645) (lf 8264979100320919928860))) (node (node (node (lf 1335435) (lf 131956697792612) (lf 1335435) (lf 1335435)) (node (lf 2023575) (lf 6051225688587089690638) (lf 2023575) (lf 2023575)) (lf 9371954918371161129118) (lf 2105473)) (node (node (lf 14026907785) (lf 1112518859728715788) (lf 14026907785) (lf 14026907785)) (node (lf 8657575997) (lf 936833390257455130) (lf 8657575997) (lf 8657575997)) (lf 9076870068535266394310) (lf 3391803)) (node (node (lf 10671579279) (lf 8707502788712033533960) (lf 10671579279) (lf 10671579279)) (node (lf 1679501) (lf 8560289139485441769508) (lf 1679501) (lf 1679501)) (lf 132507192058031) (lf 954855489308098600)) (node (node (lf 352293) (lf 693631311247785996) (lf 352293) (lf 352293)) (node (lf 6510272537) (lf 8707854103567829532742) (lf 6510272537) (lf 6510272537)) (lf 2023655) (lf 9150368779262130241576))) (node (node (node (lf 2617319431) (lf 1135039061855010902) (lf 2617319431) (lf 2617319431)) (node (lf 33539064422427) (lf 9445471634152094990350) (lf 33539064422427) (lf 33539064422427)) (lf 15101321437) (lf 141304359002337)) (node (node (lf 10182981059645553180676) (lf 1112510065246175268) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 116561924391044) (lf 8117504225823265783834) (lf 116561924391044) (lf 116561924391044)) (lf 128108608659657) (lf 3211601)) (node (node (lf 1581213) (lf 8117306057544056471560) (lf 1581213) (lf 1581213)) (node (lf 14966989007) (lf 1153024867290284074) (lf 14966989007) (lf 14966989007)) (lf 141303419363561) (lf 131956428505155)) (node (node (lf 4093943821) (lf 8707601870102859120652) (lf 4093943821) (lf 4093943821)) (node (lf 14967087323) (lf 9445732879214366670928) (lf 14967087323) (lf 14967087323)) (lf 17114833147) (lf 8265096200508301541416))) (node (node (node (lf 1188963496369373188) (lf 1144052859924365436) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 68723570860061) (lf 7674737325460087685134) (lf 68723570860061) (lf 68723570860061)) (lf 1053968771944571042) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 936857586157355078) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035945575865442438) (lf 990882084149346340) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7449960491) (lf 3318163)) (node (node (lf 1026919682362613922) (lf 8191201120230085984264) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15101206729) (lf 1153042459476590634) (lf 15101206729) (lf 15101206729)) (lf 2007267) (lf 8265096191712208519192)) (node (node (lf 4362461225) (lf 8560136003903971360780) (lf 4362461225) (lf 4362461225)) (node (lf 123709890978005) (lf 8781713150650979549278) (lf 123709890978005) (lf 123709890978005)) (lf 141304224768221) (lf 1008916279371497518)))) (node (node (node (node (lf 286727) (lf 1144046259633373248) (lf 286727) (lf 286727)) (node (lf 1564857) (lf 8781641047976964751372) (lf 1564857) (lf 1564857)) (lf 105784551419033653416149022) (lf 115457138711704186634747966)) (node (node (lf 9961593097067773902854) (lf 98415686270988) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4228243487) (lf 9445732842930482954254) (lf 4228243487) (lf 4228243487)) (lf 57731273482311) (lf 3326229)) (node (node (lf 121508719730843) (lf 8190984947447971807240) (lf 121508719730843) (lf 121508719730843)) (node (lf 1794255) (lf 9445624768634053771300) (lf 1794255) (lf 1794255)) (lf 1135039063399416012) (lf 3441023)) (node (node (lf 101716168319113) (lf 6051171644292049518604) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839052823) (lf 9445732868219250393148) (lf 5839052823) (lf 5839052823)) (lf 16980549861) (lf 1080987066340999196))) (node (node (node (lf 872488965) (lf 136355549610104) (lf 872488965) (lf 872488965)) (node (lf 4362543129) (lf 8117261024846317568014) (lf 4362543129) (lf 4362543129)) (lf 6510338141) (lf 70927023808609)) (node (node (lf 1204243) (lf 806229005224329230) (lf 1204243) (lf 1204243)) (node (lf 17248559295) (lf 1071941381091835930) (lf 17248559295) (lf 17248559295)) (lf 9076870067985174806694) (lf 3506497)) (node (node (lf 14966579351) (lf 6936669400828223897608) (lf 14966579351) (lf 14966579351)) (node (lf 1695823) (lf 8707908128071660404772) (lf 1695823) (lf 1695823)) (lf 140203773485231) (lf 131953073414190)) (node (node (lf 4093992997) (lf 8117261023746805940236) (lf 4093992997) (lf 4093992997)) (node (lf 8120868889) (lf 8707908146763358076998) (lf 8120868889) (lf 8120868889)) (lf 8658034793) (lf 1080962877890134056))) (node (node (node (lf 4764917767) (lf 1117024664016584800) (lf 4764917767) (lf 4764917767)) (node (lf 855787295844221082) (lf 990869989521440782) (lf 855787295844221082) (lf 855787295844221082)) (lf 141302345474257) (lf 141304224751809)) (node (node (lf 14429642899) (lf 1071955128611618852) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 8781587012478017601562) (lf 1630279) (lf 1630279)) (lf 136904835915945) (lf 3342673)) (node (node (lf 1843393) (lf 8781388844198808289288) (lf 1843393) (lf 1843393)) (node (lf 13893165199) (lf 1062958370958917674) (lf 13893165199) (lf 13893165199)) (lf 132507057856721) (lf 900812294651707416)) (node (node (lf 7449468971) (lf 891789696731267084) (lf 7449468971) (lf 7449468971)) (node (lf 14967070931) (lf 8781713142954398154832) (lf 14967070931) (lf 14967070931)) (lf 17114816747) (lf 8412724196293774934056))) (node (node (node (lf 11342651529) (lf 1112467182413004808) (lf 11342651529) (lf 11342651529)) (node (lf 4094074909) (lf 8707754993589701623822) (lf 4094074909) (lf 4094074909)) (lf 15638241507) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 1112511167710609488) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128107132035271) (lf 1071946878649974820) (lf 128107132035271) (lf 128107132035271)) (lf 16040960235) (lf 3309929)) (node (node (lf 1026919682362613892) (lf 8117459179931387346952) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 102157552558725185994768402) (lf 1071984262045827114) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2023651) (lf 1080987066072563736)) (node (node (lf 483379) (lf 7674737324360576057356) (lf 483379) (lf 483379)) (lf 139103053766813) (lf 139105067049149) (lf 1135039059170656302)))) (node (node (node (node (lf 1106053) (lf 131955758268502) (lf 1106053) (lf 1106053)) (node (lf 1564851) (lf 8781650055176219508748) (lf 1564851) (lf 1564851)) (lf 140202833862875) (lf 141304358756543)) (node (node (lf 7600842271574514024582) (lf 936847138179645452) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 17114341567) (lf 738675004102967322) (lf 17114341567) (lf 17114341567)) (lf 131407277777123) (lf 3195179)) (node (node (lf 121508719730829) (lf 9445363544462503018504) (lf 121508719730829) (lf 121508719730829)) (node (lf 1794187) (lf 8707800041680603316260) (lf 1794187) (lf 1794187)) (lf 69826438324327) (lf 954846693215076376)) (node (node (lf 828755251310133384) (lf 7674485122781442850828) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1108007568553951430) (lf 9445795918614033694780) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443547829) (lf 1135039057962696732))) (node (node (node (lf 11074084997) (lf 8265105231896812109908) (lf 11074084997) (lf 11074084997)) (node (lf 12416622745) (lf 9445426598155821203470) (lf 12416622745) (lf 12416622745)) (lf 8657838175) (lf 70926889590849)) (node (node (lf 945853788618670227) (lf 135799215833102) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1153027620231151800) (lf 8117414153830718210074) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 66527500754985) (lf 3227975)) (node (node (lf 122606218076303) (lf 8559982879317617229832) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436465167) (lf 9445804912619148918820) (lf 5436465167) (lf 5436465167)) (lf 9372026984762366017710) (lf 123158725222496)) (node (node (lf 7315365931) (lf 9445426597056309575692) (lf 7315365931) (lf 7315365931)) (node (lf 1549304248285167640) (lf 8191345275000580702288) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 1153058410315284664) (lf 8265006128515753967656))) (node (node (node (lf 10134610055) (lf 9372063005305799114848) (lf 10134610055) (lf 10134610055)) (node (lf 1126004372998078618) (lf 1071934784022069262) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1153045214564942032) (lf 9482770506746634698944)) (node (node (lf 204809) (lf 127555362160682) (lf 204809) (lf 204809)) (node (lf 127008023060679) (lf 8707863086577828479002) (lf 127008023060679) (lf 127008023060679)) (lf 132506789159081) (lf 3178845)) (node (node (lf 11208532131) (lf 990866690986557448) (lf 11208532131) (lf 11208532131)) (node (lf 8781650092566125265038) (lf 999913472794427434) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1085498367919587536) (lf 963880281621315608)) (node (node (lf 131404458745999) (lf 1044912086343565324) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846119067) (lf 8781650099156684619868) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026) (lf 9298167911833444024360))) (node (node (node (lf 106507) (lf 98415417835528) (lf 106507) (lf 106507)) (node (lf 139101174472885) (lf 8560226076996030562318) (lf 139101174472885) (lf 139101174472885)) (lf 15369789605) (lf 3244301)) (node (node (lf 6241361947) (lf 1071971072536854608) (lf 6241361947) (lf 6241361947)) (node (lf 14027399305) (lf 8117414159328276348964) (lf 14027399305) (lf 14027399305)) (lf 16846282987) (lf 3285391)) (node (node (lf 11745419427) (lf 8781541966586139164680) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 7674737350748855124028) (lf 14698602707) (lf 14698602707)) (lf 2056403) (lf 1144046256949018648)) (node (node (lf 1466515) (lf 8707754992490189996044) (lf 1466515) (lf 1466515)) (lf 139103322218701) (lf 141304224653501) (lf 131954818580532)))) (node (node (node (node (lf 1138823) (lf 1117015866312949856) (lf 1138823) (lf 1138823)) (node (lf 1564823) (lf 9445777877827245113356) (lf 1564823) (lf 1564823)) (lf 122610245099679) (lf 9445881521099734106302)) (node (node (lf 1171593) (lf 1044933529236733964) (lf 1171593) (lf 1171593)) (node (lf 12819226783) (lf 8560027925209495666714) (lf 12819226783) (lf 12819226783)) (lf 131407143526599) (lf 3408183)) (node (node (lf 52228882882575) (lf 6936615357632695353352) (lf 52228882882575) (lf 52228882882575)) (node (lf 14832771277) (lf 8560280132286187012132) (lf 14832771277) (lf 14832771277)) (lf 13503584176538181550126) (lf 963856091493089308)) (node (node (lf 1044936279962452104) (lf 8707502790911056789516) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510272597) (lf 8707800060372300988486) (lf 6510272597) (lf 6510272597)) (lf 974951) (lf 1080987066475216926))) (node (node (node (lf 1351813) (lf 1144046260975550548) (lf 1351813) (lf 1351813)) (node (lf 12416524441) (lf 8117306060842591354894) (lf 12416524441) (lf 12416524441)) (lf 70925010313297) (lf 14167680482238152835136)) (node (node (lf 10182981046451145162756) (lf 98417296883748) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 15369674953) (lf 9445579727140221845530) (lf 15369674953) (lf 15369674953)) (lf 1621361843598311464) (lf 3162443)) (node (node (lf 1302681) (lf 738665108498317320) (lf 1302681) (lf 1302681)) (node (lf 7449862223) (lf 999902477677985834) (lf 7449862223) (lf 7449862223)) (lf 9372022478413690945710) (lf 136352864755832)) (node (node (lf 892965) (lf 7674584201973245181964) (lf 892965) (lf 892965)) (node (lf 6376104027) (lf 9445723872015111913552) (lf 6376104027) (lf 6376104027)) (lf 8523849851) (lf 1035937876733116456))) (node (node (node (lf 13356032135) (lf 1117024664419237990) (lf 13356032135) (lf 13356032135)) (node (lf 68723839311931) (lf 8191201123528620867598) (lf 68723839311931) (lf 68723839311931)) (lf 15369789603) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 1062952878165819452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035945575865450695) (lf 9445795899922336022554) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9150666052578913616040) (lf 3293533)) (node (node (lf 1351717) (lf 1152996279987814408) (lf 1351717) (lf 1351717)) (node (lf 22549241934) (lf 1153035862406725674) (lf 22549241934) (lf 22549241934)) (lf 1007733) (lf 131954818351128)) (node (node (lf 130854635823246) (lf 7305757406889440149516) (lf 130854635823246) (lf 130854635823246)) (node (lf 12839366271999406669852) (lf 8781713149551467921500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672658419772) (lf 1117024660258488360))) (node (node (node (lf 1155211) (lf 1062947927477813256) (lf 1155211) (lf 1155211)) (node (lf 1135012671898730676) (lf 8191345238716696985614) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 16443580645) (lf 3211535)) (node (node (lf 4093878285) (lf 5239505895649074839560) (lf 4093878285) (lf 4093878285)) (node (lf 876623) (lf 8781496945983028166692) (lf 876623) (lf 876623)) (lf 8389501035) (lf 3539315)) (node (node (lf 1384489) (lf 8781587002582412951560) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 9445624781828193304636) (lf 1744981) (lf 1744981)) (lf 1728691) (lf 6862999529118679597084)) (node (node (lf 103916265447589) (lf 8191291194421656813580) (lf 103916265447589) (lf 103916265447589)) (lf 8265136760400524181660) (lf 139104664395965) (lf 1080969476167958586))))) (node (node (node (node (node (lf 548869) (lf 1080990367291850816) (lf 548869) (lf 548869)) (node (lf 1098981675319574692) (lf 8191345237617185357836) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1826911) (lf 2089087)) (node (node (lf 10537246853) (lf 806234502648332300) (lf 10537246853) (lf 10537246853)) (node (lf 4362592287) (lf 8560289127390813863950) (lf 4362592287) (lf 4362592287)) (lf 16443547813) (lf 3195157)) (node (node (lf 12684861595) (lf 7305541231908302716936) (lf 12684861595) (lf 12684861595)) (node (lf 1794253) (lf 8560181053094384680996) (lf 1794253) (lf 1794253)) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 92919941079177) (lf 8781695088973470040072) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 8707854098070271393852) (lf 1761367) (lf 1761367)) (lf 16712114405) (lf 1080969474154692636))) (node (node (node (lf 1335443) (lf 1117018065336205412) (lf 1335443) (lf 1335443)) (node (lf 9076653869361316282518) (lf 6936669404126758780942) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9371954918370892693662) (lf 70927023841401)) (node (node (lf 1712269) (lf 1071955127001006092) (lf 1712269) (lf 1712269)) (node (lf 8657575993) (lf 990876586591207450) (lf 8657575993) (lf 8657575993)) (lf 9076870068535266394278) (lf 3350935)) (node (node (lf 12819095707) (lf 8781289765007005958152) (lf 12819095707) (lf 12819095707)) (node (lf 15906611405) (lf 8707863092075386617892) (lf 15906611405) (lf 15906611405)) (lf 140203907735727) (lf 1008898684836642856)) (node (node (lf 499755) (lf 6936669403027247153164) (lf 499755) (lf 499755)) (node (lf 8120885273) (lf 8781641079862801956934) (lf 8120885273) (lf 8120885273)) (lf 2023639) (lf 9297942731852075089960))) (node (node (node (lf 4764803079) (lf 1144046261109768278) (lf 4764803079) (lf 4764803079)) (node (lf 94905178124558541550665770) (lf 846754799298101262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 141302345490641) (lf 141304359002305)) (node (node (lf 2080579607) (lf 1044933530847346724) (lf 2080579607) (lf 2080579607)) (node (lf 125358017413252) (lf 8191291202118238208026) (lf 125358017413252) (lf 125358017413252)) (lf 132506789404873) (lf 3244369)) (node (node (lf 1843357) (lf 8191093033839028895752) (lf 1843357) (lf 1843357)) (node (lf 16040730831) (lf 936857579513495594) (lf 16040730831) (lf 16040730831)) (lf 132507192074449) (lf 1117015862219309152)) (node (node (lf 7315169293) (lf 8781388846397831544844) (lf 7315169293) (lf 7315169293)) (node (lf 14832853203) (lf 8707908152260916215888) (lf 14832853203) (lf 14832853203)) (lf 16980599019) (lf 9150539916047970631720))) (node (node (node (lf 1188972292462395396) (lf 806221308240166920) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362575925) (lf 8117459183229922230286) (lf 4362575925) (lf 4362575925)) (lf 1876069) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 1112503470458011718) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14027399367) (lf 999889283538305060) (lf 14027399367) (lf 14027399367)) (lf 7181459499) (lf 3514795)) (node (node (lf 1026913085091496068) (lf 8560136001704948105224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16174948553) (lf 1062971565098647594) (lf 16174948553) (lf 16174948553)) (lf 2007251) (lf 9150539907251877609496)) (node (node (lf 532521) (lf 8707709956493916209164) (lf 532521) (lf 532521)) (node (lf 139103322218715) (lf 9445795937305731367006) (lf 139103322218715) (lf 139103322218715)) (lf 141304224768189) (lf 131954818531374)))) (node (node (node (node (lf 548871) (lf 1117009269243183188) (lf 548871) (lf 548871)) (node (lf 1515687) (lf 9445723834631716569100) (lf 1515687) (lf 1515687)) (lf 105785658228184424664121374) (lf 141304358985967)) (node (node (lf 9961593105863866925062) (lf 135799081615372) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8523341855) (lf 8707908115977032499214) (lf 8523341855) (lf 8523341855)) (lf 61029942616135) (lf 3162395)) (node (node (lf 12684861581) (lf 8559919828922833928200) (lf 12684861581) (lf 12684861581)) (node (lf 1925327) (lf 8117504231320823922724) (lf 1925327) (lf 1925327)) (lf 1135037413930598604) (lf 3178881)) (node (node (lf 128105521160357) (lf 639588115719241740) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609976631495) (lf 8781695117560772362300) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845) (lf 1080989265364287516))) (node (node (node (lf 73733) (lf 138554572865660) (lf 73733) (lf 73733)) (node (lf 8120639513) (lf 8191048001141289992206) (lf 8120639513) (lf 8120639513)) (lf 53332690051153) (lf 70927023808577)) (node (node (lf 221203) (lf 1112473779885522958) (lf 221203) (lf 221203)) (node (lf 12953559225) (lf 1153006175592464410) (lf 12953559225) (lf 12953559225)) (lf 1908841) (lf 3522881)) (node (node (lf 12819095695) (lf 7305604282303086018568) (lf 12819095695) (lf 12819095695)) (node (lf 5436465223) (lf 8781695104366632828964) (lf 5436465223) (lf 5436465223)) (lf 140203773452463) (lf 1008908580441292858)) (node (node (lf 2885984269) (lf 8191048000041778364428) (lf 2885984269) (lf 2885984269)) (node (lf 8120967193) (lf 8781713137456840015942) (lf 8120967193) (lf 8120967193)) (lf 8121032761) (lf 8264979106917989695528))) (node (node (node (lf 4765048839) (lf 1135039062526099552) (lf 4765048839) (lf 4765048839)) (node (lf 1126004373065261234) (lf 999877188910399502) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15101305041) (lf 9482770506747171700960)) (node (node (lf 14429708439) (lf 1153019921904435236) (lf 14429708439) (lf 14429708439)) (node (lf 12027736550504854511682) (lf 8560280126788628873242) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136905372803301) (lf 3162451)) (node (node (lf 1008911880251736216) (lf 846751500763217928) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 16040845519) (lf 1071965570347876394) (lf 16040845519) (lf 16040845519)) (lf 141303419347153) (lf 1080956279746527256)) (node (node (lf 7449468943) (lf 936825693676060684) (lf 7449468943) (lf 7449468943)) (node (lf 16846151899) (lf 9445795929609149972560) (lf 16846151899) (lf 16846151899)) (lf 17114816731) (lf 8486511172588747358248))) (node (node (node (lf 13490135177) (lf 806229004821676040) (lf 13490135177) (lf 13490135177)) (node (lf 68723570810909) (lf 9445624756539425865742) (lf 68723570810909) (lf 68723570810909)) (lf 128108474425509) (lf 3326217)) (node (node (lf 1286173) (lf 1044949474772582480) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 1153011673150603300) (lf 114912455614601) (lf 114912455614601)) (lf 15906726115) (lf 3391851)) (node (node (lf 6912548903) (lf 8191246156226359771144) (lf 6912548903) (lf 6912548903)) (node (lf 14430150867) (lf 1153049056546455594) (lf 14430150867) (lf 14430150867)) (lf 2023635) (lf 9150593950447406153752)) (node (node (lf 1482931) (lf 8117459182130410602508) (lf 1482931) (lf 1482931)) (lf 123709890928845) (lf 141304224719085) (lf 7084387492795500675124)))) (node (node (node (node (lf 1138821) (lf 1117010368754810966) (lf 1138821) (lf 1138821)) (node (lf 1466535) (lf 9445732841830971326476) (lf 1466535) (lf 1466535)) (lf 140202833862871) (lf 140204578824415)) (node (node (lf 9597722761) (lf 1112503466565697548) (lf 9597722761) (lf 9597722761)) (node (lf 12819325103) (lf 6936714446720102334490) (lf 12819325103) (lf 12819325103)) (lf 128108608643271) (lf 3309873)) (node (node (lf 990895282651873420) (lf 5682236760618164142088) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1925259) (lf 8781587017975575740452) (lf 1925259) (lf 1925259)) (lf 13503584176538450182222) (lf 1008889888743620632)) (node (node (lf 1044936279962468516) (lf 8117206980551277395980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1108007568553951382) (lf 9445804925813288452156) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443416757) (lf 1144046257217454108))) (node (node (node (lf 1122437) (lf 9150548947436481200212) (lf 1122437) (lf 1122437)) (node (lf 16711622837) (lf 738668407033200654) (lf 16711622837) (lf 16711622837)) (lf 70925010329681) (lf 70926889394241)) (node (node (lf 1946361875) (lf 1112511163281424398) (lf 1946361875) (lf 1946361875)) (node (lf 581699) (lf 8191201130125690634266) (lf 581699) (lf 581699)) (lf 66527500738601) (lf 3260743)) (node (node (lf 122608365592719) (lf 8707556831907562078216) (lf 122608365592719) (lf 122608365592719)) (node (lf 6375989319) (lf 891816085010481194) (lf 6375989319) (lf 6375989319)) (lf 8855513644349823500462) (lf 16107765771)) (node (node (lf 7315218445) (lf 738667307521572876) (lf 7315218445) (lf 7315218445)) (node (lf 1549304248956272664) (lf 8560280156475442823248) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1121531563521933496) (lf 1080969474959999016))) (node (node (node (lf 11208351879) (lf 9372081019704308629600) (lf 11208351879) (lf 11208351879)) (node (lf 1548349) (lf 7305757407988951777294) (lf 1548349) (lf 1548349)) (lf 7181475939) (lf 9482770504547611443392)) (node (node (lf 10268893321) (lf 129754385449002) (lf 10268893321) (lf 10268893321)) (node (lf 118210990497927) (lf 8707908122574102265882) (lf 118210990497927) (lf 118210990497927)) (lf 9150666052579048063144) (lf 3195229)) (node (node (lf 15235063971) (lf 1044909887320309768) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 1044949469739221034) (lf 1712209) (lf 1712209)) (lf 1153054011731837136) (lf 1008916277895102488)) (node (node (lf 104465350049934) (lf 1062926485121482764) (lf 104465350049934) (lf 104465350049934)) (node (lf 9224371956933029675162) (lf 9445732885811436437596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701) (lf 9371954888128416448552))) (node (node (node (lf 122891) (lf 1112497968739041288) (lf 122891) (lf 122891)) (node (lf 139101174472861) (lf 8707800029585975410702) (lf 139101174472861) (lf 139101174472861)) (lf 134706081112293) (lf 3260685)) (node (node (lf 33537051025421) (lf 1112519963803762768) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638012041) (lf 8191201135623248773156) (lf 15638012041) (lf 15638012041)) (lf 1126030764565946594) (lf 3309935)) (node (node (lf 15503515811) (lf 8117504215927661133832) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 8117459208518689669180) (lf 14430134419) (lf 14430134419)) (lf 2056371) (lf 6420223628153316507676)) (node (node (lf 1482805) (lf 8781541968785162420236) (lf 1482805) (lf 1482805)) (lf 139103322218653) (lf 141304224522429) (lf 1080987067951611956)))) (node (node (node (node (lf 1204359) (lf 1135030264822464608) (lf 1204359) (lf 1204359)) (node (lf 2023615) (lf 8781713105571002810380) (lf 2023615) (lf 2023615)) (lf 9371954918371161194702) (lf 9445881521099733975230)) (node (node (lf 14026924169) (lf 1062926485121556492) (lf 14026924169) (lf 14026924169)) (node (lf 17114325167) (lf 8707601877799440515098) (lf 17114325167) (lf 17114325167)) (lf 131407143526567) (lf 3424567)) (node (node (lf 52231030431759) (lf 7674485120582419595272) (lf 52231030431759) (lf 52231030431759)) (node (lf 15906513101) (lf 8707854084876131860516) (lf 15906513101) (lf 15906513101)) (lf 132507192090855) (lf 1008892087766876188)) (node (node (lf 3959808043) (lf 8781289767206029213708) (lf 3959808043) (lf 3959808043)) (node (lf 8120885333) (lf 8781587036667273412678) (lf 8120885333) (lf 8120885333)) (lf 974935) (lf 6641611585233067819048))) (node (node (node (lf 1105927) (lf 8412724221582542372950) (lf 1105927) (lf 1105927)) (node (lf 16711622825) (lf 8191093037137563779086) (lf 16711622825) (lf 16711622825)) (lf 8657838161) (lf 14167680481138641207360)) (node (node (lf 10182981059645553180690) (lf 1112497970618089508) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 14295834757) (lf 7674737332057157451802) (lf 14295834757) (lf 14295834757)) (lf 1621361843598295080) (lf 3195211)) (node (node (lf 1581215) (lf 6936714436824497684488) (lf 1581215) (lf 1581215)) (node (lf 6375989263) (lf 1044938474622779434) (lf 6375989263) (lf 6375989263)) (lf 132507192107241) (lf 1008922874092453972)) (node (node (lf 499725) (lf 8117306059743079727116) (lf 499725) (lf 499725)) (node (lf 6241869851) (lf 8560289163674697580624) (lf 6241869851) (lf 6241869851)) (lf 8389615723) (lf 131954818482216))) (node (node (node (lf 7305658333200028598407) (lf 1135039062928752742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094124085) (lf 8560136005003482988558) (lf 4094124085) (lf 4094124085)) (lf 15772475619) (lf 3318163)) (node (node (lf 85232590957989897477251082) (lf 1112518862949941308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 963883583378350214) (lf 846766893926006820) (lf 963883583378350214) (lf 963883583378350214)) (lf 1925227) (lf 3342685)) (node (node (lf 125905424130211) (lf 7305757404690416893960) (lf 125905424130211) (lf 125905424130211)) (node (lf 184724396580942) (lf 999920069864292394) (lf 184724396580942) (lf 184724396580942)) (lf 111830139851395718072385586) (lf 1117002668952191000)) (node (node (lf 1071961176664227982) (lf 7674692288364302270476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861148) (lf 9445795936206219739228) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672121417788) (lf 1144046258022760488))) (node (node (node (lf 1171595) (lf 639588116323221516) (lf 1171595) (lf 1171595)) (node (lf 9298023808194401697948) (lf 8560280120191559106574) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15638241445) (lf 3244303)) (node (node (lf 6241361933) (lf 5682227753418909384712) (lf 6241361933) (lf 6241361933)) (node (lf 745539) (lf 9445579732637779984420) (lf 745539) (lf 745539)) (lf 132507057873125) (lf 3252619)) (node (node (lf 2751766537) (lf 8560280116893024223240) (lf 2751766537) (lf 2751766537)) (node (lf 761941) (lf 8117504244514963456060) (lf 761941) (lf 761941)) (lf 9224480056518695862450) (lf 7084360458003596869660)) (node (node (lf 134702859460773) (lf 8560226075896518934540) (lf 134702859460773) (lf 134702859460773)) (lf 9298167940976811344028) (lf 139104127525053) (lf 1135039059975962682))))))
set_option maxRecDepth 524288 in
private def p23634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30823e2c5a10f89304e2d08c128f8f16843e347678b421d9a5f5c5a5182903a604080e881cb020407240eb810203aa076c08101d9025603f80948c37168c30d425583e20952129c1f104a5188e2d186228c3b168c30e40e78102039a044c07d011116de2d085b68b6716842d945b18b4216c2310c5a30c4102d60fa80b4840707bc10144a98b4a12a2256c5a5095912962d284a482e716940b944a78b4a129a255c5a50955056e0f9815a8af7169c5f543958b4e0e521cbc5a7072d0e6e2d3839a8ae315c42bd44d389a63072379c6f30dc71bd43714ce5807a0c841c184870595338e1a5831899270f2464946f78dca1bda670c46d08fa15fa66fc32105f20b1a66ec6090a352f5e1a883c5088a2f5a33cc0750cf1336e270851a99b30d3c1e284450841334e0178cd28cf300b433c4cd781aa1b34032866f8d4e19ba66ac5ad103919e604286790d4e1b341ae4cd381aa0192668c58d0c051bee0238c6a82db08242af86fb0d3905960c78226803705b400d8164999f0dc41eb4c93878e15fa358cc93066e0ce45e141938326089a351c2090d621a8a348c7050d21333601a819102d9332e18d82c49987070c66146738e0a19ca664c1c303522d02663c03d058d331601686e6998706ac4e5416183e20582660c3c507f932fe2e7861e997b083406d425183e2094263fcc8318fd32ee1b7857e997306ac59c4cb788ce12fa373c18517f51a4e3738692996b0dfc1ee4cb387ba32c636b86c4994b0c846524caf80d232b605e8cab8cce1a1e382868699530c6c1798550994b32941fd4ca787060e0464c4ca587060e0464d4c498b4e3122651c54706d51a2637f8688994305c40ec4c9f830a327606a806b805e01aa127c1f1049d15462a8836a98ab0f1462a4c9b99320c62623c5a7188d326627a84f30afd325e0988c74992b00540108166992732445cf833d173532461998331175531d62258c74991f18642124c8d8b1e15fa645c5cb049d32260e081bf13e9321e35386788daf1c1436b43998b4e0e62642c3c50849320e1e2861308861092640c1ab166d31fe222832902220f1421283fd0802185c2c7860298fb0c9401d847f058d31ee21f83628db71b6c37a86c906c531e62d385a3085131de183830518e7169c2d1841e8af7085c2bd84a6856710e41598323087e0c841928a0f03862f7a636c1f702d131ae0168066856731ac19082b3064a0ccc19a842b060e0c14639843918da283263ac613084931ce21c899698d70c8c19a843918d60c840e18a808be300dc03945e78bce17c42bf4c7180a60bac1704c6f83ae14f2635c42b05660c1c1828c6b18db184c098842498d70ccc19184390642070c5ee4c6782f60762159c32318cd0ab615682b3044d31a60fa81f30051319e19883250642319c21c8a0698cf0c84198843903862f4a632c49905d20b8234bc6e50d2d2f5e0988420977b1b3436f835b05f60f725dacbb5177a10cc21c8bd6977b2ed45de842d17892ed621a843f08762ed2631c02300320cac0444c61825604bc1134c5f864a0222213c03d0591108e213830d0845317618783130841316e06683968d37168c14d869a8c3f168c30f4c59847e066a61ac1ef046a080a126c08103e209323a4cc350e91315e032867b8cf61c0c33241398422083409c4c55888a1002629c6730e0a199c0324c5186b6313e33c86a70d99093614c824c8b6b16842da46698dfe19a22dcc5a10b712fe62d08bf8989b0f0c08d80dc98971a3c3384c49819e311e1b78398988b1ad437f867e98871b8438186c28d5f1abc3588708853b0a740eb4c4188d615fa614c5a1185130fe2c685050c0130f62ba860498770a7c29b49ad8b22081234cc1011359198633086989873168c2e2861a986f07bc13a82310b22080a61ac74b0c6a1cc2619c58d0c09081e0f7820698630d9c2ad46f9810207c437c4c2f8b22181237cc29104991ba637c86e8985b16842c582370b6530ae22c84a88d37174430f46638cc61a6c1044c298b0a16ca613c59504092fbe0f88bee984b07c42d185d10afd08060f78200840b07bc1024c238226180a123c1ed048d2fbe2e88bee83bb171430e41db83b6086c0ee468b8dea1a2a610c3cb01cd307e2d380c906de0e5a60ec5a10b0e1d9a5f6c1f104991cae2d08bec8e4b1c9c39583a90e491f0e2d087c2983716940bb8461094d30662b185750709305e2f9865907f62fb611f85890b6d1bb640488610c56218a11ec23d0335197e32f86ec8f9708e40cd87c984360ad23e3c23b0b711dbe01d8bec8ed7168411f85b8833b067410e8620833b168c1cb85750c3506660cc820f03391d9e11f85b68ecb1d943b3876b073a1dba3e2c2410b711f0e12085b68ed31da43e587d3073a1f1a3b4c7690f920e7c3e2476987460ea43e147658ec61da41cf87648ec70e8c1d48762982b05ec22c84a69827161c2d84c118cee303e37a86da981b00c40c1806698170c7c0128347181313b418c4c07879a15fa602c543180713b428546958e0a1a52600c1cf011d2ffe1e8831897fb05fc5fdc04700cd2fe62c285b4811f01dc04746fb8e0e1bea359c7030d652fde025808e97eb1c0c33d4bf381ae089a347c7030d1d2fc634887050cf92fbe14d825482c30a6c2e8825082bf057c0b0802897db0c94163485d90ba12cc3ee417382e6129a5f5c0c9072d) (q (ReplayFast.packedGroup 6 0x1d9a144c62b05120aa2411c28705511ef618d8c5a896712cc3e087bd09621eea259c4b3096e12d441144b3905612cc4134ddd86b2310c2054ddb8d8e0d726ecc33506ba1b340474dd789da14326eac5c50c3d374e1a182ed05860b14260801505c137462a68dcf863e0daa6e6c3c5069e0c6266fc03d19bd372e199835c9b93011c6e3cce91b361bfa6e2c43d06b1370e1bd8d4298bb0c3c62e841f054218726ccc3c51b313706189850a9b7f04241e583fc9b7b0c4c1fe4dbb8886341a643cc87177936e66cf835a9b6f19a46694db5808e334a683c34f1a0d341668286649a87144428585c71a8536c601980f1015e021433886750d661a246d84db388f232ba6d8c2d1073a0e9405e4c6d8be6114420083130a0d030663680c09b5f0fec6d6c4f109de36ae1c18da9870215fa6d3c1530025335e0178cd69b4b035405e46cd8d0a1b326d1c6c306b136860188b830dfe367e33786cc9b3b17cc1fd4cdf890a337a6cdc6b50d8d36661a884209b2f0efc3504d0f8262343a6cac45d08b200a417182e1069230826c9c34905c136460ed87e69b1f0ba463e4d8d8bae143a69ac3391a69362e22c857e9b130f3c1e68d709b0f11740ba815a9b0b012c19d808c86071ad418144e389c61a826a5c2f71a95360e1a58c9a853303ac14c80e698030d046004d8183a22fda6bfc22103b135ee6bd80bc9afb10041fe858f0b8e15fa6bdc00b00c935e636786b69aef012c67486bb0d0a31326bac36f070935ce1ea83d31ae311c4240857e9adf146437b8682873b0e741684d6d82ee11840ad4193819e0e6a0c5c18b032535ae2c684889ad30cf434f4d678d1a1b7a6b2c1d303aa089a6b1c37707313586019808499730cdc1c58cb89abf199c3398c909abb0554113405780aa015c1134ce9867233a26adcd450631356601081689aaf32645ff4d5580ba089a6a9c4ed17ff02045ff429985321b925c1c18317f51c4e1a5871293bf10c41ed41a1970606844ef832b007602226a8c32b1a9f00e40444d4d89da338a695c58b1a55352e191847918b5351e1c58d469027123c4094091867e046c0484d4988a210026a3c339091e0b3a6a2c4f11a8713bc2bf4d31864e34c26a0c595040d34fe05780f10c1907de0fb80c09a7b07ec0e4848b0a6d34ee1c582d09a730c9c23c82c307020e0c69bcc930afe13c46994d3589ca1a82699c323063134c6285850f0be61562697c5ad0c7534b619f8c749a4f0c8c6934c8b89da0d2c29f8c8a9a330cfc68c4d2b846e16d2694c02702cd349e2428cc69a4b07ec6228bf69a47049404a4d21864611c424082bd1926100c28183189a3f0f4c2bf4d1d8bf2324c18c4d0381e2340a646c3711919346e0238c53805a03fc06a8c530109346608d808c9a2f17bc2bf4d15864e344e2f985069a230c8c175848518b501a60bf80d500d133ce1198597040532362e48c8c988300f424282ca97032fd437440c383ee030a5bfc13b01292dd614d85d10c452ce623b8c4095e711642534ab3811602aa374c1cb17ed0826374820892c30dbc1cb41a193be028c4b081a1167129661a08cf2834306840d28af283432ce44ef8b8301322964020802f020a2acc057811116fe0efc07781cb03422e045ba4caf89da14fc2854b81807200bc195848505961dbc1be82e91702061406a8cae834301e415b8bf70cfa1a4400981a101c1343e1a88424986b165c61a4bf381b22fca67fc3bd19fd342e643808493bf342c4ef4d0d86461204287858f0595342e0d48b389a131acc3324d078c26107a06ec0af01ea0372682cbf50119340e05780dc9a03126416e4cff885a0f725ffc34f17fd33f632d866500cd33ee1628cf98b26122267bc053005133d660f82de9973199435982d098ff0d3c63f46d98d821b625c1ccb9170533ce0208c0088df055c23746ab8106018405546a585521a943554cf182aa00a2677c475090e15fa676c3d10de91c362c384c308b2122234ec69d0e1933ae1df80af01c133a624781fa99cf07ec28c8cc38dee1ae264bc04100c932460168084991f0e2c3834c8b893214da641c041011912561a582de88df11bc24a846498eb01040474c65869a016404a4c5f8ba20a6c1274c4d839e2fda60bc11b0c1a002c0464763888a0f141a784248e271264170471180b21b82383c04b05a11c161908c5a8e070e1c1684701864e305a33cc32f0cf11bfe197835c8dfb070466146f5869e31d2378c353192d1bbe1a78c8e8c1b01e4626419d8b4606722cec3af0ec5124e2ce8492834701ec0d142d38b361832070c07901c1037e03c80de859f0adc16741fb856e0b4a06ec07901b9024603b809083d707ac0fd409380ee024a046c07701190b4615b82d0810b01d404246e583e2322a358c6b1065e3242370c34b18c91a9e1a78c828d3b1c0434e468d8d4e1a32342c6a70d091a8638286a080271c1400944eb8e0e13aa352c7070d491b4e37287128da31bd438846cf8dea1b4a360c6ff0da11ad637f86b486db1c0c1b6469f8e061a7a32dc7030cb51afe38186f08d7b1c0c370455f8dfa157a275c6ef09d50db6367836c86071b0418146a18d7e0c0a34fc6bd0605082635082088d3b1a7c104465d8d3a0822009c65d0025196e32d801297ef0cec03b8bf698b700dc1634c2b80fa317a610c37718b507762d181dc983b16946154c158102) (ReplayFast.packedGroup 6 0x145c5c48abd03422e1621c8de901fe0dfc64345178a2e2af61738d2715fe06ec75e451781aa00bc0d08517069a0d2c5318b9718ae2d1228bcb850a2e0c8c47188e1157a2e441748479058e005400b8d3905c12af60c281a111c623841c18d4506462af418c8c9d1b3e36e255ec07d0102357c4f580f1157936e61e28e1b17192e161918c4115fe2e147298ec4970b310457f8deb1722060c01885170646238c470848108e235c46a28c930bd2100c1fd80ef08562e140d08d5f06320cb41a68a63008236e40334d5f80fe01f45318d5f13d52e161a18d0b002e34ca28bc38118822bfc28b8b851a1600ec762cec51689145e1c08c4115fe37ac5c883c70646145c531807f069a0c645a28ec70a06100c0a383fa9d8f394c762c1af13d537ae17484791c7131061918c408a2f060c02083351bd6145c4f54ec3806e0bac1624ec1830600c47404ebf968a06ac5ca8d51034a2bfa28bc02f0222354457f80a70a2e06825c0cb810cc93af605389ea9d2701047498c009d770dbc1ca4d3b877a35a229dc44f06d514d629d830f0a6933c619580888d37017467845dd866e34ea2dec6210d360a5414045318a5a14c418c42898b7a177414446af81e203d450545dd8d5e1772129c08117da094c10685630b6d08c6118859104013ae6326823b17f13ade0898eaa9d6b16142d84eb3853e1882758c29704a93abe01280171a561dac0b44e8986823a22756c445029d3aae2fb84009abf00b40208d5f00cd3aa62c582370b6d34f619d8d3c9d4f17fc2864ea581a20b5c6234ea38c822fe23e1c5890f85077e0bd81de8c2b185409984248de708741cb460d8a3a1bcc2054093823618345f880929d4310e46f64115822a353a74fc3330096073c0478e9d97ea1b0c37f4e9b866a01040c28dea8bfb17f42bf4e97878a0d1474b46638086198a74cc05900513a5e22084249d2b39ec5fa8e289d2736dc33f4c83867e320a73fc0471cfe1bfa748c0310a2f05fc740440f80b21b2c20786f70602145a744ce89011d3a3e0258ce89d1b32c41ef4d059a0a0192745c0d50e993a2634186f70a353a1e0108c1b05c12e0e0188b8290ab182442a42ef86860bbc742c05305c1308e1fd83fd0ace15d46114e8388b21292740c33500820d7473fcd9f00cd37ae1ae8d9f18d51bee37f8d9f0df52fee0238bfb1a1233a2091cdeb0cf9038612280fb01c102c6058812301cd39f60c3815502c539ee0e5808e8907120c239857e881f0d3436586c30dee1af4207840b02320e1c04a82e50392122c28e4e798282025270cc42f1c310ace1ae82b306c5315e0e88c569cef0ac42ac4dc1860e370273ac037059139ce23c8e6c9ce3051c6a8470786761c1a737c31f0bfe113c089850f0802120c2398c92998f0c6c6634caf88f60cac6574d3d80962fd43598d3d011d07fe0b3801b02ae07fc2bf4e6d85ee316a702c31b05ce0b0a383c6b317ea012c383808d070e3812735c327062614042014d39892e34e2734c4710902399e64983fa9ccb033c1cb4e6388f61422685c31b05ce0b1236fcd0b0dbd3986059837a9cbf0c7c223854f06d539762c783849cb717d42844d9d878a110c6ce4e5985d2331a6aac05b1aa9395e19282c49cab00cc0428c4f989e1bfa1b0c43f06c1394e01d82ca8cc701143314c5198a20212728c04119a5393e02c834d05bd34061a58d009c9b010419a8e4b9b720192724c0151ab1391e19082ca83f707ec6cd835c9c8b009c0b44e438642390601b82ca9c7f0e1c71ec33b0e0d38ee19a835a9907046c6414e3986420b0a71bc3f10b1e180271ac329022a02226c9c3991b260e5a719c39707411fbe677826b807a0b2a131c26b04da098c3f74e31808234140334e2b83e207bc7154e2f82260a0262bc3350082315c0474e2d822617dc1ff4e2b82260ac42fb827e902f070c40b4e298d860d7260bc68f17ea0cfc60b4e278a82375a235c46b19253896020804b120d388e0258dd89c4303340144e1f893a0b9270ec5a50b4614f257dc5970409205e0df81bb15f51d5e0dc89c48eab1d5440b875707461d7a40bc3a7074a20723aac8110eaa0ebc40b409380960cec0494e1b8866386619883609c2f0cd41ae4e15830a06044a54709838606f40e089b88cc319843844791896a1e42709c5a50b4614ca708c0311c1f0104033484380b60b8241bc0411bb120d618a82190ecb017c63444cb899616da048c0af012216765f8860c87431d942ce8835074a0e8441d4835906e0eac421459d875a16741d38834898b131460e4e0d868e15241b54e0b86422c7418d8b130872382c1908b1d064a270c6f486730d8a0c6c58982fb06bd382e1908b1d064a270c704c37f1c05381e27083330d3d104608c83870821381608c84209c0703fc6f48c1107b93806362835c9bff270c6fec1a915d137ee1ee8df9981e1b241af4df7877a0cc435044e380f6138a288c5111385101602581fa87ff0ffc18384048de30f143784df588720d6a60ac109182937ce1e88129084103761df80dc9be30dfc67f4c75808231d40f08c6a9bdf070c5964ded86b61b146f5c6731bd300cc6f3c0ff01090b4602382d08a2306dc57445098a120c242884de582f6129a6f1c3d101d105d60148c6902ea089a6f0c5c70b920c62389c2f100a61c4a6efc3210631209e269872b05911d9e32b86550b0a))) (q (ReplayFast.packedGroup 6 0xc9c6a185f90a113a1e02c834d00fe3a1a771c18300d53a1e79e8e871dc53dc67b889c09f1711d427b4f8985d23e1222fc45f094d3e1e2ca857e9f0b11fc7c04c1183fa0a0a23bcc1107c511ae23b846a9f070c3420146d18c7e1b443644ec59bee3b127c0c03d06420b1a5cbc3c7172d3dfe0238f7e9e0b3c144714f7f99a6367c6e54f7d88f20b0a7bdc6b70dc6102a181c2b7077a0c0c4714f799a8a3d62607c1af16b519de60786769eef00dc6344f758b5a213242ac5ad10a93dce6a38f058d6a3c126f8c3210801180e2ba8602819303241cd4c0f981e37c2447c88f111a089a423c609108d3dc630489c89edf0ccc1988a14956b03c455a4c3d8ace30f27b6c0ed01ce041c12745fd8bda17f27b5cb09038e06dc5704f698a060fea7b3c82d105212d43df4f6581fa03c449643b988760ee2075c01b1a5203aa56acf4715a93b5e76b81a09ec70424058417582ea05e41134f618be611447664f47868a11047a34f5f8626100a7aec3331515176e2ed83e2998311046604dc39b82370a7adc2f105bd3d662ff83270a1d3d5e14a85389eab07bc0f981629ea704646c24f51816615fa07bc10301ee2b124d6c3d7063121ee78e86f70d96372a1acc43706b109ee14089ad04f50b8e02982e290f321ec43c82269e9f35541c982e49e9b113c18e84009a0b01046824f4b8b4614d2139c3bd07b503ae13980ea9e9307bc0f8827a9e8f0f143834f458b42168c32b4f43860a10827a0c67f0d6a323a79fc20f01b5113618e844d1c193cf602c82de8aa30c7422685508e0703c404240c18d661c0c5eb4011802205440604c5982e2316276ec1091db93cee1588107029d09c614882710dc93b4608483cb1da12fee0c28bfa9e73055c0144f379182230c0c54f3583fa089a3c7c4b70f1d3cce0d48b589e3b0ccc78e4f3182260ffa584c1bb16113cbe0d489589e5b0cc45f24f2b83522d32794c1bb03522baa793c0d501ea02f2792c445078a1bba791c18914013c861a8813101293c7e293852f09ad3c7627085189e370e1c08c8db89de310e47788da38666368a78cce1b1b36177278bc5a70b46108a25cc48f09713c560d589d09e2706ac4e94f118356276a787cd6913ad3c365eb89d29e173c1c48846bf8d7e146a784c12518293c1e0d589029e0b1b1c70d4f038d66238a780c1a516b13bfe14a86209dfb0e1c1684efb89460b9269dc0091a753be60ab84649ad301ec6b44ef180f23bc277bc43906c53bd629782e49de7025c5004ef1877e381a777c39b074135fe10e8d7e9ddb07bc0f981689dd7123c76c469d8d3a0b4a774c18d030e089a773c1e703c61e82772c29703b13b662728ed883ab009c0b14137826e07546324ed3869a3b4a771cc2100513b860d589cc9dbf073428d41898356273a0b2c18902c93b761e580e89db735f418c4ed9839a1462694c0191a513b5e0d981c515c50f7e1df80f907bd3b5618383130a193b4e2d285a700b20b92768c12501d12bf67688afd03662bb24bac333065e25d2768c1c5035e2d0a767c5a505c93b36193850706260fea6b4c3bd09ca35a2765c04719d13b260fa81f101d5347e1ea8d1e9d8f0c1c189850e9d8b1b1470c43b98b5a0ee275fc59104053af60fe801a8403165410040cf8b4e033c1134eaf8bea3752753c3270bfe044c62a46bf8d7e1b0a66ec33d19b9238647086c2851318ac1444d958ada36522decc390b7931b61938c6c9a6b01ec69a40e1877e03826e9cc131d5d18562258614991f0cec6474835842e20d21b6c31b1ba50ae615c836c9cfb00d473e44058676101272fc3451cbd387e1a58e1e899716242654e2d88a238b2676c12919d933ae07a8cea9caf0d4409b829f012904561948114846309d41184e538076395a57dc3251ca508d611a8afa88df13cc2374c218b4e30826fcc3271d4d37ae1e58109080104362ff810c9b730ef42064c3b987614ca651c3c5088a0ff262bc47f084d25ae339896a985700ec6154bbd85d6316a3dec2f50f792e5e1e48d70821b0f2c0868402972b041c124812701c92d1609483d1020e039a120c2410b6927ae36286a892d71b1470b45178a2e2d144f546a9866a37d228bc517014625aa331c34906310aa633186a905510f9e1f38318968b06a45a24b8d868e328a346cbbd0cde1a346bd45178a2e2e540d58b44971300c40bf8e7e96fb16242d84aff87020f9464d4a6385e611fc66348e1856e0ef419b869e8a2f315c28b8b7d11c2068419780470cca2fd435982d1070e2bfc5cb8db9171217745c68bd714c636045a24db98a2e2df447081a1065e36de33486c71be92bfe28b8b7d11c2068419786690d8e2bfc6fa8b8895ff13b428b8b7d008e1994359832315fe298c03f8dcd1b6d2bfe3598aff1b6f17745c64aff878a11141a7870691c33af44708b8d15fe1aec3378c578a2e36d45be4aff8a2e2df4471c0470bb9238662b8b89068a11045a288e1035e2bfa470c3c50a2e2df4023832311c623842428ce504d60e046a28cd31bbe199403f870714c5321e1798dd098af145c68d8b7c972336dc33a4abd86460bcc23c82c687bb0f741988df88a2f315c4f5851717122af40d084390646321c6208e5315fe11e45c881831abf0d8c69ccd9f1939321e28b8b89157a068421c837d190e2ef4337868d005e03546bd4c8798ae27ac0778ebe98af) (q (ReplayFast.packedGroup 6 0x2adc0be80af0186006a622ce0b034225947c98c449c2305fc7084f939f263efe04c89e29f7b073c6ec4f93836e2cf2622ca5d008231146ec4ecb8dc200547814e4b865e392a346c02f087203543464ec98af2122271dcc3b03ad38362998c3b197d382e6a480a713c531d635d866f0d0a31d2704c4531c190c3e18785069bff15e42b283849bfb012c6294d4f85e62e32121c2431d9535260d48b3c97032e046694d0385ba312e4218960988b072c59e4b25841a075a58ec1c31e512c4e41683a70eb92c1e2d6882c95f3311471e4ae98352294a54ec607081529062d6843b0c75270e7478cc3091e138419c85189293149c14f861c919306ec463c1c3163d21963768865100b18bc40248658c4e202a402c63510c91a56313862d10090a5e10c857d072d09ee10682ab052e09ea006c00d162637f4764467788b635f206ec11b01ba2fc46c243c39bd203fc33b432d808e238c121c6bb0cde334a015c52b02f6117a006c02b164a003458e8e190d862fd4196824313862ba4051894901323e84520424380562c940068b1d077a10cc70441a3977a0bac0298d95134d00360158b25001a2a741e1869504862904020811b1292068c464469580562c940068a9d08660cb41218a41023638ec046424380562c940068a9d08660cb404c89c301e23e3a0d1c0331a06312c381400d801a2be40928a40801b020470588c71a920f2c57c8a41069a0c6426f802b164a10cc4a483630d8e19a4362869518ca0724669800d1da2090c0d18ae895f300ac5928433118e25241b186c70cd23942463c8c71193028c4e148c79a9e29047058037079602040158b2508660d5c19688c9118e00cc1af8b2d0d8a2c1c33980531d862ef4175808507020e0c6ca80ef01fa360c2bf89a715f213c433185591bf1353e04b8dfe9a9325240158b2508660cb47c98b06965b10cc1ad8d9b191d198e2f98d4887bb10bc1de83dc80572ba401581ab165900ae331802b01422902015c663005602a44a4402b805619c45fa832d0082353a6f3c4f1061e014c7618fb906de0b7a331cb13005619cc362832d06b903861e880810cc500ae0158b1d01c237a44e140e181c2028c0178948805703840158e0b0066270c088808881c3038458e8de713863bd60888c2a9bcf038458e808501de382c07e8c550bfe2be2070c0e11bce270a070c0e118c7043c61540e198c6028c4a4809914822be454e8041065a02bc5748e7b17e20382631c3d10252041463180e68d1b0dfc3464ec9814e270a713cdad1bbd37be00a805d15e60b1a6c5c1291829353e73d8ae8994f0f341e78313069e184c2a08e270a1614cc2f78d8a965f329c7db45118bea389a196cec91386382c2888a41066a2c4c19f8b2506822cbc6a7832d08920dac2a18dee9d9314445208335014e2c4a6cec4471c19353e2888a4106762c1c19a82e71625269e5de8cf91d8514464d38b2d013214424f0c41b1de9269e0508b13134e02644e149a780fe382c1988333164a2cbc7648b8516391e0e1998df48f03042c6a74461864e36720bbc17708c212a23bfc5891ae9133e2678c128efb12143de42638f2e1e4c316878c84b7098c3c0877d04b61dfa3c0c26704be1e0a136c26d0f011e164f080f5134d09b612f826d0f093eee27784649e7f088479f4fb99ae22ef2624c3c51a0e31243534fb7864237326accc010d9b1b341b14419806a356403944158832105418c4fb5890a00f40b340f981f202127d7c377019a02d27d6c5890b6922e602c834d05c1021e10b820b1172021c23d819a9f53043c6a84f9787a207c40fa8fb4810f07cc0f78d51010e05aa764c4ed1b993a962ff8f309d03061474048b983e607bc45c4d818d9a360274ccdcb0d9a296274ac33518d3010474a48b98072058a459c1a911a922c603f81f303ea3a6243ec1091d9121d627683271b9901460288875116222cc41b887c916721d40518fa49163072c46b487580a23eb4458808b06ae02ac45988750116085c10c8c6900be3c0c45c8ec111a922e60d288b390ea010419a835711663a5445e4899842e082c0cd889890eb21d41ab88b3034a21ca459c08b1f3202aa458cfad116222cc0518ea5110d22c67d68ea5042e0854105821901463eba028cfad00a222e4458886b01463a9444048b39a4e01c444c48b19f2e22047cc88b1034a22ca7cbc06106ae020c0554f0386463eda028cfad1f520144752cf971f5522660f981ef090a05a2028cfb903e607d403f802900b200fc02885690afa02644338891110e31046938ea5070a334c5eb86651e0622627dcc217042a082c10c80991f5d369e0578da69f533ea446581bb1f713ea67d680511f513ee604c88a09f53085c10581f303de3ea27dbc47905d20b1a1f1c43d07c53ed609480ec9f670d5c0554fad80763eb401e88871f63085c10a820b04323ebe0d2888e9f5b00f47d5c1bb035222f27d4c16b02c611fc0cd405180fe01427d3c1ab111d3e9645081a911ad3e8e19184790a0d3e860208e7a9f3f00f47cb4ccd88f633327cec02f1cff061473f4f9b8396388a3f8c26904ba1fc27ccc03b1f2d31a603e803b18d13e5e0f981ef090a05aa7cac18319393e4e1ad8d9b11c53df619182e91ef93e461938d4c9f1f00cc6284cf783e607d467b4e3b97ea1b0c71d405180a23dda764c3cb1d913e3613c801a9e7b) (ReplayFast.packedGroup 6 0x82c0f9821903de058c268857702d5058e10b8215041607cc10c81ef02c615de01c8fa7114115c610b820b03363f4a177c15d033e00d47aa81910ae223e40d581c305de22722b8c19f09f2014445988ef014a22720cfc571033e3e7c7d54571833e07c604181c31f49067e2578217042a082c10c8879033e07c444782ef842e082c45e8fd30146066a0f8c1ab042e082c47888cb11423f4c052819a833f21e47d8819f117a22340528086833f12bc43c8fb10a8615c443988a7033e0bbc04f889111020ce4247804b19d2330c76c419f895e21e47d8854310e6229c0e688870a9e22a410585690b6608542bb861d042e07640f881ef0336219c00d81850a0a067c3d286270f4d21ce257820b0ad2153c2d982150a86085c0ec80a50336021c46688cf10e607342d687a49f6313e402888951f32230243ccfd509f2014443c80a71f613f560de88d7834a235a7e9c1f303de00f40b14fd186a211140988c849f9f0d3402c8e4f098e0b927e6c02d17f53f2e038819a90f30694469487396f2085c10a820b043221e40c088729ab712046ad4fc9909e189c4284fc79e26284a7e2c85d1bf13f0e7dc81bb03522b92607cb17181e280a2b7c56f0709055601a81549f7f06f43d94f019e022c52568c1bd03562b92357c6af15a123264648a0b037a26fa3d9c1ab136d1ea618a8028833f1ecc0cf87a8830f0f2c1e380b482ab061c0aa4fb9937e3e4e0d289d09f0710ec2168a169ed311ec26b47798ef21e2a7afc08d034e275a793c32b0a0d3bee1828f82956b03f452d4785860a0c1c212471b80ba0d2c77d439f8e361c841cf871c82ab05540b346998d321e1407f8ab48f0b1a643c2485d86123d7a42dc30505c11f6617182df0696306a327c5a10b46193a3c8c47b09b91e263c987910ef51de63bc84b50f111a6607e80f30d310a463ec885d10b5093e148824e9e4b00bc1bf8f269ddb16b43e04e4d8dfe366c71e4e4b89ea0c6266bc04719ad358e0c18d629c2f0ca46d68f6915f5381e59680c299fb012c67e8ce89a0f0cec71e8cb3070e0c4c6834dbd9e8e1992622c04b067631120c9c5b11826161428340ed832630841ca837501d9368e2e6861a9afb0e2c21a83b09af7150c6e74c0980fe0d4c6044b4188a217cc1ff49ad8be63e8a42cc3091b791f6e3ed8b4112891f6e0c0817f12fd0cde0e889c286070cdc181415b82b615e42b9846313591f6642c87d909621f6a42cc4b7096a216216dcc2100520b6c068839a96df145c56c824516dd358e08d8e309ab736246ad45018a020c626a4c4ed069e34ca69fc0ef185534d61918ec29a4b381c6d14cfd9b36385a664c6730e052fc669f8bf1190519de05783bf005e19da65ac0471c95279e64c8fb6888311042f0c34506d502f605780f30179177e33a86690d12279a255c2d509560884623455d8bbe15742f0494983de08cc11346498c92252229dc53b0155219631787dc900b1ca40f0872c8ddb219437688051019068e01b81a298ff0adc0238cfc986b04446a84bfd80b23c825c9c03117f92e2e1918fb8970f00dc175805300e5259e4b38b7982fe2d060c2800c92cf259c0c0893e95ff06fc66448658c0e219234ac62f0d29198e1938662913300f444c470380661c0a55dc2b71a692596239896494c304cc79240cd819a358a478c05111e10fbe1f78afe8e033d14380460d867a1832207c33d081d279e0178d7a83ff3bb40ff4969862635f235fc5cd06310236692808d014e068233bc37f06c2359c7934361887232d216bc03708fe0644164801b186a17c2046c2d7170e0234061833106c225a433b86bf14c119de33b809913cd2376077868c86c3028c33b89e6811b023446e896900a60d2417582df071e0b5c5c38abb064a0d8255dcec3177a237e2c9838491bb0b5c5c3867713ce026453086e5805e10e406a8e4c8d7f2e2c6fa467785ae3e4a1b0cb8513cd0b5e16b8d4912d10b5e16b808d1682030c1a483c5088a0d84530807f02623c846ef84250392137c303852d17260ccc35f8dca86c302345a080c3088a0f1406a802f06920c8419a8c971a0a199c3328669023219cc5fa86c70cee279c3818c9106c22aec07785171dba100430a86e48cef31fc52c8b9285af02345a080c3088a0f141a4832111be237400f8015003a00fc02c80531b16377c530896915760cd401780d519a6341433381190ce6108438182d7071e279c16381110ced2d066928331014602644b48a6100822d047e0408d96f20cbc66489e71f7e2e1c051809912d22984023808d1f831994669408d814625a40238bf50d66300404688e31726046463f80c29f7f2de466489e7065e10e41ad86c70cd23efc530804b19a6028c4b44fbf96f20cbc21c835b0d8e19a466489e7012e36d44b44f93970a2e1a705cc5f0845376e023832f19a619a46ed4d498146349666489e699eb10cc0614cb38096184c1a78c458a7214cc0e4848b1a492e2e02083350d862d065fa8e7b16812cb619a8b2c967b06a44a74af786be0df465949e385d6014c0c8847f0be22ef473a830519e9030e0618d4913c5030e05180c294bb0bdc63e4069806201a2061c0c314ba35247df4ab780763c0a4b2c157093a3eea061c965005e382c0d0833512ca010459e8e7b0cfe19a433e8687011602ac6228b8b034a2bdc2428c411aa20df4077810500ce)))) (q (q (ReplayFast.packedGroup 6 0x8c06b8037003e316c1628d3907060dcc1e28ddf016a31cc22d81091461007e183801f02661e14210829b1f5e050c6f1401f864631dc18381f5003e036401b80a917e635bc0a1813d029210840668faf06ee0b84251849b1bc612842aa85d1184a18742c682c90f86163c32c458d8fc2163432c4d6f827a1e1269cc03718b60b142c983730709036e10c820b01b5340604083cb1f21180e2b38602825b04b46234361877e03d41b04ce786fe035421c83b2997b041c0948de2915313b41a388a88bb710f42ed4203841e080c73e4c6d868e30065618c1d0a651936326823a83e301440f84b97837e145a56cc14307412b5660d8af302d1234e17b88d28fc3161c67085b68cc30ba468046438672339a2ccc59b0b321f822aec64303b912a617b82eb095107ae2ae866103d52b4e6aa82e4959f162411d405780ae0252562cdf118312b0e299817b0a712b0619184850a152ab6276853f0a652a5e52c81cf068235ba54ac93b163a28d64eb81a5138924ee58e8fbe926b00dc665493389da0c9c1a98e131926302224bc3c91bc2100a0fbc84d109e18d440140f183ee03c424b81a9125522b62288eaa8d3f198c2a5869e90e3053c2db809d027121be0a68400892f125c07881a903862aaa42ac3211d860e041c18bbd00a60bac01b830d062a0f245138cf71b2a15fa3b0c5230ca51d666098b7d1c8d1aae190803705ee39b4162846d08fa0e0464985fd08011a7e2358c6c892f03c407e869f01de03c424b8d391a9617fc3558ec71eb2142433184ed0ab11aae24281bb03522a5234fc1a91541125e0fb80f101fe125c0548930892f070c24b453b97ea138434f800f1801125e054849701e2113c0fb80ef10de3d9449a8871126e17fc7538f4d1e6224cc186831506260f2429d854f0a8624ec5be861b127210d442a453b863a373c6908506892f0c740fb80f101de02a44378f6510e224dc2ff854d1e9a0c4c2358506876b16b46be42559d8e10020fbc49701e203f407781f70d5614ec12a8a97034a2a8212ac0d500c200cc64b866b0d9e095458e82e7089e0c741a1836b010e289c2ff8ea7190e153c7a68f3103320f1c1e4837d1ae20b1c00a82df070e15ec1da83b30e9a1d643b08633096e2b6212ac0d50066325c18e844f00c222b42ff8ea7146a3d34798830d078e0f241c18c8706d60e542a785b10eaa052411a827f04aa087465e4a35889e17fc7a68f3106260af47ac453b81aa00cc29d84851a4e0b9c64b8665146a17fc7638f4c946b2ac41968f47018514ee29d808d036e2a8229dc08b00c2020c556831d06860b9c29d8087144e00f4227834305ce342c7c08a35070211d418a85fd1e992ab602088ad19a528d6672803d063a3e041b58ccb08ea021c1c08a310b4e089410985a101b61d52518cc931db5289e2d385a505b922be5cb8ec6915b19940e18ac3065a2b52355c08b0d550ede2d68435076d07de24b80f101fa03bc0fb8ac1115a22bc19680a1144e3a9c51748af955a028451848ad863a113c03084af030a028451388af115a3a9c2ff8a2f1e9a0cb418983c7079228a47378d7105ce066428387b90a9e10d451a4ac183ee03c405081c3146507de0fb80f103522a92556c44f038602845198a290d5f15341a182ed1b9d125e0fb80f101fe020c562849701aa01840508a2d00821abc5678185193a19945fa8c0115a60d1c2a184ed1a7a2b041738dcf1a4e052c0cc874c8d5f298c0dd8a9a83ef07dc69c449783861aba010c321078e0f2467082c307060c341898c93092e119401082e083ef03c473281f703522ab20fbc1bb01aa00cc6e586c50d8e070c0d486870cd2334c035800b008e05f40c281f715ae2b0c7c48a9e83ef2a54620848506fa07dc00d4c9999260e0464c8dde9ccb03c407e81bb038606a454a8aab154238862768d9b890a3d6269cc0f101fe06a45534ce98bfe3f12661cd891a91277e1de85d913bd32960bf8031111d16fe10d820d033502261948088883b1074732451d8c12337428e83010916102c1c382e28b030c6c161455f89da0c7c2a1819288af16042df84570abd30be1e28eb6980b0f4407348f9885e37b246bc6070a7123566d68d1488370dd420d83d691a700dc1908705182a0b141b98ce0919f0e3c17248cd91ba3542465c2e71a4d23063f38eb3106122f618f8c04916716b43ee44a380ba128c17048a98a8614e2453c43911430d8c0c28d38913b163c448c37107091036197838b08661032447c0411c1e19ec600487985ee3e121fcc0fd1f1d0fce1f983eb07f232921f7c38307dd21ce685801505bd1e9637b8cdc8d930c6c17982c68d133ce42bf43e787ea0f9a33ac6411ba908ee11d85b28b170a5465f42418b12090213cc279185d08de2c58237040903460688e208b6b0dbc6c945779b4630e428645159aa20ca42428c411b5a0fe428742fd87160c0417e84330aee1b8c20585151c3615f66cd82ce8aef1b2470d4571877e380a2b4c02d01f219d43448441815e3c92177c04118a507ce2be8569070907be30985b4833f0c7422041638b6e0a42043c19f02c613e40288087034a23542a688d2810f058c27c8051010e067c006854d1181058e0438163037a06ac45e4163810e235c465408785de058c27c808700a207bc2a681f1912a06a446941ef833e22cc44e416383e20bbc2b88217042a) (q (ReplayFast.packedGroup 6 0x54c4e3809d1efe2402096c12d037600346b78b1c83eb0184190800d1ce6070c521412d825a054c0fa899b001a279c5048a9d14222f5c04e83871572243a54ec15307162ae42a249e782a60cbc21c835b0d8e19a45c98545813a243a0fac2cd02a6151403f809d03ea0c844f38ce1153a34245eb8fd1078a1bc422285311e4201546238c23073134260a98b891219338627c805108d52a760a98a9d164f06f448849e7865e240437f8f050d8627043598efd17ad07d62a2809d13ce35bc0de81f4953b0e2c55c49e782a60cbc4df843906b61b1c334809d1f6115160a9898d0a8a268421f89e706c515160a98a9d132e0c844c682cd0a8a11445938999078a08cc353813b07f92c9e0a9838b08662ae447e82f710352ae61978b931a120b4254ec153131a0cbc21c835b13cf1b1c3348b9311fa352c0de899c89c70e1c54e41f582a62e24488412d825a382c096800d02a606944ea412d83ea2ae427183211a9600dc17b8e6d058a070c5968051059a185c1a783c5070204b230bc1bb164d04b62228c7319c2185c3b1812d083d138e55c81f500c2012c0a983211a9600dc17b8e6d058a11f41c08e8d00a2229478c89e709c53a365968e2893cf356c4f34e299d1a0f141a784451c513a360d58b1382a6274a0fac1f51626382e0dd800c96272c4c55c8d4b02a62322589cb8503eb2ae40a98b13141226fc6a581f514152c4e55c815316263f4c35486c317ea1ba465cc1531a96275a589c1ab02a606f44db464b865e0d7436186b3087238f4202848b009637640e481ab02a60bdc4ed85450a6a206c325814b16252ae61ab815315652aa66c584450252378c0668e0a954f32e45c94aa1877a10bc7468e1894bb3ef44c4415382a628b60828c2a8cb7196c7e041539dea054a512c039011124c6285850f0bea156248bc09d1499054e05181530356245c6ed895482a7245c0a98931154e026474a8a2c82a70c9448b8079144a02bc52e8981008e00bc0a98b1f18c602340798f9d17b211fc1358cd301aa0df46564a5d922e3e6c01d8db70132069c52d4a2580762d846db8a2501322932512c955167606e45728d2706ae0b3417c8d6f1d322d8a48bca250dfe1b0c5fa8f9d1fbe028c04c89170dd224aa512ca251fbe3b746318aa114ba2ae455481b515ad2a861978aa11e6e0d740da86c71d4624b279bc9371e6e0232550caa112563cde080868c9dbb354407780a301323b7434689169b6f043c6784a2581463f7c79b8db7013228926dbc099065e36dc48b45958b2a2bea7efc32f1e953cde05189eb1dbb3b74372892a93d73cdc4f54f4b9e960d722cec04b0b391a7e2f9864f0d3d3f764928b8314853f6e0de81b901193f6603887d09faf3afc2c6860491c3238470c458d869e16327eac3cf06311f8e0f087e29fa71aa43618bf50dd22752646cd33191a3e8a7dfc1ab131d336e37489d889c728445098d4b1219102650f8fbf122500460e684e30812336a002c00500213e9e7d38d2688d70d4c276853f1c2611aa7e2c91111fa01fc43a4fbf9a96286a7d8cdb512013e9e04b82f89a2713b468949ad8a9626b2739ce7312311a860d289d689d313a43504fa5869e37847ccc34f1c26301e60383189eb715642844f57834a240a6cbc0791b2d235615e88d48c87012c0e884e50c8511ae29f8327181211ac6e0459d8b3a34627a7c38308fa2bea7a6cf410dd13b7676e86e89e971b1479bc6d706c13b765fa8edb8d861aa275fc4ed0a8232ca700c4e31c013ade2d28f4a852b0a543238dd49d570f1c1c08e609b770f146dd4ea38cd236d265ac43901aa32d26dbcdb7172539f62b383d6855308b41544cfb9a4e35bc17c43e38dae0f8a65fc1670036055c2cb857e99770cb44844c5f98be195a102c5970409316e67d8c5a952f02041ea8d8285f7164c65d40c59bda0bec70140bf89c22a5a001c0c5000602fa35fc38107f9187e65f86bf0c3d07ee19781fa9cdf10b41c5840a929b261c0c0894c8ec31d8432c4def86860c6c17382df1bde0b72732ccf9058d396607380f09c970ac432c4e29865e1c1c7144df1823634126c0cd810d51379e0d28b54856b084c10f82b48d4b084c75f428595fa271c0d689d8848f0a1435282468eaf023440b87569b6716842d186509a73073c0e68a4a8b830844110819a848f1704142825d048d31761898c5c985f086469c48ad822622b2221c443185d14567cc85149b2b0cac28747d980a61f6233bc0f50ced35ee23f8e589af30d1c6bd4cc1863a33026b7c3231b6519362c2864c926b0bd449a441d86ea1072251c34b0945356e03e8a9499670cec65943098612379a653c307194d34e61088f4e9893064479b4969861225a216bc2f705ad08ce2218c48840b08cc10242a185263d5a0eec2a103b931fe09f80948f93083c3e44c77834e276a637c5a5043e088c2d18c6e984b06ec5224a3183522d720a9c15302fe31fa469ce230396276a3f0c185111d17461a8807f0b1b0f3c725455d8646356a1d9c0531eb50a6e0e889d083eb06c44e8413d9af20eca06cc037060e0f3462d88df058901b64d580f513f5007e0a581f501ae036401b801f060a0d241a78c5b058a34e4066838306e6028c05a810902523b7462a8f17084617446128ea30536234c30e8cef1ae211642ae8c2f00da3d9c00681b9011a070c4f2401f83ea) (ReplayFast.packedGroup 6 0x3efa169cd7713390046008815305a615140a9832f0dfe1b0c35982d1070e2f5c4f342d39b920274169401182a600440258dc7143210260d589d4802300440a983899f7e2672008c153065e0adc04e82d31b92286450486ff1de21b1436586c313621bdc359812505a20e1c4ea801114220d440fd42d382a63c2a004c15300120b4c1c4899e873b0e04620438982a62042169c00907120e741698153000613e40288ce51882352c1c08d3b10d2351402589ad087e35621cec00907120e7420480471f79102601789e4873b352c27c8153121634ec6c08902871300241c48153071b3a7c4cd438982a60cbc2478d771b961b2c37b8ed9131d0bf600c8e448013376c00442a789e23f520fdc4e5039a2aec28d83bb0c0e10a201fc4ef1df1002601f809d001107d62728ede801300240a9891303ea3a8c48641f582a6000c48781fb059a1214203838b08660bf41b181f50d961e9448a41fb839a240a0fac4510a9607d475d8840801302740048153065e0adc1668913121624341a881311b961b1436586d70dee240c27281cd1576365c28d83bb11fe181c2148d0f019a112c5a28c0506fe24542ed8904801313e40a9800903f6308c20441fb82a6352c504403f807e07ec04e8153065e244c486848f17ae372c1c3857c83f702740a98f73122500fe0fd809d02a60cbc489890d091e372c6e386cb007e1bdc79081c90a32139448141fb813a00260a9839d1225000e001815303f600241538f9d12010b4e03081531f650a9e0a9800903f602744c68f9b136d0a361ba839482db1d3c038875c8013000c6d08008809f16bc2d5816c801312e40048aa90646000c27f832f08720d6c36186b3080a12442458e3d07120e342cf838717ea2fdc0e48d85051a046436586d30cbe1b140fd8153056e06047cd804f1aa63afc5918607134a222c4ed8d970b5a12fc31e863b08ae0a9c351404f9f362cb40fd8b12801312e4554882909fe0cbc0fd81530646002404e8d53009b3d2c4c5400995520c8c00181810a2620a427f832f08720d6c36386c10d861af435986cb0cbe1a5c27c81fb02a6027443f888313320ef41c58f19081a0b3c2058009009e0134245848d0c0e0a3c47082d3039214d42a089a10b5a12fc6be84670c9d12e600184ff065e10e41ad86c30d662fd40fd81531a1213ac414800309fe0cbc21c835b0d96197c1ec8aa903f612bc0a982cd0646170c4cf8999091e060425c84bd08ce16b472089a108961f3c6ff84a48b87027441444eb905213fc0fd815318462cb454e42d38b8607a40d284eb0e16197415382d290532aa400184ff0872054c0fd8323059a0d5c25782f910d20f6427c8051033206043dc87bf015620a42a08c09122a11546c485ad05862df43e0482983f6000c257815306ae244c2ac8c2308962432408cf9b13b11f3e40c80710f9d13fe55481fb000612bc0a98357059a314448582f909fe20444898829121a21d475f8017122a1d642d6873c90532cb427f481183f6000c0a9848f0c86240a27fcc51059a0d5c00184af05f207ec0a98aa912160c9c43484f900a223f427f8c091f8a0f241e3890d072a10cc1c5881107ca35c416144ff80fe31441668357000612bc17c81fb02a62aa4485832710d213e40288913091e3dcc4868351078a34cc2778dad094a0b0c27f882898a32aa462881fb02a634bc7c94c43864e17cc6898451188534be0258f1903f6054c0d289d31d4e06e44e54d099d1e336a67ec1a513b1310e2408471057a399a206c433081a310c1b14c51813a314265ac1a513a531460fd8153172706944c74b23869e10a4189853c95f3176469746a78d4e36ec08c838715f23612554c1fb02a61a860de86a083f707ec0168e7f000528de75381091551193e1be8e4083f72e1451b864f1f362cb40018cfd009606ec37f8e2303f61b2c0e4848b0da62e4c5908b1b09da3afc1a78b230a7a10fc2d6860703c618f25c9c0030dfe1b0c5fa8d85023239341c38b2d19fa06ec5768cd91725193e51b8f9b0c9d2e4e0dd8ae6946f06a40dd8a37013a24f2327c1bb03862baa286c3230be6114476a864f1b5e14325c4c1a912792ae62a08e5a93cf3c1450845db81de176a4f2c153196a265a3d9c3cb05320fc400c82ca873b242c70c83bd0d8a2aec48140b7879622b2032c013016e019212ec0f118a1091e3d989c483eb152c7b0412d84ba091a001c00303760034001812d073a372c36186c717ea19a40d48c4d038627946da893d013a07d24f2c1a91bb624f46a58b85163d0e760d48aec80072e244f3812d02a62e4c0de8e7314322ae44878d0902a60cbc0258c4d165a356433e867f142210fc34386b5078a3a9c50e8e3d073a279433183a503f203bc0014ab982a6011c55c8ca51e320e1c4cd8bd7142139ce0a98e731d3e34ec04e8e8c9d473a9c48181a712093a360a98f56935b24444d689149ce7054c0238ab9194a069478c83871e1a263a670c15312052e4e0a981bd0812287c55c838b142a3a9c0dc89e89713279c0968153172628340a98b891b96242c3618bf5189a02744cb4b9382a60cbc21c835b0d861b1c5fa8669172606f42048c4d034a3384684890e99c3338469d4c2385fa308a69dc8fd1a962672684c09d1335338604e890298470cbc21c835b0d860adc69d8f18953b02744cf49e7825a054c4e38e9f131a))) (q (q (ReplayFast.packedGroup 6 0x136425880a7133913664ca8c630011127e0508061000602641a9807f007a225c5008895139e1214620832309da343469981a70a1e0dc40d08de103fe15fc2e085bf02ae119424f894902d512f610d8c1d1875124600182cd092212f426c84b1124913663be80a5133912f64ca891f14ee00246158d27090a13b40388f8d1b291246248809b013e2444258c4851179124624889091f4e25ea248cef308af00f4620832309da343422b40eb9236069c48e4065931e069c4c840099496069c0d040038012070c00180eb08fe0192075c00901d600b473f827900061214032c00901d600b40238003007a01d419782b70df619e41ae817d0d8a1b1c0b3866902a201921d8c4ed158103ae1d884d90962124402580eb14ba1bfc004803306ae0b3400180eb19be121469386c50d8619cc5fa80851b0a12f40788119182a0b3c26a8d2889b30ec437f84910d862fd425880eb0012000c37484bd1c422562258c6ff0d8a19cc07580091bd212c2248cc4f09210b3e24282ce89230ec400480eb097a03ac0048f2f09220144075800900060b342428d2706ae37a407884b119ca337c1ce82cf1ef213546948f0910d912f60df8b3c896306a44aa44919ac20022075c0eb0763070c004415382260aac0a740eb82a603ac0048dcb03521b0c5fa8c4d076109e60d48b6a82a7054c00480031a96310424280eb0a2601441ab8dcb03521b0c5fa8d31189a36b404e88b482a7054c00480ff01d6002474f81a9122d054e0048033010a19cc3628dcb01d70144075849102a63e6c5b8415384f2124402880eb0962000c672805100123e6c72688d9070e03c4596815316cd12c613c805101d6002425884b983522d82258c0ff00110b5e23f8191192a0b5a248c05101d600240d483b1813a294a075c0eb0762124425882791d3a002437480fd168512c6001839d19ca12147bc8f9b11b5124607583b100123e6c5c28b6287630ec4248800904f203f437f86c317ea1acc6c28e3d02320e1c66c8e0689230ec40018c41183213b4001832318821214287858f0c0a150456043b189da000c24280351eb2343437f86c317ea361408c8003188200241c2837106e609e40778e5881d7000c00480eb090a31046a5832307620f041ce8ce5090a3de404e88ba87630df427680111eb202741d843e3887e0fe21d8c0090dfe1b1c360827901fa145c52f80f10b5a354c6be80c284f3395400440eb81d6002404e8b85150503ae075809d04f200245c28ab484f3000c242832301d609e42eb84ed18820df456080090a821bfc36283b107c62e5a13cc4ed0a1d03ae00480031a4e13b462080351a1a0cbc1c2837100e213b419184850a1e17ac55c83571f6a006c01282791a9203ac5da848d81e23e3a22bc38506e230221e0c1bf03522d0a1d8c1bf03522cea169c1ab13b10b3e2ff8508821b0c9c0864153878a0c840408d57165e3982060c07b078213a2008c3270a82344a004c15301822cb40088e29001108ce672803d1c8e3be46d4415380220304025800902a601441198f1914260d3c1e284450d4e1c1c1678a20846703041198010859f1b0c63d4233809600240a98f1904661b0c63d82cf11563afc44d42cf8006349c004815311a6150462142338012054c5fa86b31b0a1ba471e8119070e33644e940c19bb612e406041fb887e1d0a060c0110006339400482cd02a60d5c02881fb00c203041ce8cdf08de0ec2060c153018226720fdc01100120b34001815306ae12f4169848d090a310411982cf086602744cd83630d861b1c35986c103f50ec6276853f1f4617a42bf8933110908ce22b88751d4e111451b809d14c208cc4c8898b17da1244122843f0e5d0b3e04e899883f70df419782cd080e0e2c2198ebb059e0ec425885ad107e114424840119bb613ac00881fb02a606ac4e8832f06ba1b0c359840509161b2c369804b1bb206ac001847f001210e4670819105ee192c26c85d90b52078c31f44eb802207ec0a984eb1216352c50544eb82a61aa43618bf50dd232e448144bd88de014469d82d300fe0d4c04e84ed0a7e31044348c8c83f707ec166800306ae018417c8d27097a054c7ce8408897b054c7ce8a1883f7054c00881fb001212f4025815300120cbc0d5835d1bb21b2c36181c90da62fd43598d851c7a101408c8387091613ac21c8b2d13a62c8c303861315f2276a25ec1531f3612f44eb44eb82a63f4a25ec32302a60cbc7cd8e4d0716274c6a98f4b1349123617c8d27122100460a98011091a12e60a98f07013a3efa246c1530006002416986ff19621232169c2d3133912362768323090a31041be8d8d0919124604e89a0891b0c8c139843907b60eec1df8c091316354c4cc4273885e09ca22bc09d131d1036017867f0cd21b9a0fdcf9b13a100464cb809d121500260a98009065e0d743618bf50022054c197835d0d8e19a404e8db51225004666d899e8013004400481fb081a372c3618bf502a631347df440d82a626740258fbd133907ee0fd80031f0a0bdc6e58cd70182054c78340c182a60cbc4888047065a334c50980c10cc907ee04e815303f63dfc783438d820e092c07441fb82a6282c0fd82d3813a24420fdc153065e1bfc36286cb0d861bdc35982d1070e0b4c1a8813103f6275a169c153056e3c3c50940118012054c008838d0022054c1698dc70096) (ReplayFast.packedGroup 6 0xf4433b89b0853b1a5414e86791c31138e27182e48d470e1c205429d88721a0c03f84ed0ae20d2c1268695030612bc0cc8d3306463b4c02c84f900a232d46618bfd03720694285829d0a1e272c29289db0bf60b942d685b108261f4a34ac24d1ead1a0e12680aa8cf31b1c3348f9481f703ec60b4571812e15c2327c3351bea367c708424d813a09322b8c1bb0ae116a62d48af1034e2b822d4c1b9034a2cda126c0a30499056e0ad83d706ea1c6a0d6c1a11dae26f40d689ce849b0c8c6a5864f0b520bac029834b1d8631c442a84950946289c68083811f22192c7538a61049a075c5c5820b010e065c402424d8bd213b46eb85230baa09345f687630de519760dd81bf15e1193e19185a905d6014c7618bbd092a12046ba464b983e2e1c0cb8211072d16a62d480970bb706ec0d48ae08b53025c2cec9bb0ae306944e6446f86620cd453444158d8a1b5c1394101877a04046fd426984d220ba14ec4ed069e329c18c410d864e0f2c6044097853a04346a88caf0222025a086c10d082a000c2b883b5939e069c75381a0821b1054001810d13f90a6607d89aa821b10540018cbb082a15c40018895053a13b404e899508de26ac1e581090cc60a642ce81a1076a04322cec4150006176a237c003015e1674079864a853b15c420a8003064e11bc2d483cb1aa6302451d829d0cb916a623784150006193c2d48679013228ea33cc64f082a11bc2d484ed064e01f46e680990cbb000c48f8a73008e2a9a2eec6bb0cde01a22d4c003056e26544de8909112a26ac023803108d601e44ff86e70cce369c4e7446f864e1054001846f1aa6177432e8f4d00060cb44a9446f89da0c9c20a85a900fa3734001846f0cbb379c588446f821611ba327c4150bbb028c2d4c003096111be0018a99034a2a921dac37d0096000c2ee86b70d761b3c34286e916ae0ed45ae42998796057419384ed0a7e11bc23d85070b523d642fc85e91ea20a6220ac4150ae2000c27681bf0c97366c0d0410b8096042a322cea70a2118ee53a85ad14f518d66e9873c81a303441cd45a98b4a089410f85a1118631247b4413382661bba2cfc58d1f3115c66b78096821f043c0d044f188622812254c32b0a15103605780d51e4a32ac035429d813a028c4ca41719a663e8c44e8c4082173d0468c40a5864613b4686850b0a1e15042784097814a025c00180dd88ee042a052c0030b3e025e27c8003012e12a40b880a5059a349c05182f8814b00340d28b56812f0a7401d80dd012e000c05180a500960cec0018ae31286103473d4477807636da14ec097053a0c8c00181a907860dfc5aa8ebf1aa62d74552843b0ae1037604b847709da00f468684851b2a354403e83230006318c08281a11fae069c0018aa501ba2d5223bc09700060a7423b8511837e068223bc097053a121419184ed0006144428785d718820df40d48b5d087603fc23b8de88217042c0d0459f812e0a740d48b528a6f16b441680710fb912a600181a916ad025e25484f9082a025a254c4f9012e12a400184bb8352292a254c2cd1a4e027417c4415800610160dd81a915c50de60f484bf054618d431c869510ad056e1eb815b06f200a20b8c4a9012e0a740b8890f0a860d1c276804b1a7a199403483b1001905c614e854309da0d1c18f8c451a7a181c332870f082a141c25d8ebf0c823114303808b0b3e1014245853702e20a422cfc33b0d6e1aec37186850dd227444e983bd1cdd12ee2eb8543076218ec52089151706272220ac29d0a860d1c2768d3d0dd6311404582cd090a06642cf84151d7e12ec2298d7889771204233854309da0d1c18f82bd06ca19142d485b70976083c24585c28c8b1da4392839506ea0c6220ac543068e13b425e84150abe191220ac31f068e13b46bc8723082919162a184ed068e384c18f82bd05820d94392861f09da330c41a831882e305c42e1463d805e383a31dc9bf1706242a2cfcb7903022402254c4a9012d105620a861e8a7b19146ea44a981520a7614e800313fe24240c2802f0b3d0a7600189ff000618f400184b100060c8c2888a0509da00dc68689fb00960cec0458d27090a31042878155070a37fc4e785d706e20dbc254843b0b5a39ec341867f0da61ad431d8c8f0c0e27f41a78429053a14f22cfce0f0b3e199231ec1a10bb7069c4e745c39c7614da2cfcbf50dd2273a2becde11cfa18122a2c0811ae60c6227fcb7909fe25e228ccafb113a3c9a27fcb790302250a278cde10c0912460d381b915c5042e0d38b528137082c10b819b1ea9025e0018491012e018404d84f1133a2a3c5408a431fba30ac7ed866702161a1c2208a3289e313c401d80a7147602960dc8db70341026e052800309fe026c78044ff952a029600182cd013213b4191835300fe12c42a188bd1c26375c63684bd014a06e40d289cb111a330c75740a5910e26dc66181a71d5e26e204bc49100060b3404b84ff133a24940528a7689ff000c166832309da13c403e84eb068e150c45e80a51a66384c6eb8c6d097a24644358d891d5e06e448e409789fe2a5404b809b12f513fe27f80970136136227fc4ed06460d4c03f84b10a8622f404f8dd718da120423884bd1202219c7d281b91d5e2412278cb93131913ae51d81a5149513a67ab890089b3250c0d28952896326f424fc1a5139d12460018491093e)) (q (ReplayFast.packedGroup 6 0x1a9411945298086143c2be8fb5004a31042dd801b0b2213b422a8bb5070a0dc469985291dce1f8c3da42fd80a2239214cc2fd05310996405878704ca1ff22ccc0f101eb27bc07a89a88a1f16ec27683230a1d14f629e89dd03522cda29ec1a7037e27321c8c893035223420f8c0a505f207c214cc0e50d3107c66938042814b010c27c80a5195e16640f8834b09322ab42e2853f09da30ec709847b12ca0a64617861302ca135c69585851c92233c2bf42998a7e0d2c276849918762ab4709847b191625946ea853d0cea191c78f8299031e05941c88ad28b33029429f8e63008514e60a2886e883701f403f89db03962682052c53901490a86150841a814b16ec02180a509da166419389650696142c28780871a3a01fc3154599843e0d2c27682231da6075c70e43798c1e0de40d48b5508622d4a23bc34b00a612442518bf300e503ee7e4884c814b010c6888043014a259427680fb0b760c8c285850f010e17ec2f5865108ee0e3c1e6871b19c6066c2cc465189da010c28785eb0bf6142c0438965042615fc1e6865088ef11dc2bf465784723af21ebcc2d0ed6006a07dc32301f6010c05284ed0b76143c2f583d70ca313b46718c090c5701f405540fb808602944b284ed0102353423b83d307aa226468f848301f50f5e1eb83711881183e21e843716be06a4503451990a2213c3158802814b010c242851900fa010c01c834b0149174e0d38aaf12ba2d7433b8b648b77121402145a999ea06820eac01903a9146602184850a31098612c87fd0fe6098440540cf8946033a2ccc017004a059a2bec3b10085146628c85399a22010a299c3d10851149e09380ce8a33010c055834b00fe00f405245058e7e1d1c1d6871689e3145c5cb8c768923169c767447786963b4c637441b9586075c29c43bb86de0b9212cc7f10ff609643ff42998cb2183c68b40f7834203dc14c89fa86f327ec27889fc84cf347c073425d8c26112c32b424d90a22134317880283db07b43bd42458186145c21b878c83db1e3c3c94179869614cc16a8428819f033c6aa8494821b072c0ac4043821a11dc021815b892206820acc041067e383c33d808e8087043477a810d08ee010a07dc5fb0a1d010e04b80430b51037e49f81a71279010e12e810d008601f40ad4043849a037c021825d123225144a3893f021a386436180fb145a24a206fc10d09f2014406f81ed02b205e20f6c07d0656353402c81ed0835037e086807d065635341dd834b008613e402884ed0076029461580ef04ce2bd44628b1b0a8a2a6c04c8a3d1906046c33e869101be09145724267821a13b401d8d0d185601f41a580a500860034126825d0332081c0a3814516f2099c217802f0a31099e23383630f561ed43e886cb04ce3b9c0f185410a0a1a5c32f85170a4e0de228cce81147d127e0178e808087043423b804288cb0df416c4415834a2542021c043012e16a216cc4151c310a2e0d28b488087093402181b9034a253a0bcc07d065635341a584ed191614fc0bc415980fa0cac6a683d307aa0d2c276853f0932384c7068b391e4e17bc0ac8d1e83db01f41958d4d07a60f54769853f16723702021c10d00fa0974021815b869613e402884ed18de00ec66180a480bb2de43df4043849a043455b805d0a822de4195846500fa35340cc804300b6115455b81ed07ae0e5c2b18c1902b507b62b3837506e2056e2d88768808b127c3da4043849a04341958465007601742a08ab7033201f46a6815b0ac630ac0a38bb50b620d2c2be851302b616ec2e785d306c61b1c33482d90306303477187af0fae1f543e985990086011411781ed0516189c34e42d996f21ebc3eb87d50fa6189c5b7405d849a0434195846504ba00ec276807d1a9a0d2c28c8481156e0664328805d0b860b644488e528ca30d2c0ad85cf1bc214cc56185391ada075c16d820d052612542db82bd0ca211540bf876882f3126420d81790b85056e1a5815a88370d2c24c8aad05ca173c20d4465945a043212ec099021905661a5849d08ca05642e1410d821a097420289bc8ae3189422a44e39f5622ba24fc7d50c561f5a14ec0591a45097608681bb093d043604b84ed053a15c412e89bb021a14fc6fc865c821b025c2b8825d137609344a088bf053a0c9c27c8051001a3a6c51c807f1812043443a83c9078e2c146b8833100221a9c586425d9d960a742b8825d049a24045bc80ab11120c9c27c805100fe302443a83c9078e27046b880110d06272212ec571049a2e2414e824d015600b4680832709f2014403f8ed3181221d4271854104ba17fc45744e3864e30241e383c91da613e40288d7109c509765cb86a9066210dc12e46a9837e030a2b8c24d037615c47ab46a7886e12322b8c29d09f20144126857108d602aa2b8c57116f21a562198d5e8d0710dc6af45718d0606ec2b8829c8cf332746cf8c7a8ae301fc43a8cb489c70c9c601429d849a0a742718b891201138e7e1829d170a138c372898c89c7025c14e8b85137615c421783bd1c32138c33c4571853a2e1427689c106462ffc33b89a2853b06ec14e44e3866201641a58499155a0b9430383871bb90a767e1829d077a10bc19886950ae21a0c02c834b1c321b0c35e86a70932138c55646a79c3219e6363866916f2327214ec5710d061a5414e807f069613b47658d331422) (ReplayFast.packedGroup 6 0xc8c7348ecc812f18941008097008630e40818609028e052c3cb87750ae20fc405d883c8207000c100809702de04fc021810307e231047be84ac8207189422a8097886e000c0218625040230e442886090e8604fc23c833109f2014408185ff04122adc57d809911d2025a104c0031a9613e4028804301560c040f289f707f22dea0f2c0211efa0d347134103800610dc428860908f2175c0218103156e2bec2328ba68207010c21b88510c12000c2eb862503ca30f410489f716f6040c5d342099cba3df20f2c62504b23ae45fc8803041e083411f87d103ca07643f4416f828e30aa09fc13f008618941008c3902de18240a58775082211520b7c16f027e000c0218625040230e40a68209013a08bc2fc83f10b62390c69a850316f60d54152826c845f189422a813e841304fc0a680430c4a080461c84550bf20fc42d88c41033214ec072416f827e189410085ff08a905160218099014600fc0cc853b0fa104fe0218437031e1824305859b000618941008c3909f2014413a816f0bf204fc04e803f0b62051209fc6251d6a04fc426824508e205243e588490eda1f4425b80d5130d05be02184370402189461c8003031e182413a860b0b3613e40288529027e027401f8eb5028b09140a28149046208ea09fc6251d6a2134122813f02921f243e5879d0eda129c3e880c7045e212c25a816f092623ec10442758c4a17ec2d88259848a09dc13a814904771e343fb80b90ed9080610084790a1108060218437040218240c783230c4a010c11d840f08a908ee19186250aee0f9a100c043086e08ec23d83230c4a080403e803b1ce215c408880a30eb205340cc83e70c422dd46d1861b05e2086c28385631df6081c57982bd04b23d9c5c74201808610dc11d847b00060c8c312857108be0f9c3108b751b463bfc10685070e92080424282f1028e0964052834d16f508ee27884d683ef1894427818f03ee189c11d884c89e30b3c21b83230c4a010c23d811308be0f9c3108b751b463bfc1068507184e09fa26bc4370c4a010c22a847a895b27dc0dd8b0a88f71894427818f03ee189c3e3884c850b3cf41ce828484772b3c11d84811d9911ae240850684031214100445f864618940218b7d1826064c2dc85b10eb2390c0b882c30422083c2b3801505f20e5c22f82e4831f18944288eff1872063a208c5f907e216c441e83ad10c5103e5be8193028e21721f3c14d0dd907de3128519031f063c0fb4285850a2bf44f4432b9b4630e47d143019da623a2178cda30c36173c18c42998d961b0c37b86bd0a1d09961a680590c120cc421b86c304ca103c35e81c90916319420882e4836727f40d98b5484e306944dd4265869a016421b833d0c121b2c361840f0dee1af42458cdd05ca0c04351410382062a820f0c1a71499065e0e58b6881ef06a457340e58f6e21943ef40a58646010c3768749015618846d1861b0436083428385750b9e2bcc0cb8d3306aa0bac5c3857b05c500fe01f8d5102223ea40528517020a028c2e940a5807e3ea40528d510656010c0888c3d028a39c461c82450b4216140728d42807f00fc05280f70bfe13c207bc0ab0086076c5da84550fd2206c0f08fd881cb11ec60940979b5a0fa41aa8d32807f02ac07b80e5012e02942fc85ff064e02ac021803f08f61e4426b82f104c909b6122873107cd0996101850b09de12b201fc0e5014a17e42ff85e9015600d402182650f920ad461b8ad5007e0e742bf4265814a039404b8043187209141f88c40848b093412286390c62218a122c24d101a18b44044097814a025c2fc85b081cb099409f8145029a029413880ab08d6039407bc0711a4d039661b8eb9176a039414c878c81cb30dc0218c39186607542e480e501ee1a64136824488d709940528c37008602ac61c82af199a30a42b9807108d515ce0218265029a076c5da87e903c21f42132c043014a30e413280a5012e3ad4052453f9e7e08f2074c10701d111ae4168831029a18b440d4263900220b4317883081ef053409f814501d203dc1314353977610c45e14265976a1154126425984b20992187c1a916b509a640082690fe903ee0a680fa84271ea401486f90ba9063e310861b041a158c2d9417796fa31020b8c305061d02962428508812f11ec0c740438086084c0bb853f09da0d4c05284f9012e0bf403f846b02e1157e5da8455103515061868e0c8a772de44a6428584ae0a1206cc3c501b10f5e60983d685f7169c17d451d8abe05da237c349185d0cbe197846e807f11cc01f450f867a1472254c0770a7507ae2c181ea88af13e449d43098626385a111c1771a6100861748020843f0bac18441f1844607c2109c177008632bc6a580aa83e3087c0eb8eb6831f34ac5fc818f003503d607f80f482ef025c052850f02ee13b42a085bb095217d429e4177808605dc0f881451aa107c604b80a5008612140bb84f905fa143c0f881550a7a349c242865704ea3f2c00d41f1890a00f461b801b02d608e410985c10b7e35720bbc177008607c403f887508ad07c602181770646025c0528d27007a16ec27c82fd0a1e15cc03881f08ae70d3c276801b02ce1644637802502ae0a9c60345298aca15cc30242138426088c0cd4177814a010c0bb8d2700e233ea0bbc5bb09f2025c05282fd0a1e010c276801b1f6a05dc29485e90bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x40e08180a301f9040e081810f000e002c1988003174a23e44fa40fd8016001c081810f023a03f40018973023f2d3474a809914d903f60018bb1000627d4190833108663e3c07880fd079622b4046411d8016001c081810f023a0cc40018ba512e610bc1ad86c317ea02645a68fa114d904760058007021e000c018c9f500063caa005c00b0146002c77a80308183327c54740318016001c087810300620ba463e8e53047608c4060810186fa0d4a060c98115022c7c6528bdc8063043c0038103001610cc04c83630d862fd41988031130a2a3c02084d6806305bc631843300620df40468433066211ec080898080630d8c36386690d96197c57d883908ce00c41bf89808063061425f83ad00d5002e0058031000e043c08182eb0182288422883728183012442a8321115a013e0df808c8063002c0188f89000e013c510845104ea1d5a027c00b0062043c003810301563e2417483311c9e3084784843303760d7c54f8cc90d8900c60878007020600c421983630d8e19a425a4031821e001c0058103086606ec0188199095a0bfc5994031806201260d48b728063051457f400b8062002c4f18007146a278c794400b80620bac01b810f000e040c198809d0552228c44f8a191416267421783bd00ee386436286c317ea206c39d814b02823b145c3875d0f36275c413811f023a03042738e7b105a002c02483ad009e0e9c15c42a9878612e2147c1cf0fcd05fe0d48b708063130c0038031015608243ab4031821e040c0038301098602ac0188a0b041206ec58f403185d2393c1c3825706620d7c36386690d861af43658697077a117c6dc840b0392166c14784f1113e244410489c5006205fc03582a903d113c60dd81a904122baa26bce7b16d5133604681bf1ebd130e087810306620c041af86c70cd2001c25a81a9095112de6f68b1e896b244464f8a18895b2de470a89848953275c6f68b608603043c219810282db15842b74007800e028c0b642d99d862ef417581f10601001e0b6810f02060b6419880030866001c1af86c70cd2000c04c849383563944524400783562542000c001000e3b121f0caf715f50f760d58b4a85b305b477a82d885ff11443e842d985b205b4087810305fe0ba4729837d15a20d4e69f83dc8657193c57642ff85b206ac0b6810f0206066417f843302de1f4217fcb7912ae060449e42d982da0b6408781ab18c60c946bd81c1129e2cfc24f8a4685b302640b6427393f211444f7416d8206043c1a9843103860cc404e816d086606f43848d5b1392263416d80770e260cac1af89c704921b0c27084a911920bfc762416d85d6070c4f184330812386c39d881b0e6e1b1436586d70cbe06ac37e89db028a0ac44e8880104e637dc0f3814b08ce13f40b684bf075a0b6216dc2eb00a600dc16d435387c20d4c0e181bd13910d4e08783e10006040c0e1891513f20d4c50e847b830a1a521f0c3e108ad11960de89c688bf393c78d8c6487c30f8408783530863070c213c0031dc109ce213873b0e6e20941be8ec509f609ca208c3a710290f861f081450df90f8608781030822070c0d58903066210ac1af81ab0d8e19a41f04411821e040c198835d0d8e19a40e184111216327c504441186620d743638669085e0ef43a28e0112060f8664f89d486e710cc40d415980a60dcc1b787d90051043e1f080a3021e3c04081810f07c225ec0ac832d173905664bd83251af62f1c0c2809914ee104401781588823072c5ac43e1821e28041f0840f83762c521fcc3051d850f860878a01179e040c1f08bb9081e2e741fc8879065a25ea207c321140235ec1fcc1450a210f86087810307862802087c10f0311017e02f8028828b38ac15884511e8a0512154c2a900cd092622885f71c95049e2b38ec881d3049c12480e886f307040d0410f8382043c6154353815608261748d7b060a289c23f842704760824727432b85ee08145c3832b183e0ecc1718305098639b2195c0371d860b24182870d18e1081602982f709a6133442d8e6c8313070c0c44073846a08140394309837a070c4de410382060c2463180c3034e2d9a081c32b18c6040a195c1c31f8d0c3e5fa8e7b16cd0c26184828514250c260d581c313a50b6e0d1830518e20b7c6b682da860333bc0298593092a2a5c0298c1f1f5e057c5c3428583522d9a13ac3211c5622b41588f45004109b60dd8b2a84b306ec582423b85d212641a58c4b0cc108c601d82e911621dbc7298e4f08da08be60c82fa84130a5c23f842704030dbc0fbc3970422087409580579afe015a0c7c1cf1e3905a60ed87e882af359c1f041458bee339401e8321056222b4716845107920f1c649865919de055c754872b02d1040e0e080c281bb189402180dd0656040c304843510a1040e06e8103008611e404b88f511ee063c2ff804311ee23d4191850b061205120c7c4791f4636b476641038c4a2ed4021862501ba0cac0c7804301ba025c5dd80431a9625f423c83230a16137c0818ab7065a2e7a0c7c60910a1051602188f70509040e0218b5b00f6352c4be832306062e7c6bd8c0e81bb010c06e86090205037606e8097086a010c5e481f70bfe068415288030c9a3dd206ec043012e0514304818f086203743128378828b010c04b8353027e280c02188f50c4a051209fc043061d040e21a818e8177) (q (ReplayFast.packedGroup 6 0x2e1a039c6fd009218940968191031202e417580731d6a10fc115814b0292087c1268e750b8a121c300422b970e0bac029821f1d8639d4182830b090e057c16f860118423ebc2e58cbc843f163c60c860080e710fc03940b983120124312812d0172064617b818e817310fc001862503be0f72039c625109e01cc22a814b0ee6064469580b90ff5064643083e7082e0e9c422418f832211fc62b84dd1a56090420c412d8146012418481c3031e0c8410f809d05d621545de8ec30b260e040de87091ab6221c444898d0226068c6c186ab088a04b210fc1c3046a0c220c7c1c3061201240de89bf0bb2087c04e82eb131a0cd46e286cb0dee08ac38989c7025a063c1a4848b1d0908ae312800d0b5a20b475a882e843f000c4dd41f9866a0cc44cc41eb806e07aa0efc5ad00e30f5c41680711099058673d89d6827f000c7b5407180e205343ee81e7101104b67b789c1138e10dc0e7829906bd03f621f85ad0da231ea039c795028e213a024c0a30091013e0e581cf16c501260968073013a0124021804f0006352c19180fd134227e4511834905d631c45de81cf17d61f9a07ec00301fa29bc6888c2481fb352c191800309f2014407e81a9039e2d44029834918e22ef42488d8917d6087c3968d3281fb2ecc68881bb1669013e024822b00e604b4024804300060c8c6a5844b013a013c07a843913de3a9c1e285f313ba04fc29c816081eb27dc07e8992809f04b40248043000601cc27c8051009e372c3628673006637a404281bf01e2143400f8b76809f000c5c284b9174d01260968073013a03d44788003009227d44ce88a514420d241758c7103f2036450f861505110126101804906920bac0298c7101b2124404e81f90c2a077c5748b85051e013c5ee420380062ec40018b85174a013e1908443009d03d60968073038603d4788834905d6014c16f839301b21244638809d0c2a0aac15482ad1102265c0c5832108861c14761859308b22bcc1018cf8855b0d24638809d03be0bac14782d285530bac2258439103503d6001809d132627e419a80f513ee0aa44f78321088607044ee42a98896000c04e899300ee10e415483bf038226a400f89dc81eb000c67689a901ea27bc19084430a7903d600183d908720dfc07a83bf1bf50aae029834909220bac0fc87391eed062e24d818b17e62e1a144c1df051d09ce0948f3a844f0abc1558226840b070c4f7412d814601cc0968205076a04b4102809d132a09cc18889ec84e7010c5018d4b0601098632189ce82c3195432c81611d520982096c20500e619145188511040a010c039809d089617d415886591a96007c1888ea904d2010c1918d4b006e0c44252812d14e208a61d68bba825b352c021812314f2299453a8de9091e06a433888070ff2217c3478229025a33aa091c0430512048c1394289877e2e7c19d804b06fe36c47014273835231345a3426d83762c02134cabf08ce2b3200fc44b168a04a479d806f003d07e622582eb03f2128c5f980d90265081605d8f2283f31c4c309805308960bac5c3849509461d9c1c982ac83d70814413413f878a04a46c58deb019a3d0a05dc1c31e6501ce0518007008613e46a58037064604fc0f5805101760bac7618d1100a60274039831110aa12b41c08a23115628744d0875913922e2c0e7882d0bd21fd446085ab0b5e20bc29c81f90512200205dc00703d604fc13484f900a209b450b889b08a217cc16d80bb018636b468a848503722702136c3d909f2014400189f9112609cc2f984330176235440d426983d604fc19e813f000e010c0f58269000627bc3c1826d0d850cf600189f084db02744c98fbd001e35a44e64269800627da0f5c13f000e28140f5822b895a0c420f5c9fd0086280c19e8d4b13fe27b46a386b90dee3bac4e7413f800e04fc25a84f9064600dc6a584bf05d63b0c688805300e612b43ac826d07b210cc0dd881b0fea20b40a683f1045609a40f5882e897f13e40288003035214345a844b9800613e4028850d176512d609f80070086000c25a83110d623a845d144b580060c440d483c316910bf60018ae0827f001c09f82fd178a23ac47684510be60b6c05d81a11b5a345424281b916210bf6003813f05fa344425681bb163112b642a83231a9611442f986630a72050c3808b8685fb027409f84b5000e13e425682fd0a1a2e82256c4ad067a35dc6a386b90dee3bac52544b5800e352c477850d179512b60218bd111ee23d422885f305b602ec0d08dad1a2a12140dc8b16827f001c6a58043062204fc5e18b9b177e35dc04e8a72827f001c6a58311027e02741e184ac86230c8c01b8d4b05d63b0c5de805309020e141b7815906220b7a252ce83094a37fc16544ad976e29c46bb8b9888f708843254467945635dc564445f866a3d721d6cb991aee2eda1b9c1cf1b210d4e4f683019aee27fa16dce2d0492162415885f71b66044c22883210d5637ac3e1887085730b6c18582b885ff0c1418688ac85732ef4175803705b6316c188845918e10aa63a28d2483e300d40f882759dd211da127c003139908d600181bd137508c65f78280842f08d4141416f849e317a08ec1a71495043e10c82170ec9040e3668a5881fb073c0b4400b9e662802003c10f000e002c07e8103014604740a2c003161227d208ec879000627d45d88145009d) (ReplayFast.packedGroup 6 0x2ee19081130bee11446f580d880e70274051807313fe02ec501848f04c2265201fc0a3007d02ee051803f00e7027403940938642110a039c0730046002c05d855501263a9c5398bbf1aee2f0a049c4bb001602ec2aa80d7059a09a4091822880e7002c05d855501ae0b34039826901e202bc04984ba80df33bc7c0823300de1d8409c84ca81b308c432982370505035e00580490046021c20280b70176155205bc0b7020e0ac42fa8c41090a05b40aa8ec7050603a40588f34816f0c8405b40bb808602ea011c09d004502166a5871301ad008e04280d905d6014c005832110aa1c1401180dd1d86035c02483811a22198c23881430be205cc63882e30b6a0d2423d40d983460c4406bc2eb006e002c04385550aae03645c380d702b21694260818b177a0b2418283070766185460f415985d6014c63882e30b6a0fe208ec18d0e260bac029849518420d2c24884a3006e0204293815f177a0b24183815918320e5c10e8f6c81bb0c84761838105d61c1402980d909822e1c17180d71b25008e1908ec307020e0c42a8053006e002c043871306960124638849108a2147c24e85231b0615fc01180250bca175410982530ca5036626484d118e20c145de403585d6014c24a834b0726036430a8034810b021408e8d4b01b9021608e8d4b05ae021208ec00b009206442aa8323023a081405185f308a237ac0fd8227001606442aa811d040a028c0248451064617cc6f581fb043606fc4c941fb800607ec4ee8ab112d61c0a113c00314ad0816102811c8437000c08e4205800608145bb8b8501462772102c0a303f706fc0d3824e823b068408e81910a22028c4ff89ed1aee280a06ec0a3000603720c8c043032207ec051800313ba07044fa41fb8322010c1bc80a31401053e3428f52810b02140d0406f80de053a0f8c043035907ae198845e836729440e68a90835b0c9c2f98451010e3a9c73b88ad1c5e2dd41e483c71d8e194c2d084828347010c05180c48323010c57f403580a60d2c248803504e9063e0518043031306247994177849e000c138413f808604fa05cc3090171056e52b81a7149105160dd8b02825b070c5d240fd800603d621389f481bb322404681c313b9031637e84cc814b1c6c610869a810b06e40e08b1480e7010c69c8a79008634e40e58b5a8093156c0218558807f010c791400b807e014c005804309f2352c1918d35177a11c40428051014a0e040248349092231c42ae8beb02e62012024c0490c4a00fc0058d4b014a07ac69a838110aa13e404280511a22010c04e80a300e617fc2f483f118722e2c15a8244814b00fc188800a810b00fc00580490c4a352c69a8d11013a028c188885503d60214753815a810b01cc2ff83f1034203740d940738646189429c80a4807f027401f8085014601c60018072807f002c27c808500a2010c024862501160cd400180a3025a00fc06282cf088a03f4038843f01e901c621f807081fb000c4fb83e316f50316620837d1a9618940bb808b0006028c21f80c5039e01c44f985ad032101c60e783630d961bdc2428003066a352c31281a900e22b0428484df0bae146c5a5862f01f9031600189f7018a2e9a096c085014603ee001859d037606a417e4085810a002c02180490c4a352c07d809d025a05dc0ed8d390c761faa096c09d09d503ee021809d14f1021600580491a96021405180fb059e05140d081bf06a503ee0058d4b010a00dc02486250eb2028c0458043025a073c0d680430c4a0c8c75385ff0226076c1aa87ed014a1cb4178820501f504b65e4812d162d02160058d4b00920214051814506a605a66a581a9168e35dc5ab41459a9618940bb808b00862f242d681db16b6072c3f540858016028c258814504da313433e8673006606ec04280ff161d05160218c0e80e7264c0d48a48801701cc01b80490c4a051405182eb0016063c0b48f890eb2089c583827882d30c8404e80a31ab6068c3898f29143e26740e7843f03e211140b441f18e26287c175862514261824460418f8092002c0a280a300e60274175862503f6063c0f5821b03e2089e5838a1884372c1c54741f1809201cc0a282eb001623c4051862503f6063c0f5822703e2086a113cb0717b107ae17581ea83e3028c21f833506be1b1436b82eb03f602740df808d03e20dcc0bf41f18c4a0bac0c7805306920b7c1c98491013a128c0f88227041a18642dc82450dda104c2eb80e907be06a4555421b8092051431282eb0abd07ee04e843f146a07ec0dd8a4283f70cd40dd84b683bf10f421b8bd28323076c3f54145828a012400580730c4a064421f86250006077c5d641458146002c0398144825b060429b40b9881e2802005c0a3001601ce05181fb0bae01cc01b80490c4a04b443c875919ca0c8405c82eb10aa2ef4761853908ea0e0437687490b4633dc6c1857f0b9a377c1a48621033a086c25382e283f702740c4804900e604b419086fd0862014c1758bbd1d8611d41c0822b07e208d40fd8f76846b17b42fe82fb0b4a0b8a115c3211d860e0443c8855022600dc31287590e96315429c8cf705b216f4376421f839e270a102c5d70c4a10ac31986370c521004404858b10c501ce0968049031201cc2ec85d70c4a0644001820500a60bac21f821f03d71f140f5421f9036189422a83e70692105c16f41eb83d6))) (q (ReplayFast.packedGroup 6 0x3104242805700b20d347698dff00ce08041724067983605cc0b3403f806e0144033807b06ae010c02c834d1da601fc05c8fc3017600fc6d68381012e377c45c82e5083a0afc1cb8095043a033a05dc3311ede06ec59440b9869a3b4c03f83331f8600fc6d68ddf07ca0fa41f5811c812f01fc1a68ed31b5a377c1e58383192635b405d84a1027231941088c60807f06645bc832300b20d3403f80b911720b946108f09007e31945bf8e79083a0ff201fcc2106460d5c0218d7f072e159c2ba83c71d620384160803f0856114409185590b620a4404b403f87f63a942f98501040e00fc3d8825f0f5903867238d87005102e6769834d00fe0c8c1ab804300b235b405c8019017631945bf8e7902f62d0424b83ff078e10742ac85f91ae2370a05dc04300562fac11140b980b20d34769807f1d0e391c6908beb16fd01ee0338b7900e710e46af4067806e01447be82e91c9e0dbc1ab80431da60d340fb4037813200da026cc41090a0d3403f8323054e01647698134806f0d3403f8323054e0d5c02180591da601445fe8037007a015c2428c411af6035c6ff8de505ca0e3c65f403786ae010c028804d006e019c50681bb1641019e028803706ae010c03381a9034a271a033c35700862e144ec4037809a00dc7e1404d86ae010c769807f03ca062201bc333069a01643c186cb0d8e1bdc36080730d961a5c1ab8bfd069a01fc19182a700860164769803700ce23740fc80b900f60b947588ee5071e01340708f3f1a8a02ec2fd8f5a83f30ba445c827b18cd01ee0e48323008601641a68ed300fe2de405c81e905ca0a8c1c782810aba17d42fd85591a85019e4e581bb15bd00de0df81b9136d000603d80011bee00dc007814d00ce079c399407380e63b6207ac43901e907c65498b310c9e2f720f0c02f111d06b650983570aaa287c1328006834706a44a840f389161832048c90511fe03cc04840cb864e01f41a483c5063213bc1538111088a198c62e8c730195064651e81a51499063e0f08a5a831b06a45a740f39eca03cc47f418b96c2010c5b14187866a0ccc54140cb871e25a202bced3069a0164672803d00fe31041ce8dad1a6e377c79c8187042208740658056831301641a68bfd00fe0f146ef802b05ca0e3c7698dad0aba351423085f91eb505ee1a68321053a31940958141027604e41fe417797fa0ba445c849b03b20a7c7e8417580763c0c03e8349078a377c174876f1ca611b427b8111088a171c56241698226328a0afc00312e5056610383830b29055641684110eb90516471813d871604f209fc3331e5904e602c807f070202d41cb8029057e393a091c12306b504d67da8cbf1836233a096c3211e063df400b8dad063103f65c880fc812f0d5c508809714390476191811d04a9048e362867301f90476191840107fe0c3445782bd144d03f60788c9081eb10cc5e940e79ca2267206ec34d026a0f44632852f0851036667781fe819f35fc1a680591da601fc0ec820f02f6033a06bc5bf1941033e1728c2102e902ee2258272817300ac5f58930816f30841cb83d301cd02ce1e1896e810b1b6c1b0407389160b941c38ce6809b0c8c240804c80e30ba47be84790efe1372037caef1a4e2dca026cd450a8900fe1ab8517012e030a01bc42f0e8a3b1201ac2e90ede11b4729832500fa198411d858d05f5007e6028de301660754694824b1f0d002e0058085004621e46a580a3003e000c7b580f4803f21e400f40238046002c0428d4b014603f400580231a96028c7914023801602140118d4b170a000c09640238146002c6a58188803f352c05180b88017008c051800b009200fc038801f01ba00d40f88176806b007c00580490046155403780ba803f01c401f800b0092008c0518037013a007c02683110016008c051803f00e200dc04e8049003e01340438555006a033a026c00313de264c4f589a8806f01c401f80230146002c043807300a6027417583110572155401b8495070e013478a8a0a809b07e40268f4b135d01362178e190d861af46dc804d023626cc0d5811b134901ce01180a300e200fc03980431ede002c0248087000627bc7a589a9016e1672039c0a300e203f401f40718016012401180730aaa00fc0018071035a03742ed4071801601cc2aa8311007e000c00580490046028c06b809d003e01c419a80d881af00fc001800b00e615540248023010e1ac406b80b701b30d7436281a90ce61c0c55140d78006035c219825881af000c6f6814480e7002c024802300e6035c037c2b1010e0c8408985f705fe38b4456809306260f2404e838108a20c846f58c6f00dd035e01f80730086002c0248023010e036401a803703860a141988433091900de1758053092a308401b811d01ad036604e803f0086002c024862501b2070c10140d9807e010c001832f03862e9447c8ba880e7008c0058049008601cc067c0530696124406740bb856202ea039c13f007f002c051807301b227b401f85551a2212c201fc0d9007d033e1a58c71093a148c1758053092a0ac401b80870572269c225838f060e1e142f38133019e1d8411f847681b3027406c40dd8642215445640d980e6002c0c7855501b234445cf816914c9036600580490046063c2aa85f5064601cc06c88ad10aa239c27140d98016063c2aa8073062209b206bcb9508ed) (q (ReplayFast.packedGroup 6 0x6f451f4035951638445944031806a0d5c0558073006200d417488b90916393c1c38bfd03921c446bd8f8900360004159887b0d8e28343608ce680e70d5c01a80ab006200d4174801b17fa1c4445c81c90916000443d846480af115c0004035806a0ca403e8031069200ec1748d7b058a3d3c1638a2708da026402b84991932128c1058215010e06540eb853503de136a02bc03102ea00d6018805700760c9401a82e903e60b12037cb211d222a0a033c00100ce06c43278a5480cf00040d58aec80af00c400084f900760ba419282c708fa11b4162807d069230641c284f706e20c62028c1ab000100c600d80010062109a026c1c1000100c60018c630002070464080008037070c000400f866609941ac4001801e00040af800306ae010c000800f12ea00c400d8d5110ee14544b680ef090a10e41f083bf020a24ba018c001001e2504000800f0829006e000800f0346241a000c0010036000c007811e80370004001800f00610006001800f06ae010c000804d003600ec61a8e35161606e45bd401b809a0004001800f186a006c5708e95013228e200dc003034a329400d404d8002003c1ab804d19be03ea026c0010006003c028847901f60e7467283911ef214f2000c3570086000c007800100ae2e9c466804c80af013400080390006003c04c8db71d32056a026c001001e000c026828b1605013601d868d01de33c200dc099149100061ab80430006003c0338357001e015c00d8d2705f2000c02689cd13de27c40e684e51c321b1436586c70dee19a466e80010a9627e202bc3570086000c007805700cf2e9c5c289f680af003c1998003009a27bc4e68ef708721b2c36381030dee1b044c981f506a2181c3468ce70b320e1c0988532809b000c0d48b851691006e07d800f80ce003c00d804d00e6045402b4067801e006c039804d130210e40378057811a069c4ac404d8036003c4a581a512b1003e026801b00a2003c0398357008630d40ed8ab700ae249c29d895b0396019a02bcc35007636dc06f807b039e06941ab804303b62adc02b895680f70d5c0218c3503b62adc48d89191246073402bc18100cd003e1ab8043009a006c039807b007235446db8105001e258c0d38954801f003c49389eb1271003e19980eb1b963ef4362800f0dae015c27281a71b2e24b203dc01b00e600ec6db807b034a037a03dc93d0372253a039c04d1f6501be1928781010a24da02bc3611255013604c801b00a201347978910809b01bc02b806f06ae010c1918d7b007a2ff406b804c80df13a4027c1bb171100fe0c281e0803700fc77a803f00de013c00d8073066a01ec634851306ae1b940c5407b80820cd46348fbd16e101ce1928d7b00e501be027801b00de01cc19a807b1f4206945fa8edb163d01ee5b58ec115d501ce5408ef70d8e19a4060406f807e013c00d806f00a200d474c81f080df290c0d28a52809f00fc77a804e80cf30d455b819906ae00ec6db80430f4615642f980cb022211443d3877702b21e843cf826f0b51013e1ab8043003600fc01d8ab71b6e013c6a880ef00ce127c346818e80cf019c41b868d14fd013e03783570086013c01f8ab7003601ca027c04f039e072c195407396f201cc0c8406f80360d5c021803f156e06645bc81db00de30ac0a384390f4101be1ab8043030e0644020808f0cfe19a431e40678366073c0e58b6c807f0d5c055801b8132006a01bc9e10a61006e01b801b00b20d3403f805106ae019c370806f007e00f4052807b012e066c11c8095009202ec5bf80c4812b06141ab80070c4a025204bc0590dc200f4769805100f601fc052834d06ae025c02480bb18ca2dfc63f8c61018b03142fb8c10817700f46728059069a3b4c03f85250a420b946ef8c211e72324a04bc185007a0d5c00386250eb222ca037c03700b2019c370801b00f603d44504067806e006c02c834d00fe0d5c0338555000e1894037832105e22a5401e87590172035c04b40b99cf231fc122409786ae15540038051019e0a4c03d818501c901be1ab8555000e04fc0ef835f035a06a45b8826516cd019e00d8209007d006e0338bfd00fe006c7e8852d1f6d006e098803700b2019c3708bfd03a604dc1a68ed300fe014401f801b02fa170462c819b129208e4062806f05ca0e3c04a86130dea112c3298307079e39743f74095812a06a433c8a20812b19e45b9406f82ba014424e852b0a4a09740378307079a0f441e7859f1d621fbc2c7827c80df14ac297817904c628840d4806e803700f409b80590dc20d34769805100f6061404a88b905ca11bc1c78d65018a07f406c801b0576174204ac1311da601fc24e852b0a5e14943df82d502f203742118307079a0f3c0a3814d0b3e3ac43f7877b0b1e165c13f869880cf0d5c5fe803700b20d3403f806702ee0f147e880d70aaa377c72b85cd00f600ac0ec84f7041e159422d816280cf00dc1ab8bfd0392101c0458131007e019c06b8555012a0ccc6e5807b0d961b1c0c286970dee19a43cc81e900d6031414380c7045a095c09086930d5a208c312843f07ae12a443281f4812b05fc50f407b84f22862033c03d00b20d341ab8d7b08fe0ba418382c91172393c24d838f03b2083472b82930c2a155c7d68e5d0dda2f7c5c28a20807f2a5401bc099006e014401f805786ae010c01e83231af6) (ReplayFast.packedGroup 6 0x122c09d406583322de43dc803586d200d2022c031008a01942248345190e2c72032c3450892321c350806483af0efc2208d6707b506ce18d836b0e6a207c6f08c3f0c02163c2c04065868a11246438246808b00c405481b3008a06ec05482ef1711011605481990892075c0328ca5068a02a4224831b121e073c0c081d9120e0b9c72f836b122a10ec2d687d30e4e1e8475a87c7054e192402241d99aee243a032c19912022de403282e71cbe1ee421d89c883af02a40eb8ca501522c9a0ebce93120106ce02780230376251409ec02d036502ee1a08e8f07163dea05cc90f142227cc471837f01aa10b409e4031809e00c400580b91bd219c45fa80bb14b206bc00581028177296405d40b9817232940624031814a002c01841d3838625ca0e8cd7712e5073608c802d1a09072e0ae81391ac60472027ce9307b2003c01b804e837306a408141b396f2223a0d8c0f10ef106b618f804280bb02bc02e419b807a37bc1738d0b071e237c663413b86860b8468180151a1502f61a182e7198e00f46f78d0b08ea0dbc1cb8221094e210a032c00d1aee26ea025c2f308f21602018cca502ed008e0078031014e02140118e93018900c6007899700ca003c0548136801f3bd4018804b001d001e00384208097113c18e80370a26012c47e80bd13320cb44c9834305da15440cd89a0817b113c1a280bd13260bb46e88388817b0d141e280d5005e113c18e85130672011c66986670cca1a1c35982d1070e10846f9841f0276262c6608c5506fa077405e84431321012e749804a834704ec74b41a19e8e3f02025c44f063a144c025890d0322241c1a182ed0aa224540cdc609086a1cd4178882083233d04626404b9d46298c0378910801313840e7804b189a3a2433f86070d6a38fc20f4001800200220c7c001080901b6000806c831700045e64189800223ca0c3c001034105fe000889482f700045014179800228020bbc001121105d600089aa82e700044e74163800228120afc00111d905760008bc682b700044bd415980022c520a0c001173904fe0008b58827300045e04137800227ea09ac001177104ae00089fc824700045e2412180022f0a08fc001154904760008aca822b0004563410580022efa081c00112a504060008b5281f700045a340f580022d52077c00116ad03ae0008b5c81cb000452540e180022d6a06fc001173d03760008b9a81b3000458040cf800227b2065c00111cd031e0008ba0818b00044bb40c180022c4205fc001163102ee00089428173000458740a5800226f204bc00113fd025600088968123000453c408d800228ea042c00114e101ee000891e80d700044ca4051800229da007c001132a00dc48480410682003a01bc0a9001500c601b803100a2029c03540739aee0134490406b932e019648580410682334c3328bf50536023a01bc031014e00c40288037133600fe749890e806f00dc01f88fd030a03541a1844f063a0b9c1b580651a4e153c0cc89a10e9a16b43e287c080cb0d0c227831d05ce0dac2898def11fa061406a855300ca01ac01e8d0b0702307c1cb85c10e9901ae4ce88fd030a06644c6874d08d215ec09387ba80cb024c032403f806e0b9c01f806b1a4e13a2035c1cf006e0d0c227831d05ce0dac04385131bde169c2a9891100d624340378ce5007a331c23a8c931a1622b41c080911ec60e5a037c1bd120101ae48880930382241201bc067133600dc487406780ce23f4026899280cf35dc02bc03f120d01460548030806f27cc06a802f192e19941968036809b011c12140379e8e2842018c0010062002c4bb8e9314e100c60188111144a00042758001014613fc0f0800101461362018c001132a27fc000800b007e2422007ccd30cca2fd4007808e805737fc117401b81020f2c2808dea801f07444e7400783ba107a001c9c5131a02fc480400180020d5c00540018036000c0008f0718c600040e08003000206ac4a740038002070c026800f000e000c4c988370396093a007c0010386001c0078185009a000c03589ef0cf232744fc86690d8e372c70d89f70de227c2007c04d0062000c00081c313e5001e1ab804d015601bc028800109f20d5c015800f006e00f467288b100ae02ec00381850cf1015e1908ed3069a016403f8c65028204ac09d80671c3e324c64c83fc806f013402b400f805601bc190834d00b201fc0288185009a00c400084f906ae1554003862505e2003c01e87590172072401b81e90d2e1b2c0e18f6f06b900de02c834d01720a8c06b80e4801f00040e18357000213e40188555000e01340de89c1001e271a015c06f06420d3402c807f00a20134018800106ae2ff401580371fa100ae1a6805917fa01fc1e28ddf00560b941c78ed309f2155422b803d19ca22c406b8fd1053e17340ec8cef041e058a037c001038601340008f1500d7229c028c01b009a00c402889d480cf0c841cb841d0d7d0136026849f0132318c00081c10356291a026c03118c6013400081ab167d01760178cad00d500d60cc805c806300d47d9801b006a000c0008ee1006208240008457006b02640188035065e000c000835d0d8e19a424940359dea0ba47298031047600c404c82e91b1e00d4033806f0866000408181bd147901be0808e5280cf019c037403583d600041ae86c30d8e2fd4334803514b2)))) (q (q (ReplayFast.packedGroup 6 0xc40bc82e90476315c0dd8158800f02ec0188139000e01ce1968140800f02ec0188179000e0bbc09a4007869605740168139067e23c40c48321000e05640c181cb1c6202041e5810903fa07ac08c83ef0162100c27980b7032217f46b58072800f0cfc0038bf10239001e6728321069623c40c48081079604240f580071b0613cc05c80d506ee073413340bb806202ec07b810b81523cba07bc0a9122102ee018800b02b502e66728eab0afd023e1a3844f03f900d601b8ab28063070c0ec83470636042c01a854705e602ec1b5808f0062285a047c1d9006a02a403782f3068e0c6c2a3836b021602ec5318e25006227e448a89c90bba323a018c3d90bb200c2037c499027500d67898409021600d4047813d01ee02e403740f78216023c09e842d07b207641a38f07030a06ac4ed85d90b5a03dc1b3836503ed04f60d589d5021607642298035011e10b42a481ab120606143e885c1073621041c589cc811f02a40ec4035821610b41ec81d906360d1c1738e0901523c1c020813d0bb2023c01a81b2811f17641de833f035610b401e8d0b06fa0f6c36e86d50da62fd404781e30c7e16b44ea413d83560c6c70489da81ef0c6c07b8cc70c6a20cc243813c821707641a3810b0a8e0bcc53180a31f71042e78981d9067e02a4085814503ea27bc47186bb0d0a3e844e841f583b20d1c227833f0406081c01780d5065a07d2103c87d03f9080e1968892828b02a4085831b05ce05147048203040b2df46098e048407283c5048201960e06061b481f8828b113c1a382e7144e028c04381fd089a05140cc802f16f20cfc71887b9023610d44da4145810e0b9c2268347144e00f47c084751a160e0402b801d0e6a18d417082df086a0ebc292857b08361d42085c347121621a4433844f03fa23fc0a2810b120d05162278867121e21a41a382e7089a028c48a84350b5a0514480819908d206043e984cf0f990516173844d06360d1c01e8f8101ee11d4685874700ad02e67c1837f01aa02e4100814513f108064ef86d9077107f619080811b7e07ac279805683f7137c46b41f9886a33520fbc7d10ed62132073cf470cca039a0facdf11351053e2a4814e80bb0dfc02e414f868e053a0f9c58d0c01017606a805c821b061408641f1807a00320f7c04101f9034e069837d075614120f5c08107960c620f4c20f098a170a0efc37103bd07966a0825a83c3300425e8dd48187030c59441df9cba11ac1c241dd86763e820edc1c303b306ac0b9414f8c26111c6598d0706261aec0a7842483af000c0db80e081870714061402b85ce0c6c685802b058d01c653180710179040e36f8cfe818303040d280f48147113c18e836a8007000c053800318c63a4c0518187034e040a0e9c1a903862562001c08b0005013e0d4804e8147022c051800280370c9c00d407387ea01ca0e8c02f1b4900262288008800f15d4003413b85ce04ea0d6c3130a81068e04d83b0833706b46eb419187a639820bec8a9008505ae45e804282cf35e402140f3835a354a059cc0b0085026e2a1804280e70fdc3d940578706326201fc3230a8900262a5869e800f15ac54b4003800600fc02b8a630a26001c05e809b0efa059c6bb80f3001202cc03940f394c6144c05e877d02ce22642428ce5073a03ca0b3c16703223a4c4b841679d26260a079cd77001221dc7bc81bf12bd026e054851314c602f4749809b03a606444c1409b9aee074c004c02d0fc1001e53185130152001c1ec807105de06a44ab8d7712a1001e0548449013600247498a631a4e0b9c0398d2714c622646208485068a0c6c2898ce5078a0e746398d4506ce141c2f48007095608ca004ca630a2611241a2831b0aa60dac17380a91d2603cc1e281d31aee00244c2409b81520d142248a63013612146938c411132153c17381671d2601ce4b6807312fd059e1e28d1518e636b204dc0a914c600f404d8e9301521124531803d0a2605ac6638ccb08ea059c6f7807105f60f142f2861103462b120b5c0a914c60b9c0b3c1c303a2261209ecde10c0103de5be8c1304d503ce4b6898112fe0cdc4aa406582ce33cc0b54057801602aa027c1c3027d00fe001804f00ae349c1738a630efa019c01f405794c6008c1ec851300ca03cc05e89f30152015a032ca6300c903ce5318513015201c402b89f280e3298c0cd4065815201946bb8a1880cb3a4c10f890e80c728744d8837f087617640eb404f80163a4c0bb404587aa0e32018c82f0e7237843008e3708fa0b0a001c031009e01140018065015206ec07b83c305e625144638041005a296455e854d0cfe005433486b511c60354581806306860b7c0be807080cb013c0188045000602a40dd81a9027a24f2001c00300ca0bcc05481d9157a012c2a6801501e60d0c17081cf85be065624d896100e208440ca40f3804607640258c190a9a144c0798ebb085a073c30d8ca5120e24541c58846839f073c179851308a6076c3f241d9994a2c9a079cca5121902ee2298ca880cb000c01180a903323294289890d121e0ef421681cf030206f4488806508a6245430480bb120e0b9c6f7813b070e03ca032c90d0a261f443d0854f1d66245430487d68007008c1a089c1077a10b4054890114b219fc34086b50dc6238c4dd834305ce01940018abd1ba2005422982df1ee21a8a001c2e70006) (q (ReplayFast.packedGroup 6 0x6c030819918a62f6c3ed8eed17c1006e0198343004a113c17380a30036023c0f7803480ef01dc19680c280ef01dc585404b957a005453182f30a9a012c6a583430d5e0b8416f80a308920652047c007000600dc4ad81a90069018e2a784531b9d00d601980a700c60f6401a80410066001c001808f138e01c44ec8b8113ed023e001800719f9018e01a8041006600940038003014e283403189f7065a334c6de8a1480c70354227806105ce0d0c3578d270146286c5bc81990a9e1d3451182051e7e023a01ac033014e001c00180a9122500ce0038003006a009401d8db7030e069c0704025800e000c01980630049022e19680de80c7001c01980a7000606ac0704033800e000c01b8063143e26240588baf006637f45ee4033806e000c0038063131202c45d7808b0082068401940b1800e000c0318a1f01622f7401b82ef131102c60038063000600cc17380b114c62cc40d28b708163001c03180030066022c18d84490bc2287c2a984430781022e003800300c600dc4c48be501160cb45d7408b8116018c00180070066298c59881bb143d022e001800700c62f9419f8a1f006e2624016803317d202f46f78b311842060c718811902362b6c60a82ef17b901de0e28b7a80e7001c00180731bfa0f0c5d540638386018a039cbd5065a2e9a031c00700060b4a019c003000e05ec0c5800703ad00a601980ff02050096053818a800f001c02180a7000e00940218347011600a4643807309da010c1a38c8702ce0b9c04d831f0a0e12040f485b68053010c18f809b09da114c0c98abd1f46005c0714025800e010c1a3809b011602ec0b38c8701520094014816b090a0af40cc80b90e4a0524058402982ce010c054816b00860b9c04d84ed068e384c160810f198500960038043068e02ec643816705ce009404d84ed00c607840b54025800e010c1a3809b09da022c03b8063000e17cc2fa80430176059c1738347013613b418f8025028602dc0598d33003a005c01440b7851a077c1d0402580c6001c2f985f5008602ec0b382e7068e13b418f80e70102009475d8699016e1c7a012c0b901920092073c0070116018c05d8043015205ac021816705ce13b41a38d33051a17bc2f185f5190e026c709848508e20b0415e8c01097a06640878769052a347c4b3825103c902ee03180070086026c0718017157a039c69380a9029a066405d40e38086114c224844f068e0c7c04d84ed1a663784071814d028e03a406981df0b01034e0218347063e026c276847901a503a604d81ad09da010c1a38e13063e127407481df1c0903a62408c331e92347c6b88ccf06ea21ca073c00701c70d9402140258102009400b801d00521a641cf40d3980212f430f407380e6147205dc0b10e5102e628280b90e820ebc38a40b981a60ea438c40b78e420e8c38e40b183ce1cc203bc61305420972014c11701020c64071802880e717bc0218347013613b432085b702fa2b0c5924063800e026c0cd4007800e029c031800718c6061c0d3813e80c7001c053806280df0efc1bf8157088101b609480b101d2059400f4063800e00ae63181c1030d001e015806f006a01cc003402b80de00d4003844900d2018c036802b143226cc4fa818500ee103450540778116039a037c035000e112403480a900c6042c488406d800e00d4224806900c601b418d80a905ce3674102827900dd01b60038035063602a4224806900c60b9c6ce820500de01dc0168041094600ac0c28c6b0cce19cc0d4806d016e2f7c07c8adc80db0c6c6ce806d16e501de0038035063602a4224806900c60b9c6ce8205021601be2518911143202dc51040698636353a031c1c3081201dc003834f006a1124037806900c606142d681ab13a2176421d81b3186207da03bcf1100c7001c01a8063029e3b82031c1c3000e00d4224806f015201dc18d82e71b3a0814251802b01523c4403180b781aa023a031c0631411023e2d681850f8208f43af407786360b9c6ce8205121e242c48a85ad06fe176421d883b10a61d1c2c781f280df070c003803500de02a4712806919a619947a38ee080d301a401a406f838601ba039c04100e501b60cf8087069e11241e28c730b5a01b439e881d07562cbc4074073805603f2037c007006a01a418d82e71b3a081406a8f11081201b60cf8087069e11241e28c730b5a1d7c39e8143165e3302034c0a91e0d00ae224831b069e02040948f9707a237cc2c68c7902663db404780190056033202ec37d03a100c60ba813700da0172003c031000e01a4509806f14c6185a037c0bb006201a4509800700822f8c0378ba906763314187866480df2f8c18d806105ce38245f38205030a16b463587c10cda066432f8cb7198d01a6003831b068e02ec020803100e601bc2a382f314c62e34051842b016e0cfc02080771ed60e2c47186b70d761b8c33786851a5a072403483bd081607ec181406980d22c7a05bc9f5154e2712039c33f017600c403980b701722eb463a88e281730cb4016810d169902de05d803100e60cfc02089f511c61aec342816080e7001c18d80bb00620b9c704820500e602dc05c83c317b102e6173831b1c12081405b82ef04022f7a05bc31b05ce38241028347144e113c0518207016e06045f88ad6816f2fc456e4073943208045104007817600c409c8073000e) (ReplayFast.packedGroup 6 0x2c007803d1a160b9c6638475003e00341a38a27003a0b7c170829712c20bec10e844f070200340058347010a148c00b85fd15fd005e18b83150102002c18e84010baa044c5f6400f80160b9c00f800d068e0c7400b8e53001d005e01d82e10072127400b8e648077005402d82c712c233e424e82dc8073289c16f82e1052e127402b400f8016003417383471c72332c00a82e1093a35ac033800b089e3cc440b400d807200ec00683d9011a003a006c00d095e002c227801f063a00dc1738def017a00cc0cc806d030a3a2a036c1430af6307c1e383fc801b01ec01d800b001a025453180b8801b002c227801f063a00dc1a182e700660dac049800d14c61544044806d0122027a006c0bd0019024e1738ccb06da07c2048c0d5086a18240ce8c1f0ee10226173834305be0b7400a810080f70f640dd800e807701ec01c803b003e0f64007848f095e0b34005844f1f9a00cc49a87bd1d763a0c4098819074a0e8c3ad87c3105501ee01d803900160bd4026803280770f6401c800f0016007c01d80c914c606ec03d403b806e00ea028c01f065a02ea01dc32d006500c603380a70017002c01d8091006202aa01dc04300a206ac01d402b80560392042c31b06d501b600f807a80470214011806c810b008c033801f0352035a036c3c300cd008e011803981ce019c0538090806700e40e980b30065019664985931d8d00ce01981b902ed00e60198067014205da019c099014e002c036401f80ca00cc02a801f00ca021405480b31a3600e200fc065010a00cc00f80890172232c705408980660224046c1a901c102260328345089202141738dcf010e007c72f8205011237bc1c78a270152232c0cc80b3030a00e41ec87230aba16042598dff094e3cfc745408980ca0214224816705ce03cc05480b30066007c01c80891a3602e2044c1851a3602c2042c1c300660212032c03300ca019c01c803b07b2000402181b700a10196019803b010606ac0284039806600e408581a900c901de08581b700050196019803900ee01560538066807300cc02a80670066044404180a70112014401c81bd011901560e18033010a3a9c01981a9037e0432019c0a100aa00cc08c809d06a201fc09483c5088a2f5c6ef83210b9a187410e8e57002a01641cc8c47058a0b2c1fd816905f211e4301405582323f440004033814200cc09881190142000402a81130bee0ac471682171d590156050811d02460dbc098844b1e2e0d4403f803d02520f140498c8519ca377c3088055116215fc677846300c901561b7807f019a311c10c80550d1104a608c8000824704c42258119007a31041a8807f00020f146428e471bbe18447c5411d889604c46cc81190142000208cc0990142013e021803f809e00fa080c4c10d9102ee09180a1017502ce05080b30352020c080408583520212073c1a901cd041e1a68ed31c4d040e04c808281d3043c6b840838046029c021809080fb01f403f80668063144c08e806a8047020c01180a7006102c6206811880d7020c011406781d2019c08381a30161019e058806b0252040c465877d00cd028e1a380a282670e541cd8567042216da094c06b14c602c207ac31d07fa09dc00d4069889e01a2074c0e9035603d2058c0b1034a03d208fc057064213cc0f540cb9da6032a01ac1bf006904761ec80008007000c540411b800629b208cc0031451045e0018a2e821b000c523410b80062932084c00314cd041e001899e8207000c4cd4101800623f207cc00314fd03de0018a8481eb000c4c740e980062672073c00314a903960018a828123000c04840e38006295a070c0031491035e0018a4e8193000c54340c5800629f2061c003151102ee0018a8c8173000c53540b7800629ba059c00312350236001808c8163000c4c6409f8006291204ac0031471023e0018a3c810b000c529407b800628fa03bc003010901ce00188b680db000c03d406b800601aa028c00300a1000600180008097121c15d8c9a807f076c0bc403b80060392018c00307b200c2015c02b0076000c0548084807700ec04f802a8077000c018c513000100ae00180c501422482012c5790aca11cc7bc401f8a9a0c7c179807680370c741fd40018036007c000802b00a1000601d8db70001007e00d808500d603fc1bf800b00f60354012401b803e006c0d48100803f007c018803f0132076a020c32d025500c6027801f8066007c0208099001605dc6208dff1832349c01e809502fe00c409281070096033c17c832d02560f44036404b807a31042428059069a3c0c63280d71bca0eec0ff403182ea00c422081850d16025c3358f0319a6011c0674041813202940d28172804b177c6f4401f8066063c0058c4102da37fc0dc8d271f3e15a40d4800b004a047c1e1834d053a0ba4092810701ea035c00f403f813205e2019c187013200cc01ac1a702e500ce0df8186804b346c07d401b813204da003c4ed1c2600fa001c035004a00cc18f80070006023c00d854d05e6012c020807300ef11242f0404194c60bcc2a684790146067c0b885ff00ed006e0018007011e006c01a804119a6314c059866501622d8c5fa81dc8167000c003808f003601040198cd30cca2fd4058832d1e8e065c5fb40b1806a001c001818c803700d4047804100660094003800305ce0d0c6938063040a))) (q (q (ReplayFast.packedGroup 5 0x5e00b81528037006c0224021802a00840964023864e25841cb8e6b06ea008a001c0cb0005001e0018007020d00e600382f0806f3f3c00140339da2000a018ced3000500ae7848002805339e40014023800e0c6200ec0990005006e0928002802f04bc0014015869a000a007c0590005003606a877080170284001400780fe000e00f800d0016001c06280170056003c0308067065a0424038808f003603e400a81c70005005617383430a9a3df455e8015039e04ea00dc02b01aa002c0078067065a0424173808f068612bc0e381831bde000c64e83870cd61b3c1db806301ed005e0058055001a001c03b800d000e13b404d808300ce06ec560808e800f008c00b80330036020c03380ff06fe026c276800b068e0c6c0cd8ac10a16175c7d5806f000e00a408b401b80360f0c018401b81ae06ac06140178152002a007c06b01c90036005800d00d2003c008c0370065003e007801100fa020401c400f802201f4007808c8023002c00d80170f7a003c008801d006500e602380fc803b002c02a801f0386046c19680c28037002c054801d0065005e005844f003e0034005801b0a92133c008800f06ce00e41ca8755001e006c01d800b001a1524267801700a202a4019401780160d9c0068087068e007c2d6803d00e6047c1f980170f1500f6005836703f100ee0058367001a1524267800f063a24d4729853f1e7e019c0a18dbf183a06c201cc381024e00f4665401b8022003c00f800d00160d1c04282f5057a0b040878039062613cc42c801b028635ac01d804b044a1684719403b801a00e4279801100160d1c04282bd0626006c00f831d10b2050c27a82f50066003c01d805319a203d402882450c3e0874777405180a202da029c00b001a0d1c04282f500660b0415e801f0bee05bc1d080d101da054402b832d00a6045a02bc0e3023606d40704053815e01e401782b7008e196a01dcd6b09a63aa409981d506f500e6005800d068e021417a800f0582043c15e831d0022384c0f58ddf078e0f243f781990072161c24485b708ba084410780b500bd00e600f800d001e0a340058347010a0af456c800b001a0d1c04282bd07fe35ac22c8789002f03c402a4011801e002c0068347003e13b404d8e131a660f1c1e4801705ea00cc00e8011058203a2008c00b063a00341a384ed03d6020c033809b0022141c28e83ed07d203c4620819903d90076007801f01720cb40644017868e13b4699844d02ce034c1f28580801f002c173800d001e026c051400f801e005c03e400f801e002c1738cc708ea00f4685801f001a11341028347144e00e402b8053010e036c14b8154802f) (ReplayFast.packedGroup 4 0x1534023832d19a6045433380af0d0e017400b400380060cb40af401782060034620818e802b002400380870041001e00a80070016040c00681a901dd001e004809b0022040c0068007001600f4693808b00163f340dd80d8800f002c00340158022007c004809b00160484082804d000e0372007c103001a06a407d400d8022002400b854d001a007c02080ce801b002400b809b001e005401b800d003e051c0148d7f0045003600b8009006e00542a6854b02c6026c0bd8327003e00e40958609007610d400640178016005c0188009009205cc19385f308a2002404381a7034a061c0528f31115a00940324007801201242f98031010e0c9c22888af000e0fea00bc02f0012026c005817b012e2fec06740098016002401a85ff1bf20c9c18985388013002408180170086012c0b14043802e01140218009006a17fc376838107063e8c2d08fad04163512025c0350bfe398c00480eb035e02fa022c035022617fc42e8fa2802f010c01a8113002e33a2021c0350226007c00480430b79005e01a8009020617fc5be86ed02c606a40754009808600d42ff8327008a007c12481131c5a22b4715845100121f0c1e48655002e188a022c2b1006b002c0818035030d00fe00e800b007d00f603082f88077007c036402180620082012c56d0049)) (q (ReplayFast.packedGroup 2 0x1d419380d5002a000c007802b003202b400b82b7008e0cb4669866708f21a1c00982c7059613541be80050181005e004809b003e00cc5ba802b004e00641e5854b0a9a021c19380dd01be031c23c8609058e0b2c2638fbb1b5617a400d8deb0a72061c0a582a50ea5003e004854d001e040c00680f10012) (ReplayFast.packedGroup 1 0xc00580050001000e001803e800b0074005804e80070024003854d0022040c006801f005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23634 : (runProg 6 (evenMask 217) (s23634,get4 s23634 0) p23634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23634 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5713 u36 36) u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1355,Z7013,Z1355,Z1355⟩,Z2379,Z3205⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z6030,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1550 u86 86),Z7160,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u98 Z2584 98),Z3386⟩,⟨⟨(R u10 Z690 10),Z6717,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u37 Z1885 37),Z7531,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2781,Z3861⟩,⟨⟨(R u24 Z1002 24),Z6871,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u98 Z2148 98),Z7708,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2951 57),Z5120⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5773 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1390 91),Z7035,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2430,Z3262⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6090,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1598 91),(R Z7321 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2636,Z3577⟩,⟨⟨(R Z749 u16 16),Z6742,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7555,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2836,Z4178⟩,⟨⟨(R u22 Z1047 22),Z6900,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u44 Z2227 44),Z7775,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3029 91) 121),Z5333⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5819 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1430 91),Z7091,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2463,Z3291⟩,⟨⟨(R u10 Z483 10),Z6370,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u98 Z1754 98),Z7364,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2674,Z3665⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z6797,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u37 Z1974 37),(R Z7585 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2887,Z4610⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),Z6954,(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u37 Z2290 37),Z7809,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z3112 57),(R Z5379 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z5869 u56 56),Z141,Z141⟩,⟨Z1507,Z7125,Z1507,Z1507⟩,(R u121 Z2529 121),Z3339⟩,⟨⟨Z643,Z6530,Z643,Z643⟩,⟨(R Z1814 u97 97),(R Z7492 u85 85),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u37 Z2703 37),Z3750⟩,⟨⟨Z925,Z6831,Z925,Z925⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z7620 u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2930 121),(R Z5019 u36 36)⟩,⟨⟨(R u24 (R u22 Z1202 22) 24),Z6986,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R Z2354 u38 38),Z7842,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3184,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5747 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z1377 27),Z7023,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2394,Z3219⟩,⟨⟨(R Z298 u86 86),Z6048,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u27 Z1560 27),Z7164,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2589,Z3415⟩,⟨⟨(R u80 Z701 80),Z6723,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u101 Z1892 101),Z7536,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2801 u86 86),Z3879⟩,⟨⟨Z1019,Z6881,Z1019,Z1019⟩,⟨(R u44 Z2172 44),Z7722,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2975 121),(R Z5152 u36 36)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5779 u36 36) u56 56),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u27 Z1395 27),Z7059,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2434,Z3267⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6098,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1629 u16 16),(R Z7328 u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2644,Z3614⟩,⟨⟨(R u80 Z754 80),Z6765,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1940 101),Z7559,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2842,(R Z4298 u56 56)⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),Z6923,(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u44 Z2235 44),Z7788,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3052,Z5339⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5839 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1476,(R Z7098 u85 85),Z1476,Z1476⟩,(R u80 Z2470 80),Z3295⟩,⟨⟨(R u91 Z548 91),Z6388,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7373,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2680,Z3692⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z6802,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1995 101),(R Z7599 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2893,(R Z4710 u56 56)⟩,⟨⟨Z1148,Z6958,Z1148,Z1148⟩,⟨(R u101 Z2310 101),Z7813,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121),Z5390⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5956,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1513,Z7140,Z1513,Z1513⟩,Z2554,Z3353⟩,⟨⟨Z668,Z6596,Z668,Z668⟩,⟨(R u98 Z1847 98),(R Z7497 u85 85),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u37 Z2720 37),Z3789⟩,⟨⟨Z933,Z6836,Z933,Z933⟩,⟨(R u72 Z2057 72),(R Z7625 u85 85),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u121 Z2934 121),Z5029⟩,⟨⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z6990,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2361,Z7849,Z2361,Z2361⟩,Z3192,(R Z5568 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5761 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1381 91),Z7027,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2407,Z3240⟩,⟨⟨(R Z324 u8 8),Z6066,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1580 91),Z7168,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2604,Z3443⟩,⟨⟨(R u80 Z712 80),Z6728,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u101 Z1897 101),Z7541,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2805 u86 86),Z3890⟩,⟨⟨Z1031,Z6890,Z1031,Z1031⟩,⟨Z2211,Z7729,Z2211,Z2211⟩,(R u121 Z2979 121),(R Z5183 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5785 u36 36) u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1421 91),Z7064,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2438,Z3274⟩,⟨⟨(R u65 Z443 65),Z6114,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u80 Z1648 80),Z7344,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2649,Z3620⟩,⟨⟨(R u80 Z759 80),Z6773,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u37 Z1960 37),Z7564,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2852,(R Z4538 u56 56)⟩,⟨⟨(R u22 Z1102 22),Z6928,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7795,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R Z3099 u108 108),(R Z5359 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5849 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1496,(R Z7103 u85 85),Z1496,Z1496⟩,(R u80 Z2477 80),Z3312⟩,⟨⟨(R u91 Z558 91),(R Z6416 u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1787 u36 36),Z7385,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2686,Z3727⟩,⟨⟨Z830,(R Z6809 u85 85),Z830,Z830⟩,⟨(R u101 Z1999 101),(R Z7604 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2902,(R Z4969 u36 36)⟩,⟨⟨Z1164,(R Z6965 u85 85),Z1164,Z1164⟩,⟨(R u101 Z2317 101),Z7817,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3144 121),(R Z5399 u56 56)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5968,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1530,Z7146,Z1530,Z1530⟩,(R u98 Z2573 98),Z3372⟩,⟨⟨(R u10 Z676 10),Z6618,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1854,Z7513,Z1854,Z1854⟩,(R u101 Z2734 101),Z3818⟩,⟨⟨(R u91 Z967 91),Z6852,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2096 121),(R Z7630 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2938 121),Z5041⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7004,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2367,Z3197,(R Z5594 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5769 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1385 91),Z7031,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2416,Z3257⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6082,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1591 91),Z7312,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2626,Z3570⟩,⟨⟨Z724,Z6734,Z724,Z724⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7545,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R Z2829 u56 56),Z4110⟩,⟨⟨(R Z1038 u88 88),Z6896,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2220 u108 108),Z7770,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3003 27) 57),(R Z5204 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5798 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1425 91),Z7086,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u44 Z2446 44),Z3283⟩,⟨⟨(R u10 Z471 10),Z6158,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7349,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2670 u36 36) u56 56),Z3649⟩,⟨⟨Z776,Z6777,Z776,Z776⟩,⟨(R u37 Z1970 37),(R Z7580 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2856,(R (R Z4574 u36 36) u56 56)⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),Z6948,(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7805,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z3103 u108 108),(R Z5375 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5853 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1501,Z7120,Z1501,Z1501⟩,(R u121 Z2516 121),Z3316⟩,⟨⟨(R u80 Z608 80),(R Z6440 u85 85),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1801,Z7394,Z1801,Z1801⟩,Z2697,Z3745⟩,⟨⟨(R u65 Z872 65),(R Z6815 u85 85),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7609 u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R Z2910 u88 88),(R Z5015 u36 36)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z6969 u85 85),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2329,Z7837,Z2329,Z2329⟩,Z3172,(R Z5404 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6014,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1545,Z7150,Z1545,Z1545⟩,(R u98 Z2579 98),Z3380⟩,⟨⟨Z680,Z6690,Z680,Z680⟩,⟨(R Z1869 u108 108),Z7518,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2753,Z3830⟩,⟨⟨(R u91 Z979 91),Z6859,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2109 121),Z7702,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2942 121),(R Z5078 u36 36)⟩,⟨⟨(R u10 Z1324 10),Z7008,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2374,Z3201,(R Z5643 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5734 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1356 u74 74),Z7014,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2380,Z3206⟩,⟨⟨Z247,Z6031,Z247,Z247⟩,⟨(R Z1552 u86 86),Z7161,(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2585,Z3388⟩,⟨⟨Z691,(R Z6718 u85 85),Z691,Z691⟩,⟨(R (R u37 Z1888 37) u38 38),Z7533,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2784,Z3866⟩,⟨⟨Z1005,Z6874,Z1005,Z1005⟩,⟨(R u98 Z2160 98),Z7709,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z2953 57),Z5127⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5774 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1391 91),Z7036,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2431,Z3263⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6091,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1606,(R Z7323 u85 85),Z1606,Z1606⟩,Z2639,Z3579⟩,⟨⟨(R u80 Z751 80),Z6744,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7556,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2837,(R Z4274 u36 36)⟩,⟨⟨Z1068,Z6918,Z1068,Z1068⟩,⟨(R u44 Z2229 44),Z7782,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5336 u56 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5820,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1447,Z7092,Z1447,Z1447⟩,Z2464,Z3292⟩,⟨⟨(R u10 Z484 10),Z6372,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7367,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2675,Z3689⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6798,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1985 101),(R Z7586 u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2888,(R Z4658 u56 56)⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),Z6955,(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u37 Z2291 37),Z7810,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3116 57),Z5382⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5870 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u22 Z1508 22),Z7127,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u121 Z2532 121),Z3341⟩,⟨⟨Z651,Z6532,Z651,Z651⟩,⟨(R Z1815 u97 97),(R Z7493 u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u37 Z2710 37),Z3754⟩,⟨⟨(R Z930 u86 86),Z6833,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z7621 u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2931 121),Z5021⟩,⟨⟨(R u24 (R u22 Z1203 22) 24),Z6987,(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R Z2355 u38 38),Z7843,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3186,Z5535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5748 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1378 91),Z7024,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2403,Z3221⟩,⟨⟨Z300,(R Z6049 u85 85),Z300,Z300⟩,⟨(R u27 Z1566 27),Z7165,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2594,Z3417⟩,⟨⟨Z705,Z6725,Z705,Z705⟩,⟨(R u101 Z1893 101),Z7537,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2802 u86 86),Z3882⟩,⟨⟨Z1025,Z6885,Z1025,Z1025⟩,⟨(R u44 Z2175 44),Z7724,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121),(R Z5154 u36 36)⟩⟩,⟨⟨⟨Z35,(R Z5780 u36 36),Z35,Z35⟩,⟨(R u27 Z1398 27),Z7060,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2435,Z3268⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z6100,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u80 Z1635 80),(R Z7329 u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2645,Z3615⟩,⟨⟨(R u80 Z755 80),(R Z6766 u85 85),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 Z1941 101),Z7560,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2845,Z4302⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),Z6924,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u44 Z2236 44),Z7789,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u44 Z3066 44),Z5345⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5843 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1483,(R Z7099 u85 85),Z1483,Z1483⟩,(R u80 Z2471 80),Z3296⟩,⟨⟨(R u91 Z550 91),Z6390,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7374,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2681,Z3694⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z6803,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1996 101),(R Z7601 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2896,(R Z4714 u56 56)⟩,⟨⟨(R u24 Z1151 24),(R Z6960 u85 85),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u101 Z2311 101),Z7814,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3138 121),Z5394⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5958,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u22 Z1514 22),Z7141,(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2568,Z3355⟩,⟨⟨Z669,Z6610,Z669,Z669⟩,⟨(R u98 Z1848 98),(R Z7498 u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2722,Z3793⟩,⟨⟨(R Z934 u86 86),Z6838,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2058,(R Z7627 u85 85),Z2058,Z2058⟩,(R u121 Z2935 121),Z5033⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6991,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2362,Z3193,(R Z5581 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5763 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z1382 91),Z7028,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2409,Z3245⟩,⟨⟨Z326,Z6068,Z326,Z326⟩,⟨(R u91 Z1584 91),Z7170,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2619,Z3465⟩,⟨⟨(R u80 Z713 80),Z6729,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 Z1901 101),Z7542,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2806,Z3891⟩,⟨⟨Z1035,Z6892,Z1035,Z1035⟩,⟨Z2214,Z7730,Z2214,Z2214⟩,(R u121 Z2980 121),(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5786 u36 36),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z1422 91),Z7065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2440 44),Z3276⟩,⟨⟨(R u65 Z450 65),(R Z6118 u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u80 Z1651 80),Z7345,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2651,Z3642⟩,⟨⟨(R u80 Z760 80),Z6774,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 Z1961 37),Z7565,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2853,(R Z4539 u56 56)⟩,⟨⟨(R u22 Z1103 22),Z6929,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7796,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3100,Z5362⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5850,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1498 u85 85),(R Z7104 u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u80 Z2481 80),Z3313⟩,⟨⟨Z565,(R Z6418 u85 85),Z565,Z565⟩,⟨(R Z1788 u36 36),Z7386,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2688,Z3729⟩,⟨⟨(R u1 Z836 1),(R Z6810 u85 85),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z2000 101),(R Z7606 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2907 u88 88),Z5011⟩,⟨⟨Z1193,(R Z6966 u85 85),Z1193,Z1193⟩,⟨(R u101 Z2320 101),Z7834,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121),Z5400⟩⟩,⟨⟨⟨Z191,Z5974,Z191,Z191⟩,⟨Z1533,Z7147,Z1533,Z1533⟩,Z2574,Z3373⟩,⟨⟨(R u10 Z677 10),Z6620,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u98 Z1856 98),Z7514,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u101 Z2738 101),Z3822⟩,⟨⟨(R u91 Z971 91),Z6853,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2100 121),(R Z7631 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2939 121),(R Z5052 u56 56)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7005,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2368,Z3198,(R Z5604 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5770 u36 36) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1387 91),Z7032,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2420,Z3258⟩,⟨⟨(R u72 Z383 72),Z6084,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1592 91),Z7314,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2630,Z3572⟩,⟨⟨Z739,(R Z6735 u85 85),Z739,Z739⟩,⟨(R u101 (R u98 Z1932 98) 101),Z7552,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R Z2830 u56 56),Z4154⟩,⟨⟨(R Z1040 u88 88),Z6897,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2221 u108 108),Z7771,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z5273 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5799,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z1427 91),Z7087,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u44 Z2447 44),(R Z3285 u56 56)⟩,⟨⟨(R u10 Z472 10),Z6164,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u98 Z1750 98),Z7350,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R Z2671 u36 36),Z3651⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z6778,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1971 37),(R Z7582 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2857,(R (R Z4575 u36 36) u56 56)⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),Z6950,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2276,Z7806,Z2276,Z2276⟩,Z3105,(R Z5376 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5857 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1502 22),Z7122,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u121 Z2519 121),Z3317⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z6444 u85 85),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1811,Z7395,Z1811,Z1811⟩,Z2698,Z3746⟩,⟨⟨(R Z878 u85 85),(R Z6816 u85 85),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7610 u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2911 u88 88),(R Z5016 u36 36)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z6970 u85 85),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2350 u38 38),Z7838,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3174,(R Z5408 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z6016,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1547 u86 86),Z7151,(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2580,Z3382⟩,⟨⟨Z681,Z6693,Z681,Z681⟩,⟨(R u37 Z1879 37),Z7519,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2758,Z3835⟩,⟨⟨(R u91 Z980 91),Z6860,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2112 u97 97),Z7703,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2943 121),(R Z5084 u56 56)⟩,⟨⟨Z1329,Z7010,Z1329,Z1329⟩,Z2376,Z3202,(R Z5648 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5736,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1357 u74 74),Z7015,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2381,Z3207⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z6032,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1554 27),Z7162,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u98 Z2586 98),Z3390⟩,⟨⟨(R u80 Z699 80),Z6720,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u101 Z1889 101),Z7534,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2790,Z3868⟩,⟨⟨(R u24 Z1008 24),Z6878,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7711,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2973 121),Z5131⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5775 u36 36) u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1392 91),Z7054,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2432,Z3264⟩,⟨⟨(R u72 Z392 72),Z6092,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u24 Z1621 24),(R Z7324 u85 85),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2641,Z3591⟩,⟨⟨(R u80 Z752 80),Z6745,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7557,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z2839,Z4278⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R Z6919 u85 85),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u44 Z2230 44),Z7784,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3040 91) 121),Z5337⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5833 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1455,Z7094,Z1455,Z1455⟩,(R u80 Z2465 80),Z3293⟩,⟨⟨(R u10 Z485 10),Z6380,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7371,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2676,Z3690⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6800,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1986 101),(R Z7587 u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2890,(R Z4659 u56 56)⟩,⟨⟨(R u22 Z1112 22),Z6956,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z2304 101),Z7811,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121),Z5383⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5871 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1510,Z7137,Z1510,Z1510⟩,(R Z2537 u97 97),Z3351⟩,⟨⟨Z665,Z6570,Z665,Z665⟩,⟨(R Z1817 u97 97),(R Z7495 u85 85),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u37 Z2716 37),Z3756⟩,⟨⟨(R Z931 u86 86),Z6834,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u72 Z2055 72),(R Z7622 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2932 121),Z5022⟩,⟨⟨(R u24 Z1206 24),Z6988,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2356,Z7846,Z2356,Z2356⟩,Z3187,(R Z5544 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5749 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1379 91),Z7025,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2404,Z3233⟩,⟨⟨(R Z322 u8 8),(R Z6050 u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1570 27),Z7166,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2597,Z3420⟩,⟨⟨Z707,Z6726,Z707,Z707⟩,⟨(R u101 Z1895 101),Z7538,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2803 u86 86),Z3883⟩,⟨⟨Z1029,Z6887,Z1029,Z1029⟩,⟨(R u44 Z2179 44),Z7726,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2977 121),(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5783 u36 36) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1400 27),Z7062,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u44 Z2436 44),Z3270⟩,⟨⟨Z406,Z6106,Z406,Z406⟩,⟨(R u80 Z1642 80),(R Z7330 u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2646,Z3618⟩,⟨⟨(R u80 Z757 80),Z6768,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1958,Z7561,Z1958,Z1958⟩,Z2847,(R Z4406 u56 56)⟩,⟨⟨(R u22 Z1100 22),Z6926,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u44 Z2239 44),Z7791,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u44 Z3069 44),(R Z5348 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5847 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1494 u85 85),(R Z7101 u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2475,Z3303⟩,⟨⟨(R u91 Z554 91),Z6394,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1765,Z7375,Z1765,Z1765⟩,Z2682,Z3696⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6804,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1997 101),(R Z7602 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2897,(R Z4942 u36 36)⟩,⟨⟨(R u24 Z1152 24),(R Z6962 u85 85),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u101 Z2313 101),Z7815,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121),Z5397⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5960,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u22 Z1517 22),Z7142,(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u98 Z2570 98),Z3357⟩,⟨⟨Z670,Z6612,Z670,Z670⟩,⟨Z1850,(R Z7499 u85 85),Z1850,Z1850⟩,(R u101 Z2729 101),Z3799⟩,⟨⟨(R Z935 u86 86),Z6850,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z2086,(R Z7628 u85 85),Z2086,Z2086⟩,(R u121 Z2936 121),(R Z5038 u56 56)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7001,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2365,Z3194,(R Z5582 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5764 u36 36) u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1383 91),Z7029,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2411,Z3247⟩,⟨⟨Z352,Z6070,Z352,Z352⟩,⟨(R u91 Z1586 91),(R Z7307 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2621,Z3519⟩,⟨⟨Z717,Z6730,Z717,Z717⟩,⟨(R u101 Z1902 101),Z7543,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2817,Z4086⟩,⟨⟨(R Z1036 u88 88),Z6893,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2217 u108 108),Z7731,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2981 121),(R Z5188 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1423 91),Z7067,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2441 44),Z3277⟩,⟨⟨(R Z455 u74 74),(R Z6120 u85 85),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1654 u88 88),Z7347,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2656,Z3645⟩,⟨⟨Z765,Z6775,Z765,Z765⟩,⟨(R u37 Z1962 37),Z7566,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2854,(R Z4562 u36 36)⟩,⟨⟨(R u22 Z1104 22),Z6931,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z7803,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R Z3101 u108 108),Z5366⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5851,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1499 u85 85),(R Z7105 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2482 u108 108),Z3314⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z6434 u85 85),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1799,Z7389,Z1799,Z1799⟩,Z2692,Z3742⟩,⟨⟨(R u65 Z859 65),(R Z6812 u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z2009,(R Z7607 u85 85),Z2009,Z2009⟩,(R Z2908 u88 88),(R Z5013 u36 36)⟩,⟨⟨Z1194,(R Z6967 u85 85),Z1194,Z1194⟩,⟨(R u101 Z2322 101),Z7835,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155,Z5401⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5978 u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1539,Z7148,Z1539,Z1539⟩,(R u98 Z2577 98),Z3375⟩,⟨⟨(R u10 Z678 10),Z6622,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u98 Z1857 98),Z7516,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u101 Z2740 101),Z3823⟩,⟨⟨(R u91 Z973 91),Z6854,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2102 121),Z7697,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121),(R Z5053 u56 56)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7006,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2369,Z3199,(R (R Z5613 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5771 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1388 91),Z7033,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2421,Z3259⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6086,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1596 91),Z7316,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2632,Z3574⟩,⟨⟨Z742,Z6737,Z742,Z742⟩,⟨(R u101 Z1933 101),Z7553,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z2831 u56 56),Z4158⟩,⟨⟨(R Z1041 u88 88),Z6898,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z2224 44),Z7773,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z5294 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5813 u56 56),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z1428 91),Z7089,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2449,(R Z3289 u56 56)⟩,⟨⟨(R u10 Z481 10),(R Z6350 u85 85),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u98 Z1752 98),Z7352,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R Z2672 u36 36) u56 56),Z3661⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z6793 u85 85),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1972 37),(R Z7583 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2858,(R Z4578 u36 36)⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),Z6951,(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u37 Z2278 37),Z7807,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3106 57),(R Z5377 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5863 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1504,Z7123,Z1504,Z1504⟩,(R u121 Z2523 121),Z3319⟩,⟨⟨Z640,Z6522,Z640,Z640⟩,⟨(R Z1812 u97 97),Z7396,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2699,Z3747⟩,⟨⟨Z883,(R Z6817 u85 85),Z883,Z883⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z7611 u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2915 57),(R (R Z5017 u36 36) u56 56)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z6983,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2351 u38 38),Z7840,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3180,(R Z5412 u56 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6018,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1548 u86 86),Z7158,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u98 Z2581 98),Z3384⟩,⟨⟨(R u10 Z688 10),Z6713,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u37 Z1880 37),Z7520,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u22 Z2762 22),Z3841⟩,⟨⟨Z989,Z6861,Z989,Z989⟩,⟨Z2117,Z7704,Z2117,Z2117⟩,(R u121 Z2944 121),Z5115⟩,⟨⟨Z1344,Z7011,Z1344,Z1344⟩,Z2377,Z3203,(R Z5659 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5743 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1358 u74 74),Z7022,(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2382,Z3211⟩,⟨⟨(R u72 Z284 72),Z6046,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u27 Z1559 27),Z7163,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u98 Z2587 98),Z3413⟩,⟨⟨(R u80 Z700 80),Z6722,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u101 Z1891 101),Z7535,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2800,Z3875⟩,⟨⟨Z1018,Z6879,Z1018,Z1018⟩,⟨Z2170,Z7720,Z2170,Z2170⟩,(R u121 Z2974 121),(R Z5144 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5776 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1393 91),Z7057,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2433,Z3265⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6094,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u24 Z1624 24),(R Z7326 u85 85),(R u24 Z1624 24),(R u24 Z1624 24)⟩,Z2642,Z3613⟩,⟨⟨(R u80 Z753 80),Z6746,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1939 101),Z7558,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2841,Z4286⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),Z6921,(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u44 Z2233 44),Z7785,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3041 91) 121),Z5338⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5834 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1469,(R Z7096 u85 85),Z1469,Z1469⟩,Z2469,Z3294⟩,⟨⟨(R u27 Z518 27),Z6386,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7372,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2679,Z3691⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6801,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 Z1987 101),(R Z7597 u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2891,Z4662⟩,⟨⟨(R u22 Z1114 22),Z6957,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z2307 101),Z7812,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121),Z5387⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5954,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u22 Z1511 22),Z7139,(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2541,Z3352⟩,⟨⟨Z666,Z6572,Z666,Z666⟩,⟨(R u98 Z1845 98),(R Z7496 u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u37 Z2719 37),Z3763⟩,⟨⟨(R Z932 u86 86),Z6835,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u72 Z2056 72),(R Z7624 u85 85),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z2933 121),Z5026⟩,⟨⟨(R u24 (R u22 Z1212 22) 24),Z6989,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2358,Z7847,Z2358,Z2358⟩,Z3188,(R (R Z5547 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5758 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1380 91),Z7026,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2406,Z3239⟩,⟨⟨(R Z323 u8 8),(R Z6052 u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1572 27),Z7167,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2600,Z3441⟩,⟨⟨(R u80 Z711 80),Z6727,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u101 Z1896 101),Z7540,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2804 u86 86),Z3887⟩,⟨⟨Z1030,(R Z6888 u85 85),Z1030,Z1030⟩,⟨Z2207,Z7728,Z2207,Z2207⟩,(R u121 Z2978 121),(R Z5179 u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z5784 u36 36) u56 56),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u27 Z1404 27),Z7063,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2437,Z3271⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6108,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u80 Z1644 80),(R Z7331 u85 85),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2647,Z3619⟩,⟨⟨(R u80 Z758 80),Z6770,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u37 Z1959 37),Z7562,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2850,Z4486⟩,⟨⟨(R u22 Z1101 22),Z6927,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u44 Z2242 44),Z7794,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u44 Z3072 44),Z5356⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5848 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1495 u85 85),(R Z7102 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u80 Z2476 80),Z3311⟩,⟨⟨(R u91 Z557 91),Z6398,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1786 u36 36),Z7384,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2684,Z3697⟩,⟨⟨(R u80 Z826 80),(R Z6807 u85 85),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1998 101),(R Z7603 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2899,(R Z4948 u56 56)⟩,⟨⟨(R u24 Z1158 24),(R Z6963 u85 85),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2316 101),Z7816,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121),Z5398⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5966,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1519,Z7144,Z1519,Z1519⟩,Z2571,Z3359⟩,⟨⟨Z671,Z6614,Z671,Z671⟩,⟨Z1851,(R Z7500 u85 85),Z1851,Z1851⟩,(R u101 Z2732 101),Z3803⟩,⟨⟨(R u27 Z945 27),Z6851,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2093 121),(R Z7629 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2937 121),Z5039⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7003,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2366,Z3195,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5765 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1384 91),Z7030,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2414,Z3251⟩,⟨⟨(R u72 Z380 72),Z6072,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1590 91),Z7309,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2623,Z3550⟩,⟨⟨(R Z722 u74 74),Z6732,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u101 Z1903 101),Z7544,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2827 u56 56),Z4094⟩,⟨⟨(R Z1037 u88 88),Z6895,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2219 u108 108),Z7732,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2982 121),(R Z5189 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5793,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z1424 91),(R Z7082 u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2443,Z3280⟩,⟨⟨(R u10 Z460 10),Z6152,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7348,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2662,Z3647⟩,⟨⟨Z770,Z6776,Z770,Z770⟩,⟨(R u37 Z1969 37),(R Z7579 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2855,(R (R Z4573 u36 36) u56 56)⟩,⟨⟨(R u22 Z1105 22),(R Z6946 u85 85),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7804,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R Z3102 u108 108),(R Z5369 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1500,Z7119,Z1500,Z1500⟩,(R u57 Z2493 57),Z3315⟩,⟨⟨(R u80 Z596 80),(R Z6438 u85 85),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1800,Z7392,Z1800,Z1800⟩,Z2695,Z3743⟩,⟨⟨(R u65 Z866 65),(R Z6814 u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z2011,(R Z7608 u85 85),Z2011,Z2011⟩,(R Z2909 u88 88),(R Z5014 u36 36)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z6968 u85 85),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2325,Z7836,Z2325,Z2325⟩,Z3158,Z5402⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5996,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1542,Z7149,Z1542,Z1542⟩,Z2578,Z3376⟩,⟨⟨Z679,Z6624,Z679,Z679⟩,⟨(R u98 Z1860 98),Z7517,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2748 u85 85),Z3824⟩,⟨⟨(R u91 Z977 91),Z6857,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2106 121),Z7699,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2941 121),Z5074⟩,⟨⟨Z1307,Z7007,Z1307,Z1307⟩,Z2371,Z3200,(R Z5634 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5772 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1389 91),Z7034,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2429,Z3260⟩,⟨⟨(R u72 Z386 72),Z6089,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1597 91),Z7317,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2633,Z3575⟩,⟨⟨Z744,Z6740,Z744,Z744⟩,⟨(R u101 Z1934 101),Z7554,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2833,Z4162⟩,⟨⟨(R u22 Z1044 22),Z6899,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u44 Z2226 44),Z7774,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3015 27) 57),Z5327⟩⟩,⟨⟨⟨Z88,Z5817,Z88,Z88⟩,⟨(R u91 Z1429 91),Z7090,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2452 44),(R Z3290 u56 56)⟩,⟨⟨(R u10 Z482 10),Z6368,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u98 Z1753 98),Z7362,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R Z2673 u36 36) u56 56),Z3663⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6795,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1973 37),(R Z7584 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2886,Z4594⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),Z6953,(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u37 Z2285 37),Z7808,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3110 57),(R (R Z5378 u36 36) u56 56)⟩⟩,⟨⟨⟨Z139,(R Z5864 u56 56),Z139,Z139⟩,⟨(R u22 Z1505 22),Z7124,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u121 Z2525 121),Z3326⟩,⟨⟨Z642,Z6524,Z642,Z642⟩,⟨(R Z1813 u97 97),(R Z7490 u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2700,Z3749⟩,⟨⟨Z913,Z6830,Z913,Z913⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7618 u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2929 57),(R Z5018 u36 36)⟩,⟨⟨(R Z1199 u88 88),Z6984,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2353 u38 38),Z7841,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3182,(R Z5414 u56 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6029,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1549,Z7159,Z1549,Z1549⟩,(R u98 Z2583 98),Z3385⟩,⟨⟨(R u10 Z689 10),Z6715,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u37 Z1882 37),Z7521,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2780,Z3854⟩,⟨⟨(R u24 Z1001 24),Z6870,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7706,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2945 121),Z5116⟩,⟨⟨Z1351,Z7012,Z1351,Z1351⟩,Z2378,Z3204,(R Z5703 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23634 ok23634)
