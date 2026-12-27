import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s22651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135009370007896122) (lf 57349) (lf 57349)) (node (lf 7449485359) (lf 9298059827641410191404) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 882790195668746266) (lf 14698569875) (lf 14698569875)) (lf 70927023743041)) (node (node (lf 7379454317793767399558) (lf 139647305891952) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 9002857885867424759956) (lf 1144050653250650224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6778806309) (lf 3326269)) (node (node (lf 10404368998033204142098) (lf 6346382606463792283672) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 95509714830349899516968988) (lf 103363220307976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13429788193594314408036) (lf 3178881)) (node (node (lf 125906229469349) (lf 9371981903129110954012) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910847266882) (lf 10335535130) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7852433461) (lf 1134993976845107230))) (node (node (node (lf 1335431) (lf 1135014321366990912) (lf 1335431) (lf 1335431)) (node (lf 26941189365801) (lf 9371846808334429126708) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1071964470836428868) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 7600842271574581174410) (lf 900805697045331996) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 2023575) (lf 12013928496) (lf 2023575) (lf 2023575)) (lf 9003074083391570215076) (lf 3244363)) (node (node (lf 51131384569883) (lf 9298023787849274884120) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996946589) (lf 8707529810309797806088) (lf 103915996946589) (lf 103915996946589)) (lf 62129856897071) (lf 138548129915004)) (node (node (lf 11342766215) (lf 1026907583976079390) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 11811913776) (lf 1646665) (lf 1646665)) (lf 2089207) (lf 1035935127954047016))) (node (node (node (lf 10000343173) (lf 963886877818667092) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783081) (lf 9372062987713613070400) (lf 106114751783081) (lf 106114751783081)) (lf 16711852185) (lf 3277083)) (node (node (lf 46732801155093) (lf 837764098355052588) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 15972884590) (lf 12953526441) (lf 12953526441)) (lf 7584145481) (lf 3293535)) (node (node (lf 855771350710796430) (lf 9150341751067296202780) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 74775381377032) (lf 12953575599) (lf 12953575599)) (lf 62129856946225) (lf 1134990678310223896)) (node (node (lf 97318121808009) (lf 9298023796645367906344) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246157188972610) (lf 130855037943876) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 17114816731) (lf 107213927350316))) (node (node (node (lf 10134610055) (lf 125357412712548) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 1135017065582559304) (lf 1466531) (lf 1466531)) (lf 1567303803656110108) (lf 3326251)) (node (node (lf 5838725143) (lf 954873081829687368) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026797) (lf 107764152778820) (lf 35738222026797) (lf 35738222026797)) (lf 1925227) (lf 3309935)) (node (node (lf 11208532131) (lf 7084387479601361141788) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 90169885884436) (lf 106115557171377) (lf 106115557171377)) (lf 2023651) (lf 85771236016156)) (node (node (lf 7315234853) (lf 1144006672785473576) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 15972958318) (lf 6375989263) (lf 6375989263)) (lf 1139548161054703804) (lf 963869285632622644)))) (node (node (node (node (lf 286727) (lf 900827140743299136) (lf 286727) (lf 286727)) (node (lf 97318524477583) (lf 1116987273641852972) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327672045637) (lf 7305793455477668479024) (lf 64327672045637) (lf 64327672045637)) (lf 70926621089857)) (node (node (lf 1171471) (lf 1144050654123114616) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 16577003528) (lf 1564857) (lf 1564857)) (lf 59930162274341) (lf 3178821)) (node (node (lf 120407194837147) (lf 756688307798474776) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472891) (lf 9127575560) (lf 139101174472891) (lf 139101174472891)) (lf 13429788193594314358828) (lf 86871083409438)) (node (node (lf 6641602578041397330052) (lf 6862963501421172195358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565910645915652) (lf 96768029491236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712114357) (lf 878296496611885096))) (node (node (node (lf 1597579) (lf 963880280748900424) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 900825486107148352) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430036119) (lf 108857960136774) (lf 14430036119) (lf 14430036119)) (lf 3211535)) (node (node (lf 11879456905) (lf 1144000076923781148) (lf 11879456905) (lf 11879456905)) (node (lf 3825639465) (lf 13289021510) (lf 3825639465) (lf 3825639465)) (lf 131407143526599) (lf 3490133)) (node (node (lf 51131384569877) (lf 1116976278525575192) (lf 51131384569877) (lf 51131384569877)) (node (lf 7084401006900703232156) (lf 792708307382304776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 110621361578709332567638062) (lf 878287699444989976)) (node (node (lf 11745419399) (lf 6862963506918730334248) (lf 11745419399) (lf 11745419399)) (node (lf 4899512329) (lf 11812208688) (lf 4899512329) (lf 4899512329)) (lf 13872528070710259515448) (lf 1116999921246863400))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 954873079682203720) (lf 106114751766673) (lf 106114751766673)) (lf 16711753881) (lf 3244321)) (node (node (lf 99516339626131) (lf 1144008873016803372) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622825) (lf 882803942785318926) (lf 16711622825) (lf 16711622825)) (lf 6912811049) (lf 3309929)) (node (node (lf 104464276177038) (lf 7084324429206577840156) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819325087) (lf 84671925010446) (lf 12819325087) (lf 12819325087)) (lf 8657969261) (lf 711654512359882780)) (node (node (lf 828755251310133384) (lf 8486403086197690269736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695883) (lf 129755660517446) (lf 1695883) (lf 1695883)) (lf 9372081034554964132026) (lf 1144008872681259052))) (node (node (node (lf 13356032135) (lf 1144039662764933220) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 9372081006510169096264) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 69825364418591) (lf 3244337)) (node (node (lf 14429708439) (lf 125353990160484) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504349) (lf 135802974634054) (lf 33539064504349) (lf 33539064504349)) (lf 876643) (lf 3539315)) (node (node (lf 29140078370853) (lf 7822284264148849655836) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304816) (lf 108861583835156) (lf 106115624304816) (lf 106115624304816)) (lf 2056371) (lf 1134992877333479452)) (node (node (lf 59927477755949) (lf 783720900679024684) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695887) (lf 8781532962685419290638) (lf 1695887) (lf 1695887)) (lf 139104597409980) (lf 98965375549492)))) (node (node (node (node (lf 9518817198302440767492) (lf 1026926277485690944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 131403384938639) (lf 9372080991117006307372) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 882802292578353200) (lf 14295916741) (lf 14295916741)) (lf 3318163)) (node (node (lf 1216014783430770703) (lf 702645114417414168) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564851) (lf 12013649934) (lf 1564851) (lf 1564851)) (lf 134706081079493) (lf 3293509)) (node (node (lf 8043492070650799079562) (lf 9371720692151699734552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021037) (lf 5460875831733246869512) (lf 139100906021037) (lf 139100906021037)) (lf 139104127590573) (lf 107214061830190)) (node (node (lf 8412526040113556504708) (lf 7379481342685233922078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 11006607396) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443547861) (lf 878304193193394216))) (node (node (node (lf 7158066364012550996100) (lf 109960491827272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215908654132681343016) (lf 954868681635692608) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761481) (lf 129750962896988) (lf 1761481) (lf 1761481)) (lf 3326223)) (node (node (lf 82814444134824463330082835) (lf 86871083188254) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543129) (lf 1466462) (lf 4362543129) (lf 4362543129)) (lf 1108012517094375590) (lf 3195229)) (node (node (lf 12617752724) (lf 7379409283991684235292) (lf 12617752724) (lf 12617752724)) (node (lf 9298023808193998979228) (lf 8707745983091911983112) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 140203773452463) (lf 900803497686532120)) (node (node (lf 2751782921) (lf 9150359772062875484200) (lf 2751782921) (lf 2751782921)) (node (lf 1646791) (lf 12617236540) (lf 1646791) (lf 1646791)) (lf 8389615723) (lf 1144021519011135528))) (node (node (node (lf 1006706695) (lf 1026938372113596502) (lf 1006706695) (lf 1006706695)) (node (lf 864788446912544912) (lf 1026930673720262728) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241869851) (lf 3195173)) (node (node (lf 6641530511650192507012) (lf 1135006071808557108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550665754) (lf 98416223567892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121000009) (lf 3260781)) (node (node (lf 4362330137) (lf 783712104586002460) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 107761669537806) (lf 17114325151) (lf 17114325151)) (lf 1007699) (lf 878300893853155356)) (node (node (lf 7181033517) (lf 954855487496159272) (lf 7181033517) (lf 7181033517)) (node (lf 1794187) (lf 15838576732) (lf 1794187) (lf 1794187)) (lf 70926889492541) (lf 1116999921649516590))) (node (node (node (lf 9740205143286557491204) (lf 1117019164512288870) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103916265447573) (lf 1035953266137808996) (lf 103916265447573) (lf 103916265447573)) (lf 12913288357382577569822) (lf 3375413)) (node (node (lf 10268893333) (lf 1117019161089736806) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977645) (lf 12013535326) (lf 35738221977645) (lf 35738221977645)) (lf 16846266603) (lf 3539321)) (node (node (lf 88255274414894044227608610) (lf 864776897878818844) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 130851816718356) (lf 581699) (lf 581699)) (lf 9224480056518695862450) (lf 756691608145297438)) (node (node (lf 130304812916909) (lf 7084387488397454164012) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695945) (lf 7231862348601457147924) (lf 1695945) (lf 1695945)) (lf 1148555360443678910) (lf 1135006071473012788)))) (node (node (node (node (lf 1335429) (lf 107215269527616) (lf 1335429) (lf 1335429)) (node (lf 1071953480082833550) (lf 7084387492795500675124) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443416725) (lf 8707755023276515573828) (lf 16443416725) (lf 16443416725)) (lf 3383707)) (node (node (lf 96217938927759) (lf 756690508969213980) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564823) (lf 12013748250) (lf 1564823) (lf 1564823)) (lf 1099008066820260036) (lf 3227975)) (node (node (lf 1946378261) (lf 7084360455804573614104) (lf 1946378261) (lf 1946378261)) (node (lf 139101174472885) (lf 6493920521460625080328) (lf 139101174472885) (lf 139101174472885)) (lf 1135037413930598572) (lf 126456924602470)) (node (node (lf 6912548903) (lf 9150449838557864919070) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 11006902308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 991351) (lf 900827139132686376))) (node (node (node (lf 4630585349) (lf 1135017070347386952) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333661736) (lf 1116998268758130752) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1745097) (lf 3375385)) (node (node (lf 14161240211) (lf 1116985076229275688) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 15838666860) (lf 12953526453) (lf 12953526453)) (lf 8121016421) (lf 3342685)) (node (node (lf 6375596047) (lf 7084306414808068325404) (lf 6375596047) (lf 6375596047)) (node (lf 4228341807) (lf 8781541966586139164680) (lf 4228341807) (lf 4228341807)) (lf 1144045712696787118) (lf 1026904287253135384)) (node (node (lf 2751766537) (lf 837761897184313384) (lf 2751766537) (lf 2751766537)) (node (lf 13490495625) (lf 108864805060676) (lf 13490495625) (lf 13490495625)) (lf 16980599019) (lf 878307491996762156))) (node (node (node (lf 9597689991) (lf 1135024766928781398) (lf 9597689991) (lf 9597689991)) (node (lf 483379) (lf 1035937872975020104) (lf 483379) (lf 483379)) (lf 137453652033690) (lf 3162411)) (node (node (lf 7822230220957683957892) (lf 105562780860480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126003273486450842) (lf 1112496871911751728) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8121098281) (lf 3211631)) (node (node (lf 158333969612828) (lf 7896017197248293535772) (lf 158333969612828) (lf 158333969612828)) (node (lf 8657575997) (lf 129751902421006) (lf 8657575997) (lf 8657575997)) (lf 2007267) (lf 954848892238331932)) (node (node (lf 3288703013) (lf 1035920280788975656) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 15972810846) (lf 6375989319) (lf 6375989319)) (lf 114852675792889672658288700) (lf 878304193998700596))) (node (node (node (lf 9740205152083657170948) (lf 136352529055856) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134702859460757) (lf 1117019159479058534) (lf 134702859460757) (lf 134702859460757)) (lf 15772475619) (lf 3359031)) (node (node (lf 12416393353) (lf 139647641436272) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 81372987424776) (lf 68723839311901) (lf 68723839311901)) (lf 68727060930661) (lf 3391869)) (node (node (lf 88255274414894044227608580) (lf 9150485866255372320796) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 103364428267546) (lf 1859779) (lf 1859779)) (lf 8389566565) (lf 86870747643934)) (node (node (lf 129754989985965) (lf 864785693971841068) (lf 129754989985965) (lf 129754989985965)) (node (lf 5839167571) (lf 8707745989688981749780) (lf 5839167571) (lf 5839167571)) (lf 70927023841393) (lf 102263910432826))))) (node (node (node (node (node (lf 155653) (lf 1144016569262653498) (lf 155653) (lf 155653)) (node (lf 61026184060943) (lf 9371846803936382615596) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 891797394923503642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926889590897)) (node (node (lf 7379454317793767399556) (lf 139651063988336) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 9002839869819446395028) (lf 1144052852273938544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315693637) (lf 3350935)) (node (node (lf 10404369013426501156891) (lf 7084252369413516525592) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 107761266884616) (lf 106115557187765) (lf 106115557187765)) (lf 13429734148749317144620) (lf 3309953)) (node (node (lf 125905424130181) (lf 1116978477548830748) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953868501719538221060) (lf 129752707727386) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16980582645) (lf 1135014319085289502))) (node (node (node (lf 1597575) (lf 1144019867797536832) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 1035926877858742324) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672278) (lf 107760730210372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293449)) (node (node (lf 7600842271574514024582) (lf 1026906486611935260) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9076653869361316282518) (lf 16577331248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1099008066820014244) (lf 3260747)) (node (node (lf 4093878293) (lf 9371810764144247308312) (lf 4093878293) (lf 4093878293)) (node (lf 139100905971885) (lf 7231817306008113594376) (lf 139100905971885) (lf 139100905971885)) (lf 69826572574767) (lf 138551552508028)) (node (node (lf 15503532199) (lf 1134993975838375966) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 11811930160) (lf 4899528773) (lf 4899528773)) (lf 2023655) (lf 92368305782824))) (node (node (node (lf 11074084997) (lf 1026937272601968724) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783057) (lf 9372081002112122585152) (lf 106114751783057) (lf 106114751783057)) (lf 2040009) (lf 3326235)) (node (node (lf 46732801187861) (lf 864785696119324716) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 16577839214) (lf 12953526425) (lf 12953526425)) (lf 7584145449) (lf 3318163)) (node (node (lf 87421510402190) (lf 9297915703657241051164) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953575583) (lf 1062924286098653192) (lf 12953575583) (lf 12953575583)) (lf 8657969263) (lf 1135014318682636312)) (node (node (lf 101716168319113) (lf 9371810772940340330536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 13154385988) (lf 1695939) (lf 1695939)) (lf 17114816699) (lf 1116999921515298860))) (node (node (node (lf 11208351879) (lf 1117018061242564708) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 1144024264971518024) (lf 1466515) (lf 1466515)) (lf 1567320846287716380) (lf 3440943)) (node (node (lf 10671562903) (lf 963880281084444744) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026781) (lf 1071964475467087940) (lf 35738222026781) (lf 35738222026781)) (lf 7449976939) (lf 3342703)) (node (node (lf 15235063971) (lf 837755300114546716) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118384) (lf 96766955749396) (lf 869299194305118384) (lf 869299194305118384)) (lf 2023603) (lf 107212853608476)) (node (node (lf 7315365933) (lf 9298275998224501112872) (lf 7315365933) (lf 7315365933)) (node (lf 7449731087) (lf 6493947546356924235790) (lf 7449731087) (lf 7449731087)) (lf 139105000128700) (lf 1026919680415924276)))) (node (node (node (node (lf 548871) (lf 954868683447631936) (lf 548871) (lf 548871)) (node (lf 105015240155279) (lf 1135001672419770412) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995510293) (lf 882802290162434096) (lf 51132995510293) (lf 51132995510293)) (lf 14167680482238421401664)) (node (node (lf 1215997190170861574) (lf 1144050657881211000) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515687) (lf 882803942382665736) (lf 1515687) (lf 1515687)) (lf 130307497681093) (lf 3195205)) (node (node (lf 102815008776339) (lf 6641602569237720039448) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399665325) (lf 129751499767816) (lf 103916399665325) (lf 103916399665325)) (lf 139104127639781) (lf 107212988088350)) (node (node (lf 8412526040113757855906) (lf 7379472335485979164702) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276696404162) (lf 103365099356196) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16980549861) (lf 878297596123529256))) (node (node (node (lf 1335443) (lf 1026930675532202056) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 9150485886046581620800) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761493) (lf 1062958370959097926) (lf 1761493) (lf 1761493)) (lf 3244303)) (node (node (lf 96766755192968) (lf 756691608480841758) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825639449) (lf 16577511494) (lf 3825639449) (lf 3825639449)) (lf 131407143297191) (lf 3359063)) (node (node (lf 103914386186389) (lf 1134990677303492632) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697964) (lf 7305793433487435923464) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 110621361578709332299202606) (lf 711652313336627224)) (node (node (lf 15503581351) (lf 7084324435803647606824) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 107764756545596) (lf 13490512069) (lf 13490512069)) (lf 16712114361) (lf 1134999474403246120))) (node (node (node (lf 13221798021) (lf 1117009268907638868) (lf 13221798021) (lf 13221798021)) (node (lf 106114751733905) (lf 9371900862525073948744) (lf 106114751733905) (lf 106114751733905)) (lf 1117010369560772760) (lf 3277089)) (node (node (lf 117110136283283) (lf 837768496401563700) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622809) (lf 98415820914702) (lf 16711622809) (lf 16711622809)) (lf 8121098341) (lf 3178861)) (node (node (lf 855771350710796430) (lf 7379472334386467536924) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 90169483231246) (lf 17114325179) (lf 17114325179)) (lf 7584194609) (lf 756690508633669660)) (node (node (lf 828759099802173576) (lf 900812291967615016) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794243) (lf 130855172161606) (lf 1794243) (lf 1794243)) (lf 2072701) (lf 1144021519279570988))) (node (node (node (lf 1122313) (lf 126453166243942) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1026937270790029396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 69825364353055) (lf 3260721)) (node (node (lf 1253401) (lf 1117018061578109028) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 12013256796) (lf 68723570860085) (lf 68723570860085)) (lf 1007723) (lf 3252619)) (node (node (lf 55528357437477) (lf 7896071240443822080028) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624272048) (lf 9932865556) (lf 106115624272048) (lf 106115624272048)) (lf 1859795) (lf 1135014318951071772)) (node (node (lf 59927477723173) (lf 6862999537914772619308) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714439) (lf 6493947549655459119124) (lf 16040714439) (lf 16040714439)) (lf 2089087) (lf 107214464221236)))) (node (node (node (node (lf 1106053) (lf 1026927930309902400) (lf 1106053) (lf 1106053)) (node (lf 131404458745999) (lf 900815590502498350) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916693) (lf 882808887232200764) (lf 14295916693) (lf 14295916693)) (lf 3416479)) (node (node (lf 9961593105864873598982) (lf 864774701003046936) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1466535) (lf 16577052686) (lf 1466535) (lf 1466535)) (lf 134706081079461) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 9150368770466037219352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 639585920185647112) (lf 139100906021021) (lf 139100906021021)) (lf 138554371817700) (lf 102264246198330)) (node (node (lf 8412526040113757855876) (lf 8486285987109820284958) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 11006623780) (lf 1630279) (lf 1630279)) (lf 16443547829) (lf 864783496760524840))) (node (node (node (lf 1089541) (lf 109964249923656) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795126824) (lf 963875880890449984) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 2040023) (lf 3522835)) (node (node (lf 10134659219) (lf 864783497096069160) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 2023518) (lf 8120705081) (lf 8120705081)) (lf 1108016365720617126) (lf 3244381)) (node (node (lf 1302559) (lf 711654510547943452) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 882780302345797640) (lf 4362592315) (lf 4362592315)) (lf 1144045712696983758) (lf 900827138058944536)) (node (node (lf 31339370061861) (lf 9297933724652820332584) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512009) (lf 129754989428796) (lf 13490512009) (lf 13490512009)) (lf 8389615675) (lf 878300894926897196))) (node (node (node (lf 4764803079) (lf 117657073221718) (lf 4764803079) (lf 4764803079)) (node (lf 864788446912512144) (lf 9150611991234194735176) (lf 864788446912512144) (lf 864788446912512144)) (lf 6376087579) (lf 3227941)) (node (node (lf 7822122132367603810436) (lf 864793392700719162) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001394393243) (lf 1112518860265586708) (lf 138001394393243) (lf 138001394393243)) (lf 8120999977) (lf 3309933)) (node (node (lf 4362313753) (lf 6862999529118679597084) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 108861181181966) (lf 1581121) (lf 1581121)) (lf 111830139851395718072385586) (lf 864776899690758172)) (node (node (lf 1342130966160048162) (lf 8486529186987256873000) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925259) (lf 15972810844) (lf 1925259) (lf 1925259)) (lf 70926889361469) (lf 1135002772938129454))) (node (node (node (lf 9740205152082650513412) (lf 1135033563021803622) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 9150621013826612281444) (lf 101716973625493) (lf 101716973625493)) (lf 12913288357382309134366) (lf 3391797)) (node (node (lf 10268893321) (lf 1135033559599251558) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 135805524770924) (lf 35738221977629) (lf 35738221977629)) (lf 16040943843) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 9298023790048298139676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9933160468) (lf 1614019) (lf 1614019)) (lf 8389599349) (lf 864777999202385950)) (node (node (lf 130304812884133) (lf 7822257251347178405932) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695889) (lf 7305703368091958116372) (lf 1695889) (lf 1695889)) (lf 140204511772862) (lf 1135014320561684532)))) (node (node (node (node (lf 1597573) (lf 1116998270033264704) (lf 1597573) (lf 1597573)) (node (lf 1071961176731410574) (lf 9297996781644673400884) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1098995421161226388) (lf 891820486949388356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178761)) (node (node (lf 113810124972175) (lf 774704907478728732) (lf 113810124972175) (lf 113810124972175)) (node (lf 2023615) (lf 16577151002) (lf 2023615) (lf 2023615)) (lf 1099008066820260004) (lf 3293511)) (node (node (lf 4093878299) (lf 7379508360984463310872) (lf 4093878299) (lf 4093878299)) (node (lf 106115557073053) (lf 7231790284410349322248) (lf 106115557073053) (lf 106115557073053)) (lf 138554371768492) (lf 9664815216)) (node (node (lf 6912598055) (lf 900806794409476126) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 103365904662576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974951) (lf 954855489308098600))) (node (node (node (lf 2483200005) (lf 1144024265844047944) (lf 2483200005) (lf 2483200005)) (node (lf 97318524526761) (lf 1135012667536048192) (lf 97318524526761) (lf 97318524526761)) (lf 2040021) (lf 3408153)) (node (node (lf 1220629) (lf 1134999474738790440) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 16577822828) (lf 12416622761) (lf 12416622761)) (lf 6913040457) (lf 3162463)) (node (node (lf 52228882915343) (lf 7379454319987958022172) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 891787501600555016) (lf 8523341883) (lf 8523341883)) (lf 1144045712428351662) (lf 83572212760600)) (node (node (lf 3288670217) (lf 7379562412976084877352) (lf 3288670217) (lf 3288670217)) (node (lf 13490495625) (lf 13154091076) (lf 13490495625) (lf 13490495625)) (lf 16980599003) (lf 1026927928967725100))) (node (node (node (lf 10134560903) (lf 1144031966183538774) (lf 10134560903) (lf 10134560903)) (node (lf 417811) (lf 9150620998433449492552) (lf 417811) (lf 417811)) (lf 68725718605909) (lf 3195179)) (node (node (lf 7822230220957885309060) (lf 1116998270368809024) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004372998078618) (lf 882808893070671932) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7583899689) (lf 3244399)) (node (node (lf 158333969612824) (lf 8486313007608072929308) (lf 158333969612824) (lf 158333969612824)) (node (lf 8657575985) (lf 130851414065166) (lf 8657575985) (lf 8657575985)) (lf 2007251) (lf 954870333855924252)) (node (node (lf 4094042157) (lf 9150620980841263448104) (lf 4094042157) (lf 4094042157)) (node (lf 7449731143) (lf 1048670) (lf 7449731143) (lf 7449731143)) (lf 139105067180221) (lf 878307492533633076))) (node (node (node (lf 7379382255801213173892) (lf 138547794247792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702322458773) (lf 1135033558256975974) (lf 134702322458773) (lf 134702322458773)) (lf 15504007331) (lf 3424567)) (node (node (lf 828746454143238280) (lf 1135043455203901560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570810925) (lf 84671522357256) (lf 68723570810925) (lf 68723570810925)) (lf 62129722662957) (lf 3416479)) (node (node (lf 99517145063587) (lf 9371846795140289593372) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 107762474844186) (lf 1613893) (lf 1613893)) (lf 8389566549) (lf 107212987826206)) (node (node (lf 129754989961380) (lf 9150449846254446313516) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430150867) (lf 891794096254402580) (lf 14430150867) (lf 14430150867)) (lf 70927023841345) (lf 107214866874426))))) (node (node (node (node (node (lf 286725) (lf 1144021520219095098) (lf 286725) (lf 286725)) (node (lf 7449468943) (lf 8412670155297269645356) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 882795693092667428) (lf 1744981) (lf 1744981)) (lf 70926889590849)) (node (node (lf 1171595) (lf 1135043454868357240) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123072213014) (lf 9372081032898448162936) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 7315693605) (lf 3522881)) (node (node (lf 87421711769747) (lf 7379400274593406222360) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557187757) (lf 108860778528776) (lf 106115557187757) (lf 106115557187757)) (lf 13429788193594314407980) (lf 83572548526104)) (node (node (lf 125906229502117) (lf 1144000075715706908) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 130852219371546) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16712114405) (lf 1144001176099864606))) (node (node (node (lf 1204363) (lf 1144021520621748288) (lf 1204363) (lf 1204363)) (node (lf 62125695688745) (lf 9298023806540972556346) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419007622332438) (lf 1062957272789778500) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326217)) (node (node (lf 9731956873) (lf 1116978479159509020) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 13154803780) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3293515)) (node (node (lf 6241361941) (lf 9371846792941266337816) (lf 6241361941) (lf 6241361941)) (node (lf 139100905971869) (lf 693629115714191368) (lf 139100905971869) (lf 139100905971869)) (lf 110621361578709332567834702) (lf 139651064135806)) (node (node (lf 11745419427) (lf 6420241649148895789096) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 129754184122416) (lf 40136939708425) (lf 40136939708425)) (lf 2023639) (lf 107213658914856))) (node (node (node (lf 13221568645) (lf 116557561593940) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766697) (lf 8412670170690432434248) (lf 106114751766697) (lf 106114751766697)) (lf 1646745) (lf 3178785)) (node (node (lf 83418980732527781374738436) (lf 94567664582700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 1466496) (lf 16711688377) (lf 16711688377)) (lf 8121016393) (lf 3342687)) (node (node (lf 104464276209814) (lf 9371702679952213475356) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114341567) (lf 74775381393416) (lf 17114341567) (lf 17114341567)) (lf 7584210993) (lf 1143997877564981272)) (node (node (lf 828759099802173604) (lf 7822320299542938452008) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794255) (lf 13288308806) (lf 1794255) (lf 1794255)) (lf 16846250171) (lf 1135001673426501676))) (node (node (node (lf 13355835527) (lf 1117018065000661092) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 9298276015816687157320) (lf 1482805) (lf 1482805)) (lf 12839492372788973043740) (lf 3178801)) (node (node (lf 10671546515) (lf 1135017066924834888) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 1112519962998456388) (lf 68723839311931) (lf 68723839311931)) (lf 893035) (lf 3359091)) (node (node (lf 1017911383462019235) (lf 9297996768450533867548) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 869299194305118384) (lf 103364025614356) (lf 869299194305118384) (lf 869299194305118384)) (lf 2056419) (lf 1116978478823964700)) (node (node (lf 33538393350181) (lf 9372080988917983051816) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695943) (lf 7231916388498450808846) (lf 1695943) (lf 1695943)) (lf 139105000063164) (lf 1026927929504596020)))) (node (node (node (node (lf 548883) (lf 954870336271843392) (lf 548883) (lf 548883)) (node (lf 131404458762415) (lf 1144008871808729132) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308438262509879316) (lf 8707746005082144538672) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 14167680482238152966208)) (node (node (lf 1216014782356905990) (lf 1144052853146370172) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515671) (lf 98415418261512) (lf 1515671) (lf 1515671)) (lf 130307497681061) (lf 3227973)) (node (node (lf 120409073901723) (lf 6862963498122637312024) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021045) (lf 130851011411976) (lf 139100906021045) (lf 139100906021045)) (lf 130307900350637) (lf 107213659177000)) (node (node (lf 8412490009117514285188) (lf 7822194193255813709854) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 954873085387358340) (lf 107763145932836) (lf 954873085387358340) (lf 954873085387358340)) (lf 16980549845) (lf 810740301231980584))) (node (node (node (lf 1597587) (lf 1026930679290298440) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 9298059838636526469184) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711868629) (lf 129749620605020) (lf 16711868629) (lf 16711868629)) (lf 3260687)) (node (node (lf 1204243) (lf 783713206245113886) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 1466460) (lf 8120639541) (lf 8120639541)) (lf 1108016365720846534) (lf 3408215)) (node (node (lf 10537353364) (lf 1143997876692451352) (lf 10537353364) (lf 10537353364)) (node (lf 9298023808194401697948) (lf 882780299929878536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 140203773485287) (lf 864774700667502616)) (node (node (lf 15503515783) (lf 7379472340983537303592) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 108864268189756) (lf 13490512069) (lf 13490512069)) (lf 136905708437688) (lf 1135014319756378152))) (node (node (node (lf 882795696851320965) (lf 1135023667417153620) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 864788446912544936) (lf 9371909869724328706120) (lf 864788446912544936) (lf 864788446912544936)) (lf 1794139) (lf 3326241)) (node (node (lf 99516339658901) (lf 864790094165835828) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 1071955127135223822) (lf 1531963) (lf 1531963)) (lf 7584129097) (lf 3195245)) (node (node (lf 2080612377) (lf 774704905331245084) (lf 2080612377) (lf 2080612377)) (node (lf 12819226783) (lf 96766553096206) (lf 12819226783) (lf 12819226783)) (lf 70926084186161) (lf 878294296783290396)) (node (node (lf 828759099802157192) (lf 9150485872852442087464) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925315) (lf 13288603718) (lf 1925315) (lf 1925315)) (lf 70926889607261) (lf 95666840666158))) (node (node (node (lf 40134926082057) (lf 126456924340326) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568007182266614972436) (lf 1035944470044786772) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 12913288357382577635406) (lf 3309873)) (node (node (lf 1677893641) (lf 1135032460087623780) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860077) (lf 16576938076) (lf 68723570860077) (lf 68723570860077)) (lf 16040960235) (lf 3408249)) (node (node (lf 55528894308389) (lf 8412580074508629049372) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115490054320) (lf 9932881940) (lf 106115490054320) (lf 106115490054320)) (lf 1859763) (lf 1144000076588236828)) (node (node (lf 103915728511141) (lf 7084360466799689891884) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893165199) (lf 7231817312605183361044) (lf 13893165199) (lf 13893165199)) (lf 70927023726687) (lf 1116991672963498036)))) (node (node (node (node (lf 1138821) (lf 1035935129564659776) (lf 1138821) (lf 1138821)) (node (lf 855780697969049742) (lf 9371846805035894243374) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416773) (lf 882808889648119868) (lf 16443416773) (lf 16443416773)) (lf 3514795)) (node (node (lf 87420906365063) (lf 900803498022076440) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466519) (lf 12013699092) (lf 1466519) (lf 1466519)) (lf 130307497435301) (lf 3162439)) (node (node (lf 8043618172539877081226) (lf 9297942723055982067736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138605) (lf 5682263782215928414216) (lf 106115557138605) (lf 106115557138605)) (lf 130307833233580) (lf 107215269789760)) (node (node (lf 1368103) (lf 7379562407478526738462) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 129753378816036) (lf 56630687899719) (lf 56630687899719)) (lf 16443416757) (lf 878307491728326696))) (node (node (node (lf 1409359877) (lf 1117002668079775816) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333678124) (lf 1026926275673751616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1761433) (lf 3227925)) (node (node (lf 10403094675) (lf 900812294115098664) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 15838576691) (lf 8120639529) (lf 8120639529)) (lf 9076870067985174806694) (lf 3277149)) (node (node (lf 2080595983) (lf 6346436651858344083484) (lf 2080595983) (lf 2080595983)) (node (lf 4362592287) (lf 891787499184635912) (lf 4362592287) (lf 4362592287)) (lf 1144045712696983726) (lf 954846693215076376)) (node (node (lf 26940786647049) (lf 9371720700947792756776) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 130854501072956) (lf 13490512009) (lf 13490512009)) (lf 8523833403) (lf 878304193461829676))) (node (node (node (lf 4764852231) (lf 117660831318102) (lf 4764852231) (lf 4764852231)) (node (lf 864788446778294416) (lf 9298185943824139583560) (lf 864788446778294416) (lf 864788446778294416)) (lf 14698569883) (lf 3309861)) (node (node (lf 7822230220957885309074) (lf 1135009370343440442) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855787295844221082) (lf 882803943590625306) (lf 855787295844221082) (lf 855787295844221082)) (lf 6778593321) (lf 3342701)) (node (node (lf 1297071879068287000) (lf 7084360458003596869660) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362575921) (lf 9530212366) (lf 4362575921) (lf 4362575921)) (lf 2023669) (lf 878307490923020316)) (node (node (lf 1342130966965354530) (lf 1026913081534218280) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1053962173398139018) (lf 1048668) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 68726792364093) (lf 1135014320159031342))) (node (node (node (lf 79791760605869319544422404) (lf 1144040762276560998) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915996881045) (lf 1117018059967430756) (lf 103915996881045) (lf 103915996881045)) (lf 7181475939) (lf 3506485)) (node (node (lf 10268876937) (lf 136349106503792) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311925) (lf 135805658988654) (lf 68723839311925) (lf 68723839311925)) (lf 16846282987) (lf 3219847)) (node (node (lf 88255274414891845003001860) (lf 9371810766343270563868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 90170288537626) (lf 1630403) (lf 1630403)) (lf 8121131093) (lf 900806796221415454)) (node (node (lf 103365905588388) (lf 837764096207568940) (lf 103365905588388) (lf 103365905588388)) (node (lf 1646737) (lf 8781496937186935144468) (lf 1646737) (lf 1646737)) (lf 140204243271870) (lf 1144021519816441908)))) (node (node (node (node (lf 1138823) (lf 1116999922857476160) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 7822284277342989189172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 107758448508996) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 7600770206283894702214) (lf 783712106733486108) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1368215) (lf 12013830180) (lf 1368215) (lf 1368215)) (lf 1062975421309026468) (lf 3162443)) (node (node (lf 6241361947) (lf 7822284261949826400280) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472877) (lf 7305577260705321746440) (lf 139101174472877) (lf 139101174472877)) (lf 1957999) (lf 13087408240)) (node (node (lf 11342766243) (lf 9150485867354883948574) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 107763951239216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974935) (lf 963862688562855976))) (node (node (node (lf 4630683653) (lf 1144024264971190339) (lf 4630683653) (lf 4630683653)) (node (lf 106114751783085) (lf 1144019866925006912) (lf 106114751783085) (lf 106114751783085)) (lf 1745049) (lf 3162395)) (node (node (lf 29139004497941) (lf 1144006673993547816) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 15972810803) (lf 12416622745) (lf 12416622745)) (lf 6913040425) (lf 3211615)) (node (node (lf 87421577519247) (lf 8486258964412544385052) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 74773099675656) (lf 4228243487) (lf 4228243487)) (lf 7584211053) (lf 107212585173016)) (node (node (lf 97318121824421) (lf 864783494948585512) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646729) (lf 13154107460) (lf 1646729) (lf 1646729)) (lf 16980598971) (lf 1035935128222482476))) (node (node (node (lf 11208302727) (lf 1035953271707844708) (lf 11208302727) (lf 11208302727)) (node (lf 1482931) (lf 9371981927318366765128) (lf 1482931) (lf 1482931)) (lf 68725718556701) (lf 3244331)) (node (node (lf 2080579607) (lf 1135012668878323776) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 891820490371940420) (lf 1548349) (lf 1548349)) (lf 8120770601) (lf 3260783)) (node (node (lf 158333969596440) (lf 810733702350274588) (lf 158333969596440) (lf 158333969596440)) (node (lf 96718788228421268288241712) (lf 9530507278) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2007219) (lf 1026927927893983260)) (node (node (lf 7315267629) (lf 1116985074618597416) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 130857722298476) (lf 5302181903) (lf 5302181903)) (lf 139104664527037) (lf 900818890849321012))) (node (node (node (lf 7379454313395251101828) (lf 138546787516483) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6936804533563976614036) (lf 1144040757645934694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1876069) (lf 3359035)) (node (node (lf 1269787) (lf 1144050654458658936) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 90169080578056) (lf 68723570810909) (lf 68723570810909)) (lf 68727060930605) (lf 3539325)) (node (node (lf 99517413531813) (lf 1035913683719208988) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 108861986488346) (lf 55531042054213) (lf 55531042054213)) (lf 8389566517) (lf 1116979578335592478)) (node (node (lf 1433647) (lf 9298023798844391161900) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 891794098670321684) (lf 14698586323) (lf 14698586323)) (lf 70927023808625) (lf 1116994971498381370))))) (node (node (node (node (node (lf 155655) (lf 900825487919087680) (lf 155655) (lf 155655)) (node (lf 91277957943850287122137102) (lf 9298185928430976794668) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995625029) (lf 8707745998485074772004) (lf 51132995625029) (lf 51132995625029)) (lf 70926889525313)) (node (node (lf 1269899) (lf 1135043458626453624) (lf 1269899) (lf 1269899)) (node (lf 1515699) (lf 12013600776) (lf 1515699) (lf 1515699)) (lf 6778560549) (lf 3547567)) (node (node (lf 102815008792731) (lf 702645112269930520) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 9127559176) (lf 106115557187741) (lf 106115557187741)) (lf 13429788191944845590572) (lf 107212585435160)) (node (node (lf 125906229436549) (lf 6641602572536254922782) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 10335813658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16712114389) (lf 774711504212951080))) (node (node (node (lf 1335435) (lf 954873081494143048) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 9371846811632964010042) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134471) (lf 1071964472044535876) (lf 14430134471) (lf 14430134471)) (lf 3162383)) (node (node (lf 11879456911) (lf 1134992877669023772) (lf 11879456911) (lf 11879456911)) (node (lf 4362543157) (lf 16577495108) (lf 4362543157) (lf 4362543157)) (lf 7449927751) (lf 3342667)) (node (node (lf 6241624093) (lf 1035911484695953432) (lf 6241624093) (lf 6241624093)) (node (lf 139100905906333) (lf 7231916385199915925512) (lf 139100905906333) (lf 139100905906333)) (lf 110620845065368920025317422) (lf 702645114081869848)) (node (node (lf 15503515811) (lf 6641602578033813061672) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 130853695766576) (lf 4899528713) (lf 4899528713)) (lf 2039929) (lf 1116985075893731368))) (node (node (node (lf 11074183301) (lf 116561319690324) (lf 11074183301) (lf 11074183301)) (node (lf 97318390276241) (lf 8486457146985404858440) (lf 97318390276241) (lf 97318390276241)) (lf 2039961) (lf 3211553)) (node (node (lf 99516071190675) (lf 1116987275252531244) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 2023552) (lf 12416524441) (lf 12416524441)) (lf 8121016361) (lf 3514795)) (node (node (lf 104464276209806) (lf 6420241642551826022428) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819325103) (lf 81373390077966) (lf 12819325103) (lf 12819325103)) (lf 70926084202545) (lf 1144021517937393688)) (node (node (lf 792726454291169416) (lf 8412616109902717845544) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925327) (lf 13288325190) (lf 1925327) (lf 1925327)) (lf 16846119099) (lf 1135014320024813612))) (node (node (node (lf 13355901063) (lf 1135032463510175844) (lf 13355901063) (lf 13355901063)) (node (lf 33538661720085) (lf 9372062992111659581512) (lf 33538661720085) (lf 33538661720085)) (lf 1567320846287667228) (lf 3211569)) (node (node (lf 10671546503) (lf 1144024266179592264) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504365) (lf 108863664406598) (lf 33539064504365) (lf 33539064504365)) (lf 909419) (lf 3391859)) (node (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 107762072190996) (lf 106115624304824) (lf 106115624304824)) (lf 2056403) (lf 1116999920441557020)) (node (node (lf 59926672416805) (lf 7084333445201925619756) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958095) (lf 792711606051405838) (lf 1958095) (lf 1958095)) (lf 1139548161054703804) (lf 1035926879670681652)))) (node (node (node (node (lf 548899) (lf 963877535526600768) (lf 548899) (lf 548899)) (node (lf 131403519221903) (lf 9372062976718496792620) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 8781532981377116962864) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195139)) (node (node (lf 1216014783430647814) (lf 1144052856904466556) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2023609) (lf 135798813605896) (lf 2023609) (lf 2023609)) (lf 125909316706469) (lf 3260741)) (node (node (lf 6862900449933387776138) (lf 7822194189957278826520) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399599773) (lf 9127854088) (lf 103916399599773) (lf 103916399599773)) (lf 139104127639725) (lf 107213927612460)) (node (node (lf 8412526037914533249156) (lf 9371720695450234617886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 108862657576996) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980549813) (lf 837761898996252712))) (node (node (node (lf 1597603) (lf 1035937878545055816) (lf 1597603) (lf 1597603)) (node (lf 62126769446953) (lf 9371846814931498893376) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150809) (lf 1071986461069115484) (lf 14430150809) (lf 14430150809)) (lf 3293455)) (node (node (lf 1812111379) (lf 864777999537930270) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 2023516) (lf 4362543145) (lf 4362543145)) (lf 1108016365720846502) (lf 3178845)) (node (node (lf 12617752730) (lf 7084261378811794538524) (lf 12617752730) (lf 12617752730)) (node (lf 9298010295745849426076) (lf 882780300064096264) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 131407411994799) (lf 878307490654584856)) (node (node (lf 1384489) (lf 774711502401011752) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 12617220156) (lf 110514274869385) (lf 110514274869385)) (lf 2056315) (lf 1144006673658003496))) (node (node (node (lf 1105927) (lf 1144030866671910996) (lf 1105927) (lf 1105927)) (node (lf 797232803100295312) (lf 8486529204579442917448) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376104027) (lf 3178789)) (node (node (lf 99516071190661) (lf 900818891184865332) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124059) (lf 98415821193230) (lf 4094124059) (lf 4094124059)) (lf 7584129065) (lf 3244397)) (node (node (lf 4362330141) (lf 7084333436405832597532) (lf 4362330141) (lf 4362330141)) (node (lf 17114325167) (lf 103363622961166) (lf 17114325167) (lf 17114325167)) (lf 8657969201) (lf 810733704162213916)) (node (node (lf 3959808045) (lf 9371846801737359360040) (lf 3959808045) (lf 3959808045)) (node (lf 1925339) (lf 770140) (lf 1925339) (lf 1925339)) (lf 70926889492573) (lf 107214061568046))) (node (node (node (lf 9740061028098481635332) (lf 1117019160754192486) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103916265447589) (lf 1117009263874408532) (lf 103916265447589) (lf 103916265447589)) (lf 12913148743045081579550) (lf 3326257)) (node (node (lf 10330428896601853558792) (lf 126453501788262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 130853897093214) (lf 68723570860061) (lf 68723570860061)) (lf 15906726115) (lf 3449251)) (node (node (lf 55528894341157) (lf 8486367050803601473564) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 129752305074196) (lf 565315) (lf 565315)) (lf 1728691) (lf 1144021518205829148)) (node (node (lf 130304007577765) (lf 9297969755648862617644) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714383) (lf 7305604288900155785236) (lf 16040714383) (lf 16040714383)) (lf 140204511772910) (lf 1116999922052169780)))) (node (node (node (node (lf 1204357) (lf 105562445316160) (lf 1204357) (lf 1204357)) (node (lf 1071961176731410598) (lf 954858786031042606) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295802005) (lf 891820484533469252) (lf 14295802005) (lf 14295802005)) (lf 3547567)) (node (node (lf 96216999387271) (lf 711654512695427100) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564839) (lf 16577101844) (lf 1564839) (lf 1564839)) (lf 134705543946405) (lf 3211591)) (node (node (lf 1286173) (lf 9371729699350954491928) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 6051198663690790535176) (lf 106115557138589) (lf 106115557138589)) (lf 138554371817644) (lf 116561319952468)) (node (node (lf 3154452519) (lf 864777997390446622) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 130852890460196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9298276040562678857908) (lf 900812293779554344))) (node (node (node (lf 2483101701) (lf 1117002671837872200) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333678120) (lf 1035933474928508992) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16711868617) (lf 3277077)) (node (node (lf 14161191059) (lf 92368641327144) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 15839158380) (lf 8120639513) (lf 8120639513)) (lf 7584145509) (lf 3293533)) (node (node (lf 6375596059) (lf 6420223628153316507676) (lf 6375596059) (lf 6375596059)) (node (lf 8523358271) (lf 891787499318853640) (lf 8523358271) (lf 8523358271)) (lf 1076488969238724782) (lf 963853892469833752)) (node (node (lf 3288670245) (lf 810740299420041256) (lf 3288670245) (lf 3288670245)) (node (lf 1646789) (lf 12617515068) (lf 1646789) (lf 1646789)) (lf 17114833147) (lf 864785695783780396))) (node (node (node (lf 4764917767) (lf 1135024763170685014) (lf 4764917767) (lf 4764917767)) (node (lf 434227) (lf 9371972920119112007752) (lf 434227) (lf 434227)) (lf 16846119067) (lf 3326245)) (node (node (lf 7822230218758660702340) (lf 900825488254632000) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004373065261234) (lf 882803945067020336) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8121098313) (lf 3162479)) (node (node (lf 158331687895064) (lf 7379508363183486566428) (lf 158331687895064) (lf 158331687895064)) (node (lf 70922862567473) (lf 9530228750) (lf 70922862567473) (lf 70922862567473)) (lf 2056437) (lf 900805696709787676)) (node (node (lf 1417261) (lf 9150611973642008690728) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 15838576734) (lf 1695823) (lf 1695823)) (lf 114852675792889672658419772) (lf 1144009972192886830))) (node (node (node (lf 9740205152083657170950) (lf 136348770959472) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 134702859460773) (lf 1135032458745348196) (lf 134702859460773) (lf 134702859460773)) (lf 15504023779) (lf 3522869)) (node (node (lf 12416393365) (lf 138548129792112) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 78074452492296) (lf 68723839311917) (lf 68723839311917)) (lf 1941613) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 900805694897848348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 96767358402586) (lf 1728707) (lf 1728707)) (lf 8121131061) (lf 954849991749959710)) (node (node (lf 129754184655012) (lf 9297996777246626889772) (lf 129754184655012) (lf 129754184655012)) (node (lf 13826064528) (lf 882786896999645204) (lf 13826064528) (lf 13826064528)) (lf 70927023841401) (lf 878307492936286266)))) (node (node (node (node (lf 1204359) (lf 1135012668542779456) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 9298023803242437673012) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 1062957271447470148) (lf 52232641470535) (lf 52232641470535)) (lf 3227913)) (node (node (lf 7600842263877932630150) (lf 864776900026302492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2023591) (lf 16577232932) (lf 2023591) (lf 2023591)) (lf 1099004218327990436) (lf 3195211)) (node (node (lf 51129237069845) (lf 864774698855563288) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472861) (lf 666607517949919240) (lf 139101174472861) (lf 139101174472861)) (lf 69826572574823) (lf 136352529252472)) (node (node (lf 11745435815) (lf 9371846796239801221150) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 108863462883376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2040055) (lf 1026927928699289640))) (node (node (node (lf 4630814725) (lf 1144024269602144328) (lf 4630814725) (lf 4630814725)) (node (lf 97318524526737) (lf 9298276011418640646208) (lf 97318524526737) (lf 97318524526737)) (lf 16711852233) (lf 3195163)) (node (node (lf 46731190542357) (lf 810742500590780460) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 15973376110) (lf 16711622837) (lf 16711622837)) (lf 8121098343) (lf 3277151)) (node (node (lf 105014032031887) (lf 756690506821730332) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 1062924286098636808) (lf 12953575611) (lf 12953575611)) (lf 70926084202605) (lf 1116976279800709144)) (node (node (lf 101716705222821) (lf 9150449844055423057960) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 129755526299716) (lf 745551) (lf 745551)) (lf 17114816747) (lf 94567329038380))) (node (node (node (lf 13355786375) (lf 125353654616164) (lf 13355786375) (lf 13355786375)) (node (lf 1532083) (lf 1117002666804641864) (lf 1532083) (lf 1532083)) (lf 1567320846287716436) (lf 3309867)) (node (node (lf 5838675991) (lf 1144019868133081152) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026805) (lf 1112497972765573188) (lf 35738222026805) (lf 35738222026805)) (lf 13282160192310947151912) (lf 3285391)) (node (node (lf 303139) (lf 9297969746852769595420) (lf 303139) (lf 303139)) (node (lf 106115691421873) (lf 84672327663636) (lf 106115691421873) (lf 106115691421873)) (lf 2056439) (lf 1035935127148740636)) (node (node (lf 4094009381) (lf 1134999473396514856) (lf 4094009381) (lf 4094009381)) (node (lf 7449862223) (lf 15838740588) (lf 7449862223) (lf 7449862223)) (lf 139105000128748) (lf 954862086377865268))) (node (node (node (lf 7379454317793297612932) (lf 138551552344176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424759972) (lf 1135043453861691504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6778806341) (lf 3309885)) (node (node (lf 32437673631771) (lf 1144052853481914492) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899919622172) (lf 96766150443016) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 68726792429613) (lf 3383707)) (node (node (lf 125905692598437) (lf 9150620974244193681436) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734143692805) (lf 10335518746) (lf 46734143692805) (lf 46734143692805)) (lf 7852564533) (lf 1116999920575774750)) (node (node (lf 3288719375) (lf 9371810775139363586092) (lf 3288719375) (lf 3288719375)) (node (lf 14698602707) (lf 792718203121172506) (lf 14698602707) (lf 14698602707)) (lf 70927023808577) (lf 1116999922454822970))))))
set_option maxRecDepth 524288 in
private def p22651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c862d183348c33050401386190e5a10e439085ff0f5e137441d47218e421e4a396c087004a005406980d7064a04ba390c43909ba201a30cc087010a1c84396861902861dca390c087025a17fc3a281530ed90506013872102811866043812d0c311d3e3ef87a70e9d1c862db85a10dde17cc1a5834f0e421dde3c986090f451c863bb858b0bbe14443d586090ff21c843e647ab89b2205a3bbc4d909a6217a30cc14d0ea505060a086188e43073c3df4619804e0a1614286050c06205a142c87b0c12207a0a0c02702820a143e286030f7d0a161a28027050a1c8430c808504860dac1458214850b009c142860309b21eaa142c28507ea1ddc3d147a7817e052a3bbc0270e2713744184285868a0a140e787128ed3021c0428142850b021c12f85c305b505060138285002a00940a083150636034401387770e821da430187608eef1fc430187e88e8302f40a54141804e0a140a086798f56180c3d142858e82180c39d4141804e0d1433c8c830c32065c14280df01ba1e9c301885302821de233cc085047a085414583648c331f3430187d2850b0ad43728599010e1ddc12c8339050a19e430c8671025e136443d87e90ec215cc17580bd04d51c8639086030e351e9e06f80dd10ae05043c047779002180c3fc472b8b16178a372c08704be1caa0a3c7270dd9050e0a18299028d052e0438776804f009c3d386e50872009c0a58025002a21243fe880b010e04b43ee87649017111406b47fd8f4e009c37247ed89321f9e2b285de82830d440a047398eca1fb4043873905fa0ba43fe47398eca1fb401280150e7e034405e8b648297009c0a587390ec91f8e2c785e28e73021c39c812e8fc305443be47058c2e1a120a5c027029620d43828025002a045c3f0844501a51f86013814b106a1c1442487dd810e111439f80bf0eef328c5af414b804e052c3d34739862e0c9439ac81b110a181c43b473188ee1262395c33f05a91c163d3802708721b9641a814b89b621da0a0c087010a03a40a540278282009c3d38391083a0f24014801d08860e6c3ee84c90fce10dc26a87e2886f167c2c28335051616b21c8c59f0b120afc2d64141804e10742cf87a7079200a4012801d002a09940a085ad0b0a161c1c884470886035c03f839b104e1b9439c843710551b9626a84cf1061050622181408d57186437285528c7318dc31c463b8e4e18ea0a0c43b02810cd623b84b08283009c00e8015059601fc2d582c50f4e0994042802501ae0cd439687350e62050439586ab0e0a02ac39d8601194a1d12393c6fb0ce51aae65480c30e4e021c0964141851a0a24043808502810cd600a8029071a0cd4355880a8eeb170c2f946ab851a0a24043808502a205043bb433581be10741e4801d00520e6c14682890552167404380850b02030458d88070d56052c3ba833503630aa412b81b90362316c13647378c3219e414246ab81be0a34144859d010e02140778b11162a18e430c86ab084604ec0a58774804f167c3d383c90052009400e8015004e16b416582bf087610cc22180d7071a21043f08737073620a403f843781822c6a013c7a70b0a162401387e10fc610dc26a87dc804f10cc01348279086135441340278f4e1614428816d0b0e21040138589002a063c012801d088e110c06b873700fe20a4060806d162d2c6e0368b1b07462c723d3c7a70f46167c6578793058a16b42ab85830dde1eac2fc87ae995f167c30386010f561ebc2c185b70b5a200e14485f28faf160c2d647c98fae1f240e78802995b0c7c0974cab8ad20a8a652c5a10e5a3294303824d194e1d02654c087010a2c4458f813b1629329e2db85df03e2178a652c72d0c0e18043a087450b6e0d3c2f94ca3823a2daa3fec88519321ff261fc25f187d328612f85a10b8615c264fc25d04fd0a0e12e82828e0b01b43824c0b981a173c6054c9d81ea01fa64dc1e1174930fe2e18c3e8c6f1bfc355421b8b6e17c210cc219052e086a2f4c6df0c6d09f612e827c8bcb17a42ab85e49933097c2de82d8992f159424d44a384be0b5224ec5a3034e11ec257436d893a1564251436986da0a241b44c9585120a5c0e44c93947229fc2fd8a809923164424c46ef868a17ca364c2c703951a3664384830cf71a4426f86118c221b22331c6cf073b1bac3464207840e0a1433186ef0cf507361ba839c838f071c14581cc991f021404f4c8d835611dc2574c69874e31a2645c54b190932263798658990f0dbc241803907093216241850299070ae41b34c818dbe1ad263fc36f09120e1263ec36f091200fc1c24c7b8b1615c263cc037037201ca32fc6110cbd31de017802707ce31d627683d498e700fc1b7838502ee31c634886558d861952637c4ed0a29196e37a865a98db080c0474c45988a196a635c3e907ed31a6029807298cf139c10081d298cb00fc0db848702e5318e161836a8d2b1bcc34a4c618ca21bd430e4c5f8a82140a62ec4e50a05316e14286710dfe19e262cc1c100f9315e227847098ab03b40ab4c5380aa023a628c3e707ed313e1a88c4d8b6e3102625c6f30c4d3126379863c988f18fc622c6f50c51194e375865298870fa404f442387f2108a620c5a10be530fe1a582da987b0fbc0514c3b8b4214c461cc1ab096930de61b8a79099e276a61bc4b7097a277261ac4b70976297a619c1a3095d) (ReplayFast.packedGroup 6 0x27e1f7809e8e97158c3a5479787d21e5a36fc52908e21b7636e86bf8dbe1afa40fc5ad0c39206e1f583d48413082415146e18d861b82408c5ed0a51202e02d805d0545201e27185288c4b0e14108c6630a05020e341862481030204009808283271754231418b832600640c5409f810a018c108809e8bcf162c2f34803827a0a8a400c64502b11ff60fe82308c7f1bd431f47f98056035a1c6c37307191fc65bc811d175d1fa60bf81c68fc30dcc025838e8fbf304c2e78c148d6b1ad436f868e8fbb170462047d78baa14123e9c5e503f2282a3e6c11b024e2dfa3e4c28b042d19be341866e8f4f004c3d347c587f615c23d7c1bb18d11b9e37385528f5700840c647a7804206223cec8d907ea28a203cc02307a901de03c800100ed1d6602887588c6b1bac31a479b833e085a16bc25f05ad1e5e0428059014a02720aac1550c7b18f437986448c9b1a0c326478f87aa1e3627a84f30ae11e161aa81588f030dcc02283bb071d1df60c7827305451de60fc89488eef07742824775805a0f523b9c3790ae11dc60ff82348edb09940bc476584e6035a3b0cc890d95192e36f864a8cb3196437986648d631bd43584759837601ca3a7c35b04691d2e149856d095d1d1601c8487037219ee33d83848c831b7c32047398e5a1ada39ac26304c200c2369c6c30da61412336c6c30cd91cb636186d28e3716841a587748dff097406682bd05010b5612f82d4850b0a1439a46278c4e1bcc30d46a78d4e0f0216ac34905a91b361a283648d5b01cc30fc6eb0c3d1a2e31486198dea1b3230ac7690c321a2c30a87808d17009c5d44685825a1d2230cc61517521da430c87730ef217e430187850efa0d14162836a8cfb0a2c1b542d184b20b4230cc7691752181c3bc8615810e021430a8bff026a2f9a30ac087010a04dc09c8be28c27114c09d810085330a641b545f38c5216b637a868a87a71a64375862a87a31a1434386fc879303d403d433581821b92153c6ff0cf909fe1868c9884d7068c2584027804e0cd413f881704d610ec21e88770e7617fc4408c4f02a21de2135c087079204b41e48335004e09fc40b80bb108a021c097872d05ba0c942238445086a1fa443b883110a60a9c2c086e50b3217fc1fc826b0cea22043098615189e1ab4354877901c20e8c20743c9866a009c13f8817004a00543b0814101a6111c43b85ff1102313c0a7877884ff09fc1e4836904961c6a1e4c7ab0ec2009400a831901b2050213fc7ab0ec2009400a843d0e9e10f42c687ab0ec20f4c01280150bc617942b4827f0e950cd601383d3079202140148025003a00541e887ab0c3210ec2c6843d087210ac1cd83350be6178c2f285670ad209fc068873906821d1213fc2c10b5a09fc0be85148e73021c64c87ab0b1a00a400a87c508361ce41c785fd0a221f222f9c7ab0be6009400a874f86321d2e0688140866b16842db83450bc6177c3a2821b063a145429b81a3066918661e886190e7f16842db86ee8c33009c1e882c10f560f4c1e480870052009400e80150ce6186412e858f06321f142d68c9904fe034c0be8445086a14541cd836906ce178412081bd0536159425887c90bfa1d3a30cc025002a1eac06c81410be71d942fe876c8b5b162c160825d0632060413f43d18c32009c339881b0bfa208c1e8858b09962042070c0e107f210921e8c5b70b42200c339881b07a2135c40343d1887200a401283d10862100c2db85a107a617cc2d68291052e15c423b87708c33009c304874b0b4216dc30c8759088a1cfc2f983510fc11dc62db85e30ee2177a3acc5a10c321d3c0d187588ee314540f98ca703891d663a788350b420f24014801d0ed21df43ac839b086a054439f4759866a13344314757864e14523a7c835098221ba2d6c5b70b420f4c1e485ac8e97180430480270ce622223a2c19f048208523a0c59f0fad1c4e1de81ca8cef0d0c1b546738b3e186616487d68b5b17cc33c8469869e14da15ac59f059216b20a5c59f0b59050630c814a804f0504013808708d204b40438085028610d4222843d0176033407a82b50aea15dc3ef42b5856a0054014838d0b32021c389879b0f2e1e743c6877107f2038413586130d5a108c21283a7074604dc591426b84ae021c339826b05ba04ba30bc6170ced0ad615a82ad0f191b9612b826a88d30504222802708d21d5c3a544698282111401384690e261dda33cc5a10b6e17ba234c741029605041618679087a00540148445071a10d41e4801d0736021c01280f501b20c643728367068a0d0c3a287970f3a1e3c3d7877101fe11a46008c03074a2c923a2c025002a050421e80d904ba0b0c2c7831904fe0d9c1a0834505360a5c1b486e50052111421a83c9003a0e6c01383c907a617942f181ef0aca1f2429c85fd096a131c4354679804e050433c84450e251d063a086190e951d060a08445004e1d5c30cc0870e81050601381410c321d14446860311011d1601386190bfa17dc43d46198282009c30c87450bfa1cea3a0c119024a2dfa30cc0270c3205043ac874f080a009400a87ab01a61f143a0474f8bfa13643d74741880a1d3c3a087608eb318643d387ab004a005406987590f8a1d043ef47c584ba0c6415c858f05011e9e3d3802708721c4a3d5c08719591d5e26e87568f4f050401387af0bfa1e8a389c4d90e25)) (q (ReplayFast.packedGroup 6 0x35ce2f684709873114461c44658d6a1192340c6810d7135c613880d083ab13940ea4d6f87de323a31dc26d0c7603ba6b6c391031106960188735034a0a8a6b5c5b90b760f526b4c013004206426b3c5b70bbd16d62da82d09acb15ec22e85d89ac70c5c1b34d6180ca0fb464742b18af60ac417a83348dff0c9437f4d5f9abe27344e484b9138d357e6af84d3098e293a6afca5b097a294a6aec4ed0a2d356e22784629aa70dc46a94d5989c2172c28b4d5789da144a68dcd1b10a135561e7851499b300d466c4c35986a186a1e0c3c11902117a668c51b0a2a16e466846578cae1b526a9c85f09c634da6a8c6971a9f114434e4d4d989619926a5c3e1027202423c7c3750f1d31c60af803f090e319463883849a93007c03f4d47882615c26a2c3e108a6339431886a68be700e41ee83a5108a17cc1c241858b260612431c15f02e502ce05982a28c67218c319462589ca18926a1ccc908dd18962a586248a33172c28c4c8b98e205ca19cc1dd1915081e19c82069a83020c0394b1183ba2c4269fc00700dd34f623b85709a7700fc24483889a7301541ee808c9a6f1a6434f4d3588520e6a0c2c185193d34ce237841d073534c642486ae8f1f0fac3c74d2f840602420e9c4e503ba074a696c1ff1a5713940e94c6d87c631b2694c40b19621ad46464d278b9e119a692c2051085348e6388c649a431a8435745e98d1e1a4c2f480831a3f031400380709a3b02bc67c4d1b8692044a658c03d196134661028c1499db04e46764d1788ae115468ac48b092215c2689c053006a0e9c66c8d118c36343e34a885e9a1b186462f4d0b991a339431886b89a13149c683c6e10c5d341609a884499ff0eb41c64165834e11ec0b24c5f89c6317a07cc04506e621041c6848b194633fc64c40f381f203cc151449b8b16126a681c3df0c1d322e2728c8a841302741048c8e9a030df44094209869a082267fc45707a933f61ce883499f70a240a24cf9826e114c080476581ee1d9267bc4e703a533d603080630545200e09f8802882f105c1c64cf388a204d4080863d02ad30ce228813518660402678c021031d03c607b80f1054533be0238c9e99af0dd466b4ced99ca33ae0ab8ce98c9618b264ec0411939339e03482a299cb0f8409c808c99c703b40dc806e99c30d2416b4cdf892a32e266ec1b918d1336e028807099b303b40384cc5998a18a266bc4ed1035335616081c482770f8409d80908b2b03442ca80d299a713c4668c4ef0ae1333e0c4818d09260a02666c39703fa129429b488989ce057c444476d880a0df43b680d4999711f41c24cc98d3a1af2663c37307a93316273869c98b70f6c62d4cc3816e100a660c02b031932fe24a87e081b70e5c1e9884281ab036c00b80d4997b142c1ea4cbb88aa15c265cc4ed03de145265bc3a3196532d600483969967121c1c24cb188160e0a657c5cb0a2532b623b84ae99530f8c381485f87b6217a653c3c70a2922361f1888c8c8319041e04ca583760ea4039881f0705328e27884ef1933104420a8570991b113c2304c5b890e0e8c62d4c878d2a1a22641c48707520e1262dc385094e1a2434a839698a716342f14c458d2a186a621c39d17fd30f6004808a962b00f458a4bff807a2ffa61cc0af023e040261acc4b011930ce320862d011930560498c4503a5304e2c8841a9807173c2a685089803057c0e94bff890621ea5f3c59109352f8e1dd838c96f3017c01845058b9e15342824b2583ba07fc5918629011d2c8e32d84e503fe1a7400781d2963b139434e4b1b874a0e0a4a4c94903a52c5e3578460962b140c331887a9623183c3658c8a92931984353488d80a231b2444c20503a5221622786a69103123c24b857090f7102c1c4486f8b0a21ae23b849a90c71b84293485f894e0e5a42bc39710a7149c370869a90a302d4088484989ca183a422c05101191d161f5839a8e070144102808e8df7014404746f987da0194051434b8b860d2c16b46f58406210a379c13b0c261bae003808c8dd3002404946e787da019404e46d783fe023a33dc36f0cf51b1e1d487448d1b0ea434640e18b3a0382343c1d919350e0e1b78382870f0dbc1c3438986de0e221c0c36f07010e161b783848847167421145a98b3216a2212c59d08490e5e1b883968d0712e461a426984ae09a2136c25704d902c634380b08d031a0c34046618d06198232bc6830cad190e34186428c631a0c318469d8dea1a72008c6f50021194637a86508d531b1c35446c38df61b9a35dc6fb0df11a9636187028cff1b0c33f46998dd61a62307c6f30c1d1a8e37986d68d431bcc35d45538dd2154a1e0c6a307811a7e35083c08d3b1a7c1e046338d4a0f02307c69d078102c631980b08023183c008462586de0ea424180390c49210e1ee8c52908301141c7426b8b4609aa10dc5a104351bbe2d086ee9077168c646410f810e043a089c087022504560438114906b0ea4643439f86ea0e7a1ccc375073120ae0428c3c8147021405145ef8b4217ba16dc25f05b50b6612f82d88be316842f84111810e0442201c377080517d62d085f48503097414044b18b4612c2414c5a3187112d62d184b4895b168c25648278b4630ca257c5a3095d12ce2d184b287370dd41cd438b86e60e2a1c7c373071d0596130816481430214050409d810a0272411c0851885) (q (ReplayFast.packedGroup 6 0x1d8624184e503ba1d840028210828f051c156476186721d840e94e3f89ce38fa72ac11b0f09317610986f8873f0fb41cf465f83ce1cb4272865f1803077462e465f8cbe195443182251801391e27288630cae141a601c54d06b6391c6014e538d6e1cb46014de98c3e37a2728c35b02b1393e05a812b01a539366f28e4b8d5e064a58bc44f024a102c58b4e49826e114c2374e478472391630c86669c8304947204e438bda28f2623c0b50256311a720c40b1919350e2278d42987b1b9c61e8d609c7f08042934e3d86b608e271dc35902b138e6042805900861cd271bc20b01420d0c1284cc1802e330271ac3cf0a2d08260318208873f168c2d28065073d322e243815f191533de0af8cf69c67114c3074d03889e139c6814e31837e09ba081c453026e040a717c26304be044a716c5390bd611c2715c6a108d938a605a812b008e09d406c4cbb88ae32ea713c4270ae1214e25388529c4b006c017818884df09bc0c54e238aae159424f4e218656041c1984e1f849e094416081c890230f7c4084e1d894e150c2f68a7c9c37162c24f4e1986c209526c2c3e91aef0ef47064d6384ea062a645c03f191518ee155863a986704746194cf3823a33ca591c1dd164533361f08ccc943b0f7c50e4c5b807e316a688c11d1a2118960ee8624939b36144e64cb78572358a12dc03f196d02c612d80b090f700f443d43bf81520efa2dac3dd1aed0cee19d85b4842308441c246ff8b1e1bfa70bc3c70a2d23fe47e88df0c0a23fa70ac3a310bd384e02f83b318b138461f28e0c9c1f038c0a44e0d81520fda705c6cb0a0d3826227846e9c0f310429c4e0581ee35c262cc04318b1380e2c984989c0307cc28a446988d214ca6ffc04106ea021c05a849d006137f623b8826993b0ed464e4da7808e369a6fdc3af108134a60928d2881e702940794df989da14da62cc0a918b137de0218c589beb0f941cd465d8ca61972063c0c7006137ce0288ce48ee70ddc3b94def875237ba6f8cdf107091d661d487589be312f41cb4def8376350441a4ded87620fda68ec1191a39246e061891a8a33118c27085189bd70f941d583f69bd301bc00481729bcf10ac1cc4de586e2113c1ec860e9bc714dc29a835109ea31026f0c3a71aa5377e23e838a9bbb314c289441780920edc20b4d3387c234ca6edc045075e0e32645cc8b070936b609c83e1089e36b26a0cd410d251e5e2278d028a770e9c42f43bf87723142079c0590f2e03cc1df45358a760f1c29a4dd9816a043a6ebc5b30bb113e62bc85b309f2175a6eac57f0dc91fc604387cd8f9a1fc26e9c06b0391374615386709b9f15f43724c9f8b1e327a156c577055937365ef81e11731372e1a785f49b930d1c29c408b823a022a141c34f1899060615d859303020a0a140c2bf0501371e15f8589193d31ce1ee8c729b8b187c0374dc38016023a366c2c50d9903ce1a680f2879301041e44dc18b0a0ad26d6cdad08dd36fe31886c49a9b0c6c1b442358122353411a4dbd82be319a6ddc35b03fe022a62ac12518a904061ab81009b730af413e4db7841e358261ac0f5010101c661a80709adf083c6b747ab80261eaa24ec021093a073266ec03719b9214e1ed8853072d36d629386618cc21b8a6d9c3e5076636c602f81cc9b5f11dc2564dad8d8a18c40464c45988a01d2688c451026a040a1dfc05910450bfe02983a71a2231a2080c5d305fd022e09a81590c8e191431f8c4b0122022c1df8007020136ae15d827c9b53049c3c24da784ea062250ec4e714393696249848d0ae11b7e04e8c8f026607f436f4ccd827227ba63fc3ef00ca12a40e64775810e115c169877498e701546258695199a023a0eac03f18fe1a4432f872d0912057c0f084e518e607542838265059a172c1974193824e113c0c94d33889e1a846258ce50272013c699439780a60e5a6cbc3830d6a117a05cc0b90805339e1b081bf04a90ab615685a880cf019c6734cef81aa02d42c482bf19de034a50ec5ed0a49247602983a500e11fe602387f9032124661fc840c9207365c48180bf017a2872481c9191205206e1ba881a92332464061891c9b4701941f6839a92db259c4b4837d12d9368616183668eeb1dd40894d9f875a0e2a678c01319e136761248368990700fc6414d9b808e035c015818e9b330b844664d9792062554060896880ef0ea403b4d8b8b1a177a6c3c3510be927366c389cd097e27224fbc1ef1ab927be0288c3500e527b66c58ba503c62e6a4f5c9eb13fa27bc16f89f693d727ac4f882eb13d927ae17282f513d5365601c80709b2706dc4ea46f39892312c1f086f29b23207c63446c786de1b1a6c5cd8b176607945ca4d8f80a2022a6c6c6170aa535f602a83dd012535ee6be8d7a9b17079c0f48b8a9b13131c4be46f7854e1bda6c3c4d90986296a6c2c4c109ae136c4ed4d83879e0f146c0c5a30b4214ca6bfc05100e5329603381cc988f011c06846138072329209dc13b188e184a059c04701aa034c12e80b29afb35f46bf84db099a275a6bfcd7d13ba135453a4d7d89ae137426889d49af735ec6be8a5109a6297a6bec4cf09b2294a6bdc9cb139a132c4e34d798616044a375c6eb020135de02a8396987b0d3410b466583ba07fc11a86670cca196c6258c3d03a5039e07380e300f503ce03d807d033e03ca6bacc8108cd) (ReplayFast.packedGroup 6 0x136425f84cb13a539b61f283d496730e5459c4def898623da62fc051007237ba32bc45b0cae30025f1c6cf18bd246e29c8533035612c2482c04517c502fe48280bf1235241648280c112ad20ae1d485e88def084c41544f99cda35fa1e8c60705ca0d741e884f885a316cc2eb86f705a13bfe15d8c9e8a6314c441d4ed984ba0aec1514a1985f60bb450c43c7878a0f1c2e44ecb8bfe18044ee4c9b99362e2250dc2e105ee0bc450d4c93947e324c77f8a3c81f70a2c14e841701f50ebe02283af00be01fa51fc5eb147d00061d180009c370dcc70d4e3386e238ca13dc04704f5339e0f68ce69b7b07646de4d1b816a346a136c58104d91cd639a8eca8dbf0f7c36f476d807e1db268fc0351a3d354e1ed8d529a6f139c69b853a8d3714ec2538ed90d353c960eb81b919153c8e0538c6a9e4316fc1ea4c45806e311278fc3b50791036e29c853303fa129406d460f87c2312c307800b19c93c7601b81b500e53c6e1c286b508c5332e665851482e7079c0b946598a8a196278cc46904293c5e29984690fb93c562158da29e270d6c5db4f11877a3142787c54f1c7939be1d28c7298c301d46308e6e9e1b130c2da4049809233fa697c3e31a5d3c2e05388229e130d6c2a788d88703120c271836f0c3216b434e83811d3930965ef8ba90a822f82608cc11184a153c6064c118a9615246084f078a7a129c27183db0a4d398e731818c9e0b162c3f384a08033008400c807c9e073bb410b4f019dfe324c542ceff150928fe51f8c931dfe3c0251fc5fd0c0217e451f4a858c0e2a1277fc6090bfe3bfa780c5fd0bee28ea77fc605150539f612082c11cf927ee2fe860113f5282e4fc8a0b0bf6283277ec48517193bee241848717293be60928cec9def01546854ea988e61b74292452f8a5e06ac7544e5788ae395a07cc08701f13bd60098069195a0e3a6fdc3b718a1376e0ee81ff0a0a39143a7447b9bf62f9c6ed41a7834e11ec258426d855603041364ef3892a1e02778c04704ea0642777c5f711b93bb6647834d01393bae03283ed03993ba60098d6e98cf07bc24f465998ce080432c82328e6b021439a4ee783e60caa772c5110941233646688d305d62372771c61918013b1e0af803b1d8d3b86548813915613b7e148829504be098c0a4810e9d7f07bc0e08ebe9bf3083c1f78df896f30984131837516f11cd602c873492c325cc17589609d0f010407a8e869dbb03f40964e57816a0b4c72b4ea988f212ba687c1571c121a843224c85824a2eea000cea9190a000468786ca9db702d40974ebb9d761a6a320c4530c82040a643cc870a77014c29d4ebd826e34742298ebc9db31b8450e4ed7816a395a76ac451023a3a426f0c05307b63782769c03703720bfa768c0531c2a321c41a4ecf8b9e3a7a766c05318b531161d380530372311442f4d2b9a061abc6ad4cb589c60f6c29386d90db6196c34c8cb51a55190e3218d1c9c9311f4431473586e6011439a40f3877a03ca321ce490c861b126dac5430a4d33de2738db519ed3b2e02283b901e53b260f08b8c8f771ecc0b687ba9d8f099c0bb4e1983e23862762cb6700762e3222dc1e110c50e0622d83809d8300fc7604ec38db21b6c2d68699070a000442f4ec183c23aa254dc561093d2a6654d8a990545386e1bc83cd0a2e386c28a4ebf80863a5a75ec63f0d7a11c26dccdb901013aee37085249957157c6554e6784ea399a75cc9cd14be296426389ca9ccf011c7334eb780a233620dfc32101ad06f60df81bd0545399e1c2838308fa10147334e11876638426fac05f076637d20d2c1a503520a8a75ac1f10a3617746684eb38ba6356a758c3e100e13abe07a8c469d5b07040548c34993b017c64e4eab868a14e2743c2631d0d21461de83f6901704ac428435f86be202a74bc25d04c20622742c3bd18b130d61de8c349087210c29085b49cc33814401477d808e398401080610ef9324612e8e848057011c13a8e971b4e00ac0b18c9101b1332e2d68cca96770ea41d18b3a9d53138c241853d04213a9e1d881cc9c6307b47184ea5840a2042751c3e10c1d3a862b385de9d3f138c29f85009d3b138c29e850080e301440384e9b8056006406c4e99878a0fda74bc1ed1ac53a5665d81149d2704dc7284e918b9e118a623c275188d3a3e1ef8e48990b138c29e8c849d1b0c2c0684765808e1d92719c3d91c653a2e1ad815c9d130de40b1803082b70d6c0ad4e8784ba035a3a7c54d0e9d3a1615c82a29b2300e441a81bb1b2109ee20c827b01ad18ce27186328a131ce4284427384e60352741c15f12913a0634e86d89cff114c58e4e7d86820d92737c1b910c5141e1c286630a0d395627187968237046c72a86470c7e39ba0aac13702aa34722f4c03901da32c420581250bd12c461b784e5162139ee1a285f49cf317b45314e779962102c0928d759aea1a3a73ac5c505b139ce09b845308e139c608d8e6f859e040a736c61d0b5a320a3bbc4e50eed39ae0e882368c170d6c2f6860a9cd3063c01580d89ccf036401581908cbf197c34847618a961d82732c45319923922731c321031d31c60ec8c70991332240e94e6184ba09840c7427d82fa0aec190827c996700fc6594e5f89a623d272ec8f5098e23ba72dc25d04c215742b68499031d39662538e3e9caf04ac08940e381c60a8a72ac1371ca9)))) (q (q (ReplayFast.packedGroup 6 0x61437f8a2105be289c2de827d14ae132c531427d8a22179a0c2ca67145e03345348925030a289c16f8a2105a20f42066c2dd05f20bd4172897b1442289c0668925030b0b740a882d5133d033615e80cd030a09f44ec8a5687a3273c195c4d914c50b461918efe84fb05f46d54181945e298c5348a2706660b440c0827d14ae280c116843b07a20acc53342d194d228bc51382e514c6181c510857d0876299c2ec832b097e132c52e8a5708ee05fc5f382e5066613dc76e82d092b3256c1ca895899eb33d40514dcf8556373a0cdc59b033603720d5c533035614e25b2c125024e2d92793c1a709620de40184f1b9b7e11c2529c03f10c51a1e529868717293c061d18c7093b7078c4ed40e3833e038a74dc2751d3639a21dac3b5095236c2778c5ed07be3aee2538ebb0a753b8e2d285a307313b86146828902913ae606186e4837f06fc0694ea78b62145a734c1f31de1396e25388149bf3110c40445b18bb617743b94579889e173c22f45538a2e14542e5847d1e350f0622783df078111d62bc85b108ea154a6acc6b10d3a35642314ddf889e3a8a284c5cf0a1213d26edc4051bbd372e23881fd0bd614e267bc3ff1b4933ce1f28065094a3a9a65fc3b7197d039e0738148996b0eac65f4a139426372c531452b87c2080c2f6852a98db3bb40a247618a8a31b2255c1ff0ec101a603484ab039931b6253820119ed319e25382011969189e0288d7f0c4e31b23ebc4e503c61f5a23dc78108ee11ea23cc14506a214d429c847909612aa6009839a83a70f9c053820f1ac2074a2a8cc8f00c2093c71b81bc85fb0bf4061855095030b140a54a7d868a1f72361c275008e39a22bac57507f21b0a071c34d01c5103e1fc80c1081d1bf619287e28c730c641b245d986a63c045db42818b120a0216ac10705a903be06f83f90182109431c80ee8aa315ec37286750c2e1aa437e840d0aa217624cec0d301ae09d409746a78a3a150c2f6867914c629f426284c915020ad44f0439798ce144a14ac3a5072d098627383db0d4d02be07680af19e501c614a83b107423ae401c8ddb154215b414984b1156e2ac455483d900e237e455f869b158901c6130825d15223b846668071035e06e40768a9d152a07bc72d42959d7200e45508291052a3c8c0a48a911dc22ac46eb83a9199a266c26c899c9d7f375c6bd4e5b808e06226edc4830aba2a6427b856d0932376c562854914ee173c5564ddb9bb62a1c41a86910e5a120c2e584e51cb6140275ccddb150d396e2a48ac49bb70ef475c851d0e9615b42ae8a991cb6127c1438dda9c5f0ecc7174e5b95322a8475f81c10086396a75ccaa101520ef46288abe9c8b02a47884e2f815231426edc14b09992a665508263876e2ab413180a9014e2a1c5488051082e2a5409280ed19da2ac2131c29305220a1c14a8c5107ee3a6455f83d71562098c7178a99082e2b1454a85ed1d79098e1fb83e91d320a4414a825f04c6105c0a481150259290e51f8f011485375e2ae828702950e3e1db838e9a6f0dc41ed8d369bab085c0504d8987623baa686c47d1a19357e1ad89aa8d17300434586d691ab3b8c30e48d183fe30047228232867b234416f88d481bb0cf406e873692f304745c349418a6e17c249dc05d00f9227644e894112f2136c4c1489d913a24ec26b893e913b137426c8976913707745ce4221913a088444d4c9b8bee22f2642c34104860daa61bc1251741307e02a8e1494f332145b34a5994b22dfc08c8b6a94eb2dec5dd811f16cd29ce5d485cf174929c62728dda94b704740928bec94b3049408e8b5e94a7077464d4a4f80861eac03e4209853e08224c0caff03722e22291cba103b22e42177c2ef1bad148629185211301276e5cd81dd17650886110889893b3134c4e748ed9766076c5d248e591da23ec26888e4899b133452749cd868605120d4c341035232420c6c16103191f7e4e687df176527362e985d1183d25fe1b984988d071a0c75c89cd098a13744ec493d92fe276c49e84bf127d276e26c8d8892ff25044c184c312fd23c626188f08d073ae44e68a7909922772266c683099a296c2658a5893ab11f461b89d493af078c5d549d39abe274c25d84d509a2276a4e9c9d3098a13244eb49d393a613745394a4f949e294c53884d714e5294e26284c114e9293e5298a4f097e2942266c4cd09a229e261bc4d309961e924eac7a910f2133c43249c99e4e30dc53a8f2914e5271e4e389c913aa276425d89ca93ab12f426a8a589393271c4ea8a51099229c24e3c9c9138e130c26d8a4e938f27244e384c113a5272625b84cf099a2722067c5170931031e06780c6834306846ea481b824a342a27ac5cf1ab506b61cc839b08ee06b42b88cad08ae13d440d4f3180a236b2797c6311be5322e0dc83a9191531e61d48c789d6304e4758469b8a861a6a0e9c4ed013e083c6fc8721014214e4627851281b701541ee80da801f196c58e8201001e074a697c1391a5d3bfe0be8efe9bab067401842e985d202f46ea45bf8b7e17ba796c36f1a0531d604283ef18e93cae1db83f681cb1c6c1a8814302921f74072811282f300dc037417182f200140b84d1989ce34626f6c3e51bd9325e2ab8c968ad715ac2b284589e53130c4eb407987d201e44114e6d86ea39b2793cf271e52275425c89d89e53134c2638a709e4f) (q (ReplayFast.packedGroup 6 0x2ea45db83690bad01e65ed85e705d62f541ba8bcd158e2b142d9807900361aec5ae80f3161e00e41d2891d1a5218845b9864b06162e1c156813702ad1aee5ea8375179a01e402a8ced1df20ab41858b728bcf0bac2d98bd506ea2f3403c801b005a03ac0df8b73081604940768717161e02945ae8ef717b50bae2d98bd506ea2f345638ac500f20f2c00d802d080a179c58786bb01d603cc5ae86ed170e0bac0998d390c521ac45ed8c8d1c82045c5b98d7901a11bb602a811d1a162f6a35dc43d0bce2c3c2d98375179a0ef41d187328bcf10142d98375179a00e41d283830d26020c35d8b870bce01e41e5801b005a03ac0768b731dae04ac74646bb86ea2f345ea85b3007210141d283830d1e320408e845108c1179e1ba8bcd00a616cc1d28d9486170f2c00d802d1dae04ac18580d885d70f2c17545d986f20dcc2ec87a1099e136442e85e710e10f4e1e986fa8bb30de41b984bf098612dc3d485e70f3d01e62ec83c31aee01e2313c4bf0c2f130c3d44577879a0f0c29b88710476120626c87a080f31764240837900460f0c1ba8b0f00f22d740538f0b013a35bc4148d870aee2f8203cc0790c2e16bc029837317860e9401c8481047a186c66d807302a234e431586991e1908f61e683c318961a54639884317c101e61b98bc30b5e0e942ec83cd07960de401483c306ea092411e807916ba189c06d8537068a18de1b3828b0961189e388820517c1185e1b98bc30b5e0e9440483f50e29179e2c282688bb312042d78bb703ae0f341bc837307860dd45d4836917860d542eb8b0f007215140dd87af17c21e54311826b0cda1ff429b45d786aa1c540528b5d17aa2f6c093808c890316bc2408ba90e3a02a42d98b0f074a0fd441945b386e62f0a2d7c375179916a60fe81bb046115f613587948aef1c6428f87248aeb340440644f990c21e7c26c886485c30b843dc82e70fb50b8617082df0f65120610f8bb706d20d5440c446584561ee2212c3cd03e23a9a1f9c1bb0c4d0fc62c5849886270784723430f83720ea427c4299851a0a6217cc96105be0bd44b242eb805a04441878114857b13b41f38538811b0f6402a8139011a0ace6748784856307bc28b41879b8235b20a9cbc11c3a2ee2019c44f1b2d00562c585110a16125401982b3002a0af424683b102471094256401580660e8402381830036005400b848d092a142c2c585cb07e20f546b585e30886054c49e812d02120c4c74a8123154d054e24a8a7914b211546d28123955e39dc54b40bf82a6049c0918b6a806700cc0218495017e2c0c55283a705622ee205fc04307520e8c54382b1160900ce24a85110b1600cc159801b002a0be41f98d6b0a160f540c182eb057a061c023848d0562369421284ad08aa04b405f4033857a011c0218033092a142c23e8b6715f22a541c282b10d122da421286950a762dc217cc18305d6061c0238015002e12342858c511d3239b42568683017e10ec2198dd7080604c42ed8da4817f1a0c21d8447017e0be2212c3e7084706ac390853287a3102c6ba887a85630054009850b1cda0f9415842eb8b460baa1aec3e70a650cae643838485fb119443d42f9948e27142618a4885e7004c00b842708060f141cd42b185620e6a177cc0f03fe2fa2175c59f0d050b564fa89a9045e27c2159caa5008601c41598a86857b0af400d80150a1619e416a83c50fba11a414b83b10e410b561f383d4857b16dc2d08183091a31041488da50cf20af46268297051212c43a0868285a30a5c2588468857b005400983eb07360ffc66b42b380d6087c2b782870526072c74b8047152a2a940dd841b155a2b14205854f13a10ac62d285bb19ed0ab64bc8bd484fb035c0df8dc684d3127c0f7849883870f842278b2483370f6c42b40e3858e038a0cac0c11b9d06162c28498830330dc5b140198386010c0408019057a06220a9cb65175d053e1a183410141037606e8a80828f0d040a740dd8b1228842c38a4b0b0629a42d58447028e28bc06e82dd05d6289c19f8366828f16245108447124a161c52580c104ae161452b858314d2054415886710cea185c31b86a902a503760a38a150b12288412b858514ae29a42bd892501820aac37286710cea185c31b86a901ba054e21989250af620f4526859d07f2037c2118425123211d41ec844f01c3332423840dd8c6e162451082ab04ae15640cd8a5d086629342ce80e101ba0e4c0ca84b0828f0d041628a810b0a051c4e7814f84820daa0a3ca57099e298a066ca67030a28840a780cd02a60cac517832714d218140a3830f144e0c9c53489cf145e15dc15986e5017609a40c08a4a84d315dc51782b304d21b9401d86050b660ccc12b8599066a249421a82ad149a1bb437886bb0aea1c142eb848106ba152c32b4153819a28bc0a98a66830b053c0668a2f14ce0c840a9ca63030a17620a7c0cd14ce28bc13e8a6905a228843028573056616a4302857312f61bb435d814f133e054c492843d149611746b282ef0b5e289c1858ce085a3299c066897b04fa29a4517860505660b44525845d05f90b463028573055a0acc37687270dca02f421e892484fb299c5318185899606142c58a56830b136426584bf139e295c52e817f0a2221aa066ca2f14ce0334534818512f6298c1798a2105a213644e7418594ce28bc0668a6905ba) (ReplayFast.packedGroup 6 0x180c3e040f381e61c7411d807906e615245df4169803600b4068843d01b103ce0b48d9d05de05a411d837906e60dd41828243065e0c6c3c484ff095a03ca27fc3cd06f20f0c1ba86f10c6e14da197c3730f820c6e4eb8bbe860b05a41b442ef82d2092c1b44169847601e41b9802307860c1418d831f060e0c5c0b48c11065e0b04177432f84760dcc60880790dfe38941978373181a301c0db87a482d30dcc12582430dfe38941978c0702d21e243c881cf0f150cbe2a487c110c213fc43f430584760dcc00d802d060a1bb4197824b0dfe13e41c88a810b0e036453c44f993aa13e237fc37906e600bc00d836d093209dc0c4432f860a08ec1b980230786304419786fb05df0dac64283430de20bbc3e746fb86f20dd414582c109621bfa197c391058a1d04197833f06d51bb611d83730dda30443b146ed86e6092c3b1874d0986133c26c875f0eba1d9c2c28730860b08ec1b9824918221d8c11d83730492304401683cb060a044c18e8315003621fc37680d114e91bb603c844718c621e41a285f7110505ae2c6841a82d31eec0b4816b0fc919f603c8375042210dc40a83950866203a156c2ad107116be21c88468b4f222c2fd888685df028c177820504022f922bbc57d0aee1eb22bec7a5058220622bbc6030f5112061bc83750afa2052175c36b103908f614b867c84770bac11d8079079a0de41b983c306ea16bc2d3854f0a862b5c607823d0aee0a2c16285ab09621dcc29988150b6e181c439423d86e608ec03c85a70a9e2b5c2d782eb06f20dd42408211061616c437685d904d6275411e88128bb321c4265885c890308ec1b980790b4e153c2a18c0f0de20bac1bc83750bb20a2c16084b1090221c2378c3cd06f20f0c1ba82d08bb308ec1b545a785d608ec1bc837510da09ac258828b052e15dc4ea823d06d62062175c6f10e0a169c03c85af0de21c1431384a504760f341b983c30df6153c25f8ad70bb2207443284690a6e0b041b2819f05d605fc0e246fb80f216bc37887050c4e129411d886110f2206426282c110661c4437d82930e251c4603c83cd06e60f0c28b887f02fe17dc71181c511060a5c0cf89408b5f0f341e18d810b5d1bee28887c10b1616c43b98e7d0b7a1f3c0e787fa8c4f189c37d88788e0b15dc38282c51032130c3ca46f180f21c442cf83911bae15dc38285ab0de21c5c39384c30c0e1e7c28887ac8e4f1e942648719888620ca38bc4b7097a1e92388c23d0b4f12e425b8878847b0d4c11d80790b4e08f2382c2c90aed08f61b9837710f20844432854f0616144456b8ad90479169e1a9807906ee169c30485ff0422218444185110b4216dc70d8da50522310236bc5a10b6e1dca35dc0c117e1185e0e787fe8bb30dcc1ba8c0f094e3022134cbb9094e2f02122c585093d08ee35d823b04d20dd41bc84ad079a091428a85130c2e176443084b9097a21e433987a48bb312dc2ec84bf0ce6219230bc3cd0d7608ec13482450a2a144c1bc8375095a21b442e85d9099619cc438426986ea0de4256807906e60a1c1488adb15ba2b8c1b383591cb509161e680790476091428b8e1b0b5e1aec1bb8da50dda09a22d7c37506f212b41b98adf0dae2b92134c0790476091470d8269030f00bc00d818684d30f3403c823b048a145c2de837506f212b42d7826906161c1430b84bf1115185e2fe86170ffe09040e787d08e0b21c42fe88748c2f17f430b426980f208ec12285af079a145c2de837506f212b443c886d11061fec2ff8819039e1f3c12086fa848b0dd41bc84ad06e609a42888585042209142ec86ff90f221b437dc4c70f490e5e3e787d10c061f5211dc23b07860f346c0837906e60dd41c88dd70aee0a2c16485ab09621dcc37885330b6e0e5a378c37906e60ddc712849f19a115de1e6874102961614289423b87860f3435d8577094a14dc29986f1098612fc25b886504761ea2378c3c30aee129435d83cd0a6614dc43c84b9098e21843d2823b84761bb46ae457787860f3435d807906f20dd42bb886d04d612c44ea86fa8aef1aec1e183cd00f20de41ba857704d612c44ea828b052e06ac37f86f110c915de1e183cd0a6615dc6ae86ed18dd1bfe03c860309b21e7c37687ac8df70a2c14b81ab10c21bc6376836704211bb62db872a8d7701e41e6837307861aec3768d8115c91bb61b9837515be168c36bc4a70a8621b235dc373154a10922f3c5b706150846108887f10f2181440c45d78ed61d8c30187668b6716dc18588830bfe21e22d7c7cb0f8217f43e1430b86161804304888a86570cac3008607111d0cae44185fb10fd0c2e41285fd10390ab60368742842308444108603103908463048607110d01e61b98079178503ce26187bc80f303cc587803904222f7c5638ac506ea2cec2d78079079a0ddc1e185150a2e386c23e8da50b6e108c1958be0847b386c2db8da484230dcc5e1848306e62f0c2d780f3161e0e9401c82ad00f20e14344869301060c2c38784e5042208f40538b5c861716bc0798b0f00a60dcc5e183a5007213dc03c802f1b9a078c5db8cd900e62dcc0d78da6855b16bc079837317522f0c6c88b0e81e70dd45e6830b01e60ab2185c3bd07863832079c01b158e2b140798b5d00aa0f745d486d70c5218645638ac506e62f0c03c82eb06722f7a175c3cd1d4d051e1608146855b))) (q (ReplayFast.packedGroup 6 0x3043f582e3196e1fec2eb8259088a1cf415b80df029a1dec6c3851d01ca02246b7820f04960e5c3d28197040d030612b819900f2180c06084450e79030612b819900f205b406e81850862180c42a82a90b4203cc10f807101de0d141578367084a0b742b9859906f20dcc0ca86750d5210e442383f9018210342e686ef0422155c24c8860855f095c03c80dd0c061bec0774195832a16ba154c0790c0603bc0b680dd030a0d1437d836a84af03bc03c816d01ba06141a2825706d60a2c160826d86f20dd431384b110e1095e06e871f00f2037412b839710f205b40c280ef079a0924177851709fa0aa4157861684af0374077825704861c7a12bc0dd01de01e40b68185068a0dac1ba8379187621c4160862683330374077816d033201e40c2834504ae20dc43c826d06d60b0426d857684db037412b80ef07860b6c13687a885b7037412b887909b620da157c3450b860b6c183844885530d2c5d982ed0ffd095e03c86031066095c26e87a484af03bc03c86031066095c1e1826d84960fda12bc0790c0603bc0b680dd030a0d140cc836b09ba15f20c2c88b0c06220a06ec443087603bc0b680f306ea061412b80dd055a213c3fa8dc1086e10cc22387b110ea216c3a382a9055d06160778a810aae1bba077c185033209b43ed8df9033210cc407843b101a03cc1be88131b8219f43ca844705521cbc03680ee84db0e440c2416d80f217ac0b6826d0dd90b8e15c833f06060d9a136c5fd0bf2221a0b6c5eb00f205b421d826d04ae0b8c3f9830b81e60dd42198443088e216441c874306fa0aac4338dc1086e1eb4157887284af10ec12e825685c701e42fc843b04da03cc1ba87eb0866110c223885510661cf40c382ab1b8210dc3d2886d055f01b41ca80ee84db21342fc884684af167c1e683cb003600b422385890ee6172419f8303196e034c140421184ae121c23f8d8d04d905b60cc816d00f10666108819906ea0abc6e084370f5a21cc261887e855f066443380f3088620e41be843b10990666108843b033201e430380f3030e1c620ccc0790c0e0de41bb83751b82161421b84470656211c3d2873d10da10cc650857b055e166c0cc88550ff6037c12c833305ca1cdc338833507221faa156c83f10d20df4427421180f20d4c108423b86a231020c3c86106fa211a0b6c8210bf2206207fc5831bae1b5a079c0f302da045c00d802d01fe061c22084ba830f05b408b80ff003600b4068840e81ff0e44079c0f300f208440b6823b055a1ffc185802d022e0f2c0898373189e1dfc07f8ad50dae163c0c342ad855a103c171842c861703cc03c830b103201e4079830b064217fc441432180f203cc1858878830f045c1b98377030e16340b4841a847705b408b823b00f2006c0168481094210fc2de83211b1612ee06c840e894301e4079848106162062240c16d022e30fc224c3cb005a1c6c089443f8b4e18142ff888e85c708ec190816d01e601e412e858f0dae0c2c40c825d0b1e1b5c1b985ff100a0b8c5d5825d0b1e1b5c1b9832304ea13fc3e5442d82da045c0b4440f82da0dcc53c43218b1e16f418685e0830f212c08b801b005a1fbc06c80c306e62fdc08b83cb005a044c52d416f86f20dcc701416d8da603cc11d8079005e006c0b6816f104217941928327030e06240c8858b1b82177c2f38818830f03cc0b788210476179419384fb0f7105be079823b06e605bc1b68813103212dc267848082df10b403c823b06e61f7c1c880f3103208ec1b9802f003630440f68187032105b6369823b00f20dcc0b787df087e0c84216816d03da0d6c605416d86e601e411d84bb0892181c1bc8375081e21843f5843310aa05b43d28443106609ac25044bb980e173c60244a1872a21b2224c37306ea30642e78c16887f01e4303823b0de20dcc03c823b0fbe00bc00d843f0dfe398a21fc02f003610b46e08710885b01e42e580f3042105be36980f3047601e4017801b02de10b42f28325064e10fc0c8858b0b66177a21fc23b0bca0c9c03c837309fe1f0c30487c0885b05bc156c0f3030b084403c416f8da605bc3828185055a0c846e342ad830a1fcc15682b50476103c4338373003600b42c3884d085a1d0c250827d018212145fc442d86f20dd4224826b107212ec43942ad8fe608ec20788670afe1eb40b6844706e60ddc3a184a1085a161c20d88590176037c21f82ad0c7512863a18373003600b4426827d0d75103e1bc83730941061611d837906e606140b3886707221fcc2bf843b109a111c3a1826d0cea1aa4219840f10b11c16017801b0e0a061c388c391032112862c284a08e0b05bc3e3823b09f505be369823b00f217940b78601064a0c9c017801b0b061c140c886f18f8213ee1b984fe82df1b4c11d85e5064a0c9c017801b0b061c140c885df0b6e0dcc3e587f50de221a427d816e8e0b0de44bf46f18b0608ec2ef85b711051b4e37887670da60e443a846d38de21d9c0798755047601e41e6837300360ddc1e1802d04ca1c1439480d10e221dac2f285830836177c6b3875b0eea16f43b780c1065218045fc8bf717da075c22884630d6e1394369471181e61d5403c86070ec51c1637884470ecd1bc6079875500f218243b146ed90f2220c2fb887e8c6f226c5df44ff9d922efa197c3cd07860c161a08eaa82df05bc60342ef8f86) (q (ReplayFast.packedGroup 6 0x4a45ea421b898e27ac10d8a1f05ce2892108ca3f1486324c10886031481131e1a98a1b13d513161d48c708987049412444c18b8e0b5a25fc0ed00a23be21a5c34b1b920b5a25dc127173512de45f88c105be230a17dc12705f6356a256cc6d0139128631e8e508903191c322863f18961baa23fc05f1e3d05960208165079508d60ff81390469092643d86b504910bf620582fc88cb07d428d43bb808a0eec1bb44498aaa2a6a220ce23072e3104211426f83e609ba21fc5ff130904067598681020110b623e8cae884b0e8478e440f83e609d43fc440d83e60da21fcce230ad611642ad849e875f0ebc0db8afc87ab071403c416d82da144a1e6c0b7016a11621e5c087016a00c21e3cf190a6d058e0438d1704bd055672e84d911e1032e2a789ae818f058c023808502aa3a240c780c70192032c05943c3808e035c76d80b2876b31c457e43af837626021ccc0391a820e121cbc2970e4211a21bccb4d03b62d3a015c1ed00550dde208838c86eb3c0c647437386b62f821b2c11d1d250d8e263860c866b39ac11c43339a2a0e2a197c5eb18ad0cae1a886f6864302d406b430f8c321dda139c61b055502ce13980b2861717545db43078fbe308a0d4c1f31ac5016e010805b03520622174c2e917520d645cd43038bf623e217bc0ed1d610bae00b8d4885d30d5478942e3844a279a170c4051a150b4e16983c685b70ab422c401b803632f20d2c01b0349068600d81a0818f006c06342d9803631d215bc01b1c710ab600d8d6a84bf006c1ea4031803600c212ec1df111109366d58db8849702840308351028909262058460848b171c16c42418db238fa10ec037061d06660ef8ec6830f096c40f8cdc82df139c1008e81102105b61918c9e82d3068c3904151810e115c3c741138b221f1207fcdf51b661e044828dfd085e0eba079c5fb0bfe23ea077c41d1be9033e14b80690be1030600d87dd1e42310203fce5f11d101e66bd87210d0500be1f283ab07363bd41cc402d8762368a00dc0f300f2006c077402980aa36b2011ca971a522aca00dc01b087610e40b4401b81fe01fc011816d02a2006c1258249005e033a011c345058a0d9a00dc07f01fe0d1400d8029004600b41ba86cd06c60a2c160824480ff030403c884d022601fc3f94113822605b403c816f04ea3bec433411381fe0d1403c83cb005a0304426807f0fe60b8c65b811314b21daa03fc0c100f20c2c03f815082db03fc03c83cd060e145a07fc07902d901fe1fa816880f301e410e807f019f0de41ba82b704d613e203fc37906e60fc203cc19901fe05441e6801b00460f0c1ba807907ea111c21d8433019e061c21b8dc10a6601fc120824d0f2a1cbc40c880f102a01b428f8b38849b180443684c90f4909063d884c910e908760a883cd07860dd41fa81690b3e160c12f807908760ab436b85b105b60a2c14482bf058a0b240c384370a2214cc120825d17360934053821c85b705441fa874102d1090612088190f4a08a43e0424184821ec43008794855b05441fa8dd702d1097e12f85bd0b3e160c3b9426d863a367212ec2e10fee0ba43ec42459e4e09b20c3c0cf0aea061c30082ac848308bc232402f82de0dcc017801b065505a60b480cf04820c8443c84c110e1065e5b781dd16c50616143829105b505a617b81850b420f341b983770b6e09740cb858d1b16178c0b4841a832f01e41228185019e061c3048196848b0cbc122425d86f20ddc12e4245830a065c40e8245068a0a1c16d4185819e0c8417b818500e2087c148828710f20bac2c5837906e608bc11687a906061f0a197c0cf06430de41ba84dd098a135c19087a485ef0bdc067432b83120db2190c26b10d90bde06082f6860f03040a883450492353463182990ed611243a1814d028a1e0a17bc87f09ae221a0c2c58b0dad033e41982f7019e20dc1bc8375097e09ac41740cf85ee0b2406787411071033e17b8185106620bc2e580cf096e20b217bc2f7018220e217bc2f7106e20cc03c80ff107e18040cc880885ef1e6426c883285b701c410f836a832f212c41b837d10c9054603c819705b61c5438e82f70c12313c38f870b088e0544383430382fe3b920b4c75702d10bde03c81970e2a1c74300872484bb09742c7857085d30bc43da42458b1a1b5a120c37906ea0ba425641978e3a0b6c12083450b6e16840cb81af06f20ddc12285710b16160c27c424581e60b6c1438071043e08ac1b2831d0e1d090603c82db0e4a1c742fe81990e3d065e16d870d0482065c392871d05b601e42fe86730e3d0906386832f04820b041b54241879a0de41e1837504820912177c1df172d0bb606c8a5884db09b431387a085d30f3400d802900460f0c016837503563c9c29942db81821c8a15bc2b710f20adc43684b910c10ade2ec84b7097e2192122c26b0a6d05b6060816d111d033e1e6837906e609142c2817f019d0abe5d585d5177509161bc8373048909b6136862709b221b2155c03912390aa62c08eb884c30d1431c425986e2098212bc2ab05d1086e17b8a1884231804542420787d60ed20ccc583150101a61f58068832f0d1410d40c18b9603020aac0630ef903e61dd80f8823304640aa4195824e38ea0c2c37906ea09aa06ec11314b103060cc80dd01de05b403c8023030a0d1421882570b32180c42a82a9043e) (ReplayFast.packedGroup 6 0x120c2a58b1516d909265d18b630302120c22782488c2f2f445dd8ba10c2e2f3a35ac6b51a4d1e0e6998b168efb1df47098af916062c2c2728b090eff0dbc6ef868917fd1df67098b068edf0f9c2768396884729f418e857312350e5e2118397018108a63b782290f0e08b43d1477b8e7e0852114c76f045e08a43df4779890e2e42220c4871711033606685a70c0217f451542d187ce13b43af844118de07c4168446987ce13b4299846918990b462b9891b05a2313222dc1b708b5091673a824504bd156e2ad8ea08baf175c35b45098a92142232ec48503720784630445b83ce057c22d865d1a5915fe2a5857e8eef021c397801a8a03173c2a485008ee71dac09747718156225a3b7c793102e08ac3db476b89da31bc19385128ecf0f9c2768761088207cc6ae44d7932a266426b89968ec7162c23b849e85b70b6c12f476188460e5c626475f87ce13b415884410a251c8e2118c41078a0a5c39043d5808a0f52048c3e118961a84048847103fa17ac15e43d5810e0f9c779872307721d6c14382931bae2de41ea475d89da0f9c6c081f11d6a0f146ae858b1a791d6e27683e71b02058c3c0475797a604745c24755824a2f4a3a9c0870fe204bc3a94681843e1a043bc4751827234cc3228da881cf04ac0208e9901ce202a332c54d0cc91d3645888ab045e22ba1afcb7314e22daa127c1ed06bd016e127805b04a91d1e5e983bf17751d0e53f88770e511cf601b803516c11cee20285868e7307244e4473787ca0ecc02f8dfe81df03bc5cf45e187c604e42f08d2e8e6701c4545415582aa22da398ccbb1cd919f60f8867c8e5f115422b8da51aa9171e44087e08acf33ac422454192b2255a189c485006e06e418944a387c6128a007c541001d090e12185c682a3159c0a841cd87560732386c3a30e191a0610f8680878b0f3c1e245a587b61692104c28b041102e622a80b8835b3b8c0d640c78ac2031a02dc01300b5182e2a3860a82a3157c0a84729855a177a393c5bf1c391c9639c8ece87e700e41d483f28b330f6c2cc4723877238320e6c3e5039a379c0098cfe8e3f0fd4531471d853a12bc652471980e22a9238bc2030dea1c566838f06826b04e409a8b808e271cec2df892c8af714f458541df83be15ea388c54309f51c3e2df8e788af7057c2bd470d89063b0a385c39f15551bae37086ea8e0f316c5b0402b825600aa1afc35f04a9097622784c28333097432e819885a70eec07c85db05a50d7e1b0835e8bff07fc2ff8c008e0b01b4448416f889e05ba37fc11d15f51bee68388068de33cb458b46ef89ca212470545198d62114428c8d4e8ddb113c69b43cb808e0f2a375c4e71d491b5e09a8ceb1a091b362298d36801b00346a245c58ab21f9a199c4f119460cca251cc4b040a370c681449189221b3216bc2d70b8a128a1bbc0bf0262229a179cc9905e60eb41bb46d39aa214ea185c5cf06151b36669816288530fb403284290959183e227860e8d77179450346a9888a10d46d142b3824e04e41598d2e85d70bac068468b97b236f45c9445988b20f341fe80d28d03077447645298bda14a233ec5db0a2d173624285cc8ceb3b6419646278bca395c2ef44c9807e189a16ac2cf05a909e613c84c88cc318c46be463d8c7a315232fc6891a75195e2728d428c73212434446278912197c69d40e79a36039a30bc3e10a961836241833903fe17fe34586cb00123222255c3a3095517be1f0844f1621070e2a581c285bf0c7c0874173836e12140b9411981da0462120c9b713720b7c4de400f87be003c120422393d2088c4fc45e781da24220e1c4851b25069e0d3818e82d31c840b4893a80170f8422781c30012002c27281dd03fe25222f0cdbf1c1112f625e85268bb30d540f487d70daa19bc3b845d78e5a1dda2e6c1b70cad0eee1dd8d150f01172621d844307150bbe1778bb48b8f32141a087c88b7f16fc2f785c104bd170e0ec8b968a53080429445bd889e0dbc0b7c54707be05ba294c4e71b7a198429445b3924601b44e145b1937a3b2c4f045af941217fc4fc45a79452297c2ff8a62887f260c21f89708983297c53185f714c1128e26084a3010e097a1e2c3c51e2d16962a28e588b370f6c75d457d83ba15f22ccc1d90ec109de249827682271694089420985260822130c2b904c106b604381ac8b1313dc4ed4587808e26722bfc1dd11a1048e23b81228afb1504633452b8a8e14aa23dc47b1b65082614e82088af70f8c68c4577810e32ec12f45758826330a2b9c5590aca178a2abc3911502086a10ac305042909de13b85dd0b2d09be160826e8a3f0fac03480679dc6019a27ec391056a062a27dc8f511f217dc47b406780ce34d415144cb804e0ab2181c8d9060623da25bc4cb11450cf619e84b70c12180447e44b791ea17fc47c412982522eda173c2e7096d132e26588a489f325c44b182df12b9136e1f5834d18b90be617c8971127e088c4a842f985f2089c112893885f324dc117894e85cb0be44a9895f05ca2552079c8ff01e63bbc46d44d99176326c45c435186a203020edcba903b62eda264c41901a9131e09f86f685e328e42688a3485cf0bc41738d9885e3232c17888d2867b236446d85fd11bd01fe03f84d9099e23aa10ac1ab042a14e217ac8cd067a0b9417a88ca869b0d441a68538822332ec088412996e6))))) (q (q (q (ReplayFast.packedGroup 6 0x13b400e8ba3174218545d48139089e097c04886450d121abc0ca8b9b01622ddc08e84630b96357428981f307f102c602080b51d5e04ac0698b89080a00fc2208388811b173c2a68a3a805318a435e845a8023036c0088b0b16122bfc0058b068023004409a802917a22e945c18bd7089e04741f084811ca22f7a014c011026a00740468b8117462f3c228836f00520f745e38c9d035e120c2bf408d80220234005836f16ee047430b408d87c2004409a836f16fe02c45d04011877a0f9c00e80e517a22e945eb80111766049c3a8808d179100461f08ba5089e2ae455a8ab7157602d407e80f500820dbc05d8c470256395c5ca80d10b2a034c01f8265080a104c343857103fe057c1038d4b129200445e440e5803a03940ad8bcf17620fac5d1415b803a03941b7815b089e0f8400588491c962e6a0adc01d01ca2e845d7835503d20f842a5823481cb02d407a8041188e04ac069840501ca056c5d184c91725056e22783e106de002c424865f171103965d084c91721036e7228b0b16122c1c22783e106de139442486cb0906140458740b188a600a627281dd03fe2c8c4a486290dd10046314805500521ac432880110842107c22f8177016211d201ecddf0efd007600e8b67007a007435a40bd83763714324403d803a00f405e83bd07622caa01ec01d007a0f9c27683dd00aa02f41d083bd01b62cbc59685eb19ca04e42278f1a817b00f400e83e716062ef453c8bc31c1a056c5ce86450385007605e8b6d017a0394035803d0112007413980ab1bd909ce1f0803904e637cc09c862d0c9609dc4f782d103762fca168c3e1007204e44f78df30c5a1afc1f384ed01b617ac0dd8e7317d509de1d28bfb17e62fbc5fe811d1ca109ce27683e7010e097c22b83a916d213b41f3803900d631cc06d861b0d1235fc1c281af08fa144c39f808901562d8c09c823b0e9900761f080bd01ca01441b7803d09da0f9c6c0821f00e22dac6f98139089e36b4314862b0c5a107434c86bf08e217ac15e8533094a0a545b483b11bda1d1411f801d18de35746ac825f0ec61cbc52c414183de1cba05ec0bd01ca03b4028827314b233b205ec03d01ca03b40a082d104ee02f2168c03907420ec42f482f7185109de01e80e501da13b41f3808704be115422b8051043e01c43ae80bf19da09ce3c880e482830f9c276827281cb03940a08af882e331bc3b18d5c828300f427683e71b020ef47068b63152a2db45b58b730272113c04886450c9e39445b28a590282097c1e2817116d237d4103841d085610cc65d8dad0bba09dc0048e3516c2075c6324171894a34e43158699074616d20adc3e709da04e4048844d04be021c3b4868481cb039432b82d1017b02f42058089007a314405583e709da04940ad8c4b0d42116c5ed8ba3178e153c1ad8df5086610ac5378a4914621374182836b058227420adc40b0d121abc43d842d08cd02f6044803d18a202ac1f384ed1b022e845e28bcf155a2f5409c8df5040e0f841ad841d086610ac321854f16fe141c0438cd7089a32ec04885dd04ee19143278e350f0e1de40e1815b03ae06dc05e81708caf0e841de83b10e8d0b461f38e0d16122c143c18b0684930f9c27682d10ebe1d8465c40e5807a0f9c27680e507420ef4639868919622c1a072c05518a209241f384ed01ca0e8c63940e58c8a1a2432b83e709da02245e78ba117aa04e42a781c30746045c06d80e5133509260548b0904922c1a034c12501da00d40288e910d6e1acc396861f00d11356076803500a21b2c30d80698a023adc26a806e807b00f40348b66807b00f403486b5977a12fc5dd40698f1201a45b743838d6a0e0a3c4c06916da01a401e878916d51e5627285008f27317c5d14069807a01a43c8c82b179d09ce73782728f13113c1f0836f0f111e2e1d28bc48f1318e441a406980d200f23c2c0ed027237cc674815a80d300e41d482f6807b00f40348b028eff1b2c2804069807a2c2c01e80688e8f2cd46948b3680d32be45848b0709ca1dfa01ec03d00d22efa30bc4e50016113c6ef8ba90d5e3a42034c069007a2ee45dd8a7906e20f745de8bc3089e34c427a445b87c204e42278dcb1a9500f60348e4508b600f45e48bd100aa102c40d8bd6807b391401e87850c2d195e1d18cb08c2f2f1402a848307460e143448c4b0bb333945e744c3824a102c43d84c30d1e113c6408d2717b5141e09880bf06d225c2255cba314e22f6a22dcb6316de12ac5b443eb8a961762124c40b1035078e27281e30a0d070e09c8e5080d3185c0348b030c2e01a4585861700d22bf457c8489160e21ec3478c811c822c22034c51d00d23b145df8b8d090a2ef41f081390386116c5ce41c3977a37d420e874714f22f0c7048d2109e901a61d983eb00d22dbc5eb878317a101a61b7806916da04e41f08df5083a195c5b5406989060fac1b683b31c5e1e1c12481e700d22f3c0db8c0317b501a61f58787090601a404481390a96070c4d08ee1038909261248ba08f0f2e4c3c18b908efb04e46a146178efa185c3c3878916622c9c5388b328f130fac1d8878916421e0c5a147898f12002c5388b448f132c645d481250816349c62186b28f0f1df430b8b3f16522d0459e813906b6199230bc6170f0e2e745de800b177d1e1e1d983eb0f0a2dbc3c18bd68f0b092427281dd0bde) (q (ReplayFast.packedGroup 6 0x1a45d18b6d17b62c241ad803500a203b405e815c80d3002c1db8417017604ec0ab83e704c63144559806917ae13b40b18c6f0b92091c6bd406980160edc09d84170176055c584826300162f6c2e78ab3082e2db404383b707ce13940ac8411082a1e3412f844d00d105661c6804b06262e4a0abc0890122021c00583e704c601fc0a884ed198e360422a845709221d746ee838a82a32c2c25f8b6e80ff04e403f86450d5e055c27a8b7301da2c3a03fcc4b0d4201fc307413b8176002c3c083bf027605442558bd682a3002c4828405077e02ec1db83e701cd04ee02280870ede2de43ad40e7889e04e4685846100aa1abc35c8d330c9a2e7c7288bcc817702ec5e7800b082e034e09c83e116d62c1c076856681772f3c0058905082a10441db800b07aa0efc5578aad017605442e3847a817704e45ea8ba1178a39446748d38816f0f847978148816318c40a440918156314203fc4e108b500761d38bb880230ebc4c0400d89ee07dc5cf8b89074a0752005c00d001600445ce8bbd02722eec22780910c3619146d48bab003a2dec08e81c3178500760068011173a002c00e8089017600a458180ab171a01442128c50801b002c0088bbd001a2eac5dd844f024e2f0c1ac80e4801b0044005801d177a0f8455283e709da360433e81f1177631bc6ae8bc30b1611a4013847704be15c41e68cbb08262dec08e800d01d603d436b8b02801b161c1fc400b801a00445ce8bbd177e002c5dd400d8022003403f8bbf171a2eac0f582af1dfa0db40fd86ba80ff00440068bbd0272022403f8143177e3bf41b68bc30a92268203fc011003a00345c68bbd02720f845df83e70112034c5dd84ff089e13940af807f160601446f98c150c5a07f435f8e2c80ff0ef405480e6801b004400e8bbd177e139403f8b7b1d5a2c0c02883e117760034619407f802200745df84e5177a2eec0148bab032639343578bb91896384c6f98b028053311c21e8e28804b162c3f640118052004403580890276050c01280ab18a237b42218c5107420f9c27681350e1201fc12f402580520044056813b09da00e40128b8107522f3c228811d043a2e4c0f78552804b00446f9862d0d7e18ac30f83e1027604d401483e709da014400e80b113ee056401280b705b502c6015832f016105666f986290b5a00e465c847d07523ac41c380eb0e7504ee008802907ce13b40358089010e097c09d80ab18a237b41d0844300ff0e5c6378513084601fc5d18f0917b501fe01c807f199904ee01484ed07ce021c12f844d0022360410f8071028202b405885eb022208745c9411187c204e478d8df281630f9c27682bd0a6608fc0b840ad9bda0922015cc79172100a60158011005202b43c98bd6815b00440158029007237cc314862b0b5a187c088402980522f5c5d88039179e175424183a903c500a66f9862d0d7e18ac34c86290b5a18c409c83e1043e01c401c836f01120f9c056844f029211c427085eb0a7214cc0d5820d094a0a5401483b100ce3b841d48ccd070a133c4cd402b802202240158143026a02c45eb8b81179e1e4c41a84830752087434485f31726312c6248bc703da363c68883b1039e262a058c02b026a004401c8df30c5218ac2d6861f022237cc31883e102761384058814986de221209dc21f00e237cc31686bf0c561a6431485ad07c20f9c028836f003a36040568f31089e107423885eb0a7214cc0d5820d094a03c414a802907621d14033801f002609c470280d7022e0b82058cdf30c520f841b78bd11cfe2dfa015c01101622f5c3c98bd700a2007424183a9043a0e645c981af005502c6044801d01a6004401c8df30c5218ac2d6861f016204463ac80db906a2e92069c12b1dbe0f3c4058d1b0292383c15080e904f215d43c640b1811200740088df30c5a1afc31586990c5204e41f0812b1dbe02d41f3836f1b0202c422784710bd614e429981ab041a1294078829504f200a41d884a90a3e3b8408840b1802237cc31485ad015b20d45e84029963a2f22008c011003a02b40148b01160e2c24093844f027202443228e3b161d00a6584813907c20dbc0588afb08a62c1c08e802915fe12040e18b0e80530f841f384ed03e2356401440b1961204e454383e709da02240438e5704be113422a875d0156314404883a108721a247148cb315f902b61de83e71c1a007407a8089016202b41b482e901a6050c09a87cd025e24ba069c3e709da0ef470682e906d21d4c12f83c5089a03d40208d81011202d422b80db022e03945588bcf17b62ec42e984630d6e19fc09d81d70602099406b841918a6034c65d413b98de1cac6ae40e58272024440040db88ae02d476f85951976178c069c4770a2502b604480bb015a2e045e78bdb023a36ea056c089017604d40a183bd07ce03d402084ed01ca113c04886450c9e1abc0698d5d0a26075c0f9847d01b6045c0e18c8d170e10140ff81bf015a04ea06dc0db03860564646893112662e64117876c81b7010408e80db16e9034e2e58d5b022e04740698b8681cb04d41de83e701ea01042768b7f17aa114c04886450c9e394408b80d31aba144c0eb81f308fa2e4406dc15f14a600fc0bb81af04ca0baa069c0270bb6116412f40bb81ea01041f384ed1b02021c05a812b188e097c702859501a23b7c1e28cbb08ee05b463740b187ce) (ReplayFast.packedGroup 6 0x2be02e8029007e002c5dc8bc11bea0f8c5de841d027217847048b9d0d7a384c30c8bc31dfa3b3a02ec029016202bc072805d0e2e2e7202ec0e501620e4c014803f077a002c0548bc301de11f477e8ead1bee04ec02e84b281df03940588029015e0dc401e8bbc81cb02bc1ee81e1005102be0058bd90162002c5e08029015e17bc5d340af807e002c0588bc1074634a45b8844f0052120c1ee83711d5a2f845cb85cf015d02c602a803f0016105c482840501622dc440d8bd8816307a4014c02917ae00a40058bdd07c604e45ef854302e21bac360408f81161a840b8403f807e023c5e1803f177a113c07280b10bda0442047c08f01ca138c058836f106a02dc34485cf0f2e2f6a072c0b1007e023c0058bc1106a1a246258df317b102de11a8663106902c6047803f1606120c1b7800b161a2c2401e8b0e811f00fc0148b0b011e2efa055ce8b17bd023e0148bd70052002c0588bdc807f00a401f841702a22f5a01fc03f00162c34005841716e212fc5ec408b8d5e1b2c7678ddb0af100fe27183e3082e00fc5848b6d17b6065426a403f882e002c227803f15f23cc46f0841d005e2da201fc4a30d5e049425f84f5161d00a60058029007e023c5d182030a8a02ac58480b7178e03fc6fa8bdb177a0d6c0458b810e6e2db420580e50856285a072c08f01c902de0d68ba28157023c01f8ba300522234314865b07e62ef465f868a8113151c721403f805202240478219015600fc10280b715422e745518b89082e04e45b184bf15fe1e0407f847d1b5e2e7c0cc84a71736264c0a18d8705a502de01480ab007e113c1f18d2f056604e4314862d0c7e196c35f84710bd602dc6de841702722a7c5c58b61153a075425f82d315f902de6de8b8c815700fc04783e3197e2e7469781390c5a1afc0b88bc2807f023c01f836f089e0f8c2738139016e06fc6a180ef15fd00fe1b7844f07c633146974029811e02245d3803f197e2f045ec83e1089e04e40148b0d077a08640ff8d4b0c5218b4358864b0d7e39046d4846f16e22ed420e8eaf1bea050c5e583a3132100a65ec8139007e023c5d3808900d612fc6f980ab16e218b410c81ff0c9622b46d4814300522ed201fcbd9172e023c5d381d903fe352c317866d007e2c340da8373046100fe0478ba703fe352c5cb81d90c5219440af803f0f0231945e0403f972e05245e0803f06de11f40478ac1157a2e9c0ff81d902be06dc1c4887b0812101c5ec83e1089e04e46a589490c5218b427584e90ca2192c355886302ee36a433881b30dc906de0af81d91a45052623e8b97011e2e9c20b8b71007606dc0ff81d910c6193c6258d4b17b1024e28a81d703de322c5cb408f8016023c0498b0d02922f041d4821d172e07bc5ec80391be602dc31484e11995024e047800b1c222f2c02a8bd90272113c1de8e0d07ae02a40a48bc106de0e8c6948b711d5a30d45cb81af090e096c34886890caa312c7518a5303a2024a0a4c08f00162b0c55f8417076e32fc5b88bd9172e1d5425f8b0d015238441dd8781120a2f2c278867d1b5e10ac5da824d0262099c2a0408f82920f8c0478bc7094e2f6c2a181ea811f0524273820507c638445ed8b0900a2023c31786e1041a2ef401c805107c6023c315861f0c5e1b8431485ad0752150c6bf84bd070908365ed81cd094a36d20a4c139040a0524106844f037e2f32106c3e304190526273820507c638440a48b0f027208320a4c3e300a2023c31686310d7e05241f18139097e05c45b98417178508360b8820d0d8908d62418e9c841b18c46a54207874a0e120f5c20509ce342469241e9840a1c5469241e399fa1a7a0f0c3a3183e0e0434b41d596ea30e45b041cf840a0f8c37d8092838734840b841bf840a198412c41ad8dea18bc37085a4832b312c3814171889e35ca058c3e309ce02c4654416d86de21220adc0870e610566389815780da278209dc3bd1d0a07045278cf113a607b4140403d89c600f209ac58b0d4d039e271853d1de10396044821881a70b3477340bd88a20962002c1bb017a001432c40bd840215140dd82330cb219a400486ac8177187c31a8d1e815f078437740918b9e0c4a03fc1e700fd01be10f8a9900d207c4637406989da36040b1400b8016105c0348a5900dd01fe7298d2680df002c20b806900de01fc0448143026a04b4057809117022e8c5b68bdb094230e2057c0890ee1024600583b707ce241420280e680ff02240a1800b07ce0efc09a812d126601fc5c08b6d015e2c2203fc3e1089e01fc0a880e5012237cc25f862d16be2dcc35f86011ce502465878af915f6180475e406f80d201bc5e78ba116fe2f540e186f30c8901be0058417077e034c5e740698016105c034806f179e04945b6406f80d2002c20b83b700de022408b8edf017604940c0809100161d6c1af8b6e817704941f083e700160efc5b28a9716e62be46f98f310c52107405d815109da07c40b18c6e81771ac42278579163a10141b8838d15522da2037c06f0272002c20b8b6b17aa2e843c2835b160e0f543328bd080df04e41f0808900d2045c76f800b082e0edc1f383bf16d62abc58380bf006a03b442280510c56187c03780bd027602ec1c6413b810e104420a842b0f1a097c3ba81ad0e4502ee02580ba817b0edc3f080bb83722e42034c00b082e0edc05d813b02ae))) (q (ReplayFast.packedGroup 6 0x1c00c81ad07ce009c02884ed002a14440058c7704be062411482610429002e014805f02be06fc228847d0b9602440e88511000e00540bb8135003206b41f3802700a213b42dd8da50ef60ffc010827504fe06dc00582d48043001c00c81ad07ce009c2768189004205841e3872107621d12013c019035a0f9c276806f000e01dc02f815f00a204d40bb81950ef6153c013835b0f3a01fc1be8a34804f0f9c2768077004e097c33984cb0306369439583ff08021d9c0d083b11bea1b242254091823e0bf203fc0770ce629bc6378a6b03e6134425c8573149229b41d8826a80df001c00c81ad00ee017c27683e7026a05dc0ca84cb004e01bc12f83fd00e901de2768d5d02fe144a03acc1302d6144a037c4190826369466885710a2607cc2b9405f997e001a00cc007197e057c00c81990752017c0d983e5076206542a181950a3a20c4387814880bf00640cc805d805234dc01dc44f0291006609a800702ee00640288029197e057c1b7814902de0652003c13900ba066401d8051036a001c0d9805300be057c20b81d101da05e4310864b00de3a2c0ca406f80be057c20b806f03a100ee02f815f082e074401d806f824a00a201dc06f00ba066402f815f082e07440768151000e06cc02e819900a604e402f815f082e074401d83a70cb901be00381b300ba0664029813900be057c20b81d1007603b40a483a70372311403a81ad0c3a18841f3863f0c96065468e815d037e0d6403781b680bb017c0af841703a20edc00381b3026a05dc014890510820114202841108fa049403b81ad00fe01440548169032a150c02e84a702a20eec199867d026225f203fc077035a001c0d98599027101de02f815f082e07440148125076e210423e8905080a001c09c813502ee0f9c1df819500a201fc0a880f9037e04b40a4876f028604dc3a4405f8052017c09c8007036601dc0548187033101de03b81ad01223c440cc409180be01dc0d6837b000e06cc1b88139074a05241ec844f015a054431c8c7c80ef001c0d9802900ee07441d18d29029101de02f8077033202a41de8007036604e41e4804f18b501de00381b31d9a04e202fc0510272001c78081b2800f04e402f81990122057c0148c830d1e32043448c490d22195424381b90752322c03b8165037e04740a48cf9000e0e6203bc13900be0664048815f19061a4c04181b900ed05960cc803707ca03ac07681d1076205241cc8009009e05d41cd826505f610ac0db815b82560352048c13900be0664014815b02a202440ca415b8756017c0cc83e502920654227815b035a00bc1ef85ed083a109c23686bd0c7e105c0e8813502ee10ac1c58d1d092206fa0adc149082e07441f2813502ee13b40e684a903be06fc0b1815b082a367a02fcdf500be057c215890480bf017c0e881390292121c12e802880bf017c1d983e51b6205940df8149028604dc23f80a900a20ecc1f28db1193a068c66a81c5059206541ad84d683c3241c4bb806d127d077e68e81370c79075607880b28017002c1bc41d180162d1a0e7c00b159507060058ac8837f002c5a441b780162d3a0d9c00b16a506b60058b5a8333002c57b419580162d720bbc00b1525057e0058b5082a3002c5ac414980162d5a09dc00b162504e60058b4a826b002c548411180162b3a077c00b159903961ef80e481a3152c2e640c5803e004c068408f806a023a02dc92b0bee24a2028c00b169900661de80a91d5a31640e0804303de00841278019199d00ae5838029014a0fa4428402996aa002e0148bcf00a200ac005802917a614f40148b0700b600ac0058bd307c203141028806818b00a40058bd30bda2f5202dcf2f0dc50146015800b00522f4c27183e117aa04e429f85ed00a22f146d98df5094a107475440558dba11ca028c0290056002c5e98bd50bda14fc09c8055039d00ae077800b00522f4c062805b005637b45e78bc5027201540288b07077a38345ea8111194e385c6d78134822300a40f881df175d0146014802b1bda2f140058bd31da6016a015c0c500b6059c01480a9160e01442ec862b0c3e044420b802b1775044602d80c5005202a458380510bb218ac30f803719c62daa072c5470a510316005802917a600a45d0802904062f545e7854701c9016e02d80c481ff0f941d88ee280b7016c077c02917a103961ad85ed1a9618bc33686e10d4a08dc1b1852a80b700a465f8bbb00162f4c102805b1742002c0148bd307e62c1c5e78d4b0c5e18ac3708699183e2f146d984a50a562f5202dc029197e2eec0058bd3040a2abc0f780e5160e070474280a900b503960148bd50752002c0148bd307c6150c07283b1178a0f4c29d40e5801600a45e98a130bda2f3a062c029172102c62538b36815f0dbc695408f81da031202ec7251a4d00fe271853d0b3500f62f689e0805300a4005803f00ba023c0578483016202a4072836f01de2f3401e8bc681df002c01f802900ba023c0578483016202a4072836f08fe03bc5b6803d16e503be014808f015e120c26140e5979611fc2618b708163023c0578029001602c45d385ef17b102c601484e307c6023c057836f007e02c46fa841d01ca1df45d140e5805214f41f1808f0c1a02ba058c0290a7a0f8c04780af090601742ff8b9e811f0174005803f01fe2f2c1f18029077a2f345e38139011d) (q (ReplayFast.packedGroup 6 0x8245868afd041e121470f81d70a122c3a072c003014e0fa4104811715122a1c586820f1ade028400f8013024e049408e8b0115f2398457d40b19612000400183e9014e2a245438b05161a083c2a881ed09ca393458040018006029c1f482090a3a12cc00080b10a7a000c05388ee80030004059c3b71e46000a000c21f0e662c0c1ef84e300060fa4053801715122c142bd84a707461c3400085271d82075c0fe855115f9021627880ee80af17b438f401780ae04040f7801700562bfc65f8b03010a2c3202bc10100ae005c58680b3197e2c0a059c05715fe00ac042cb090b7a2c3a02bc0571e46066202bc111005632fc581836f043e1ccc08d85cb161a139c02b86f11a560f0408b840500062a2457c83e9014e082471b81d480af172c1d883a1022200ac072813b151e2cdc058808507d2029c1048e37055a111421c8551096639dc5a281fd163e150c0598a6d0336249c37e840900ae18ec511411b82222c3428d84930a2e38d410f8cbf0e662c0c0158a891612334c37884390862330c57c411182220662080cafd01cb2c3c0018111161a150c1f48b0702022c040b38b09089e17b407280a703e23c8c10483a11c3e139c0fe88110dbe1b6c02780650d32217c58240e5961e2c240018111161a039457f41018202000a088c1d3002d040616e816702022bfc00b81c700220794586854503ea26ba080cb0907d202140e980a704120fdc58683b1160a12cc3938b0e804f0f7c0b8401795fe0f9c0cc8085004e2c3c1ad854f0202005c5818111055a14441368a35090e1e7457e837d03e6314c518411185b202141f384ed0a261fa41cb84db005a1f74219803b04221034008410185b202141f384ed1aaa38d4156858b01f302140078d81072e0f142548e270059027e1568c7a804f066416c808507ce13b457f8ded18a2027c1d083b7072e2c0c6378513004e07cc1da40ef810a0fa412f40ad85ae04fc1a380a081532f245858b95188a2f7204bc5830bbd02462588534810f0e7c245883b0e3a12bc3a586f9052e058c0a2401783a6005c04383ab196a368c0e38417011f10cc045ca59025a2272043c01709da0fa404283b70ede144c1c5841105b5005e27683e91bf6005c009806500c6025c29b8721071d005e6fd83e9002e003c0344017871e13b42898c6f098e074c00b804b03ea31bc3b58311189a043c04c82bc80ff0a74030837480e30fa404285be80531d9c637400f8006003c10f856d0aba0a4c143856300520adc39a83bd093e071475f4029801e2a1c0dd8293050e087c0e58569052231046eb836b00522b12007c00f0ada0a4c54c8aa100e20704053820f1ac212c4550800f153201c40e0820f0ad20a446208534801f0a442b485f1050e01fc0e780ef022217b400781c11532087c1ad836b011101fe04382910ad217c40458ac50e320a44143821f06b60dac03f408b810e0a442b485f10ada0a4c5708aef15e201c40c2854706b6022c518842b087610e46d18a330b4e12d45738395146d022e0438ae1030a2bc40388aef0a8e0d6c04584051d0e2a341d4879c81172b84575855d0ade106c568840b1461021e14885690be20a1c1db8f2306d62ac454c8ac506b601fe0448abe801f01c40c2835b001d01be1d6848b05e6345202fcb0117662ed45d68ed1175501761f48f2a80b70d3c060405180b624b201dc9e113ba17dc4ef402f86ea01840a28dd48053153c2d840278ae612c41e24021810a000a003c3a5000d003e2a38a3c800b0ea4002400b9a7e023a003c0530731000e00781b3001606b40018195094e017c0a44003804206641de800b035a003c0d9802900060544003802700a23164027803b1aa5009e00781b3001606b4001857d02a1008600781b3001601740d6400f8016001c007815f009633fc215802e801f05241b7800b035a00a40018151001e066441a8e550d11003e00780291a52074400581ad07be0dbc001815109c637d439b841d1cca06fa007c00b001e0664013802f0041017e00181510052173c00581ad0a7e0e8427183df0bda149436c86a30d62186404585791d3e0df40af40278742002c0d6800302a200a420e8149089e0f7c01381950bda38ac0454027801e0664010c3a902bd00663508700801f0e841f2800302a2002c0d68029000e384c6d88051094a0524227800e8017001c00181510016057c0148483098607440ca85490032173c0108025075206647098c9d00a206bc0ee8c02804b29840128a508043000c0a881950a92002c0af8483003200a42e783e703660e8c5308a510ec213cc1f840198016057c1b78029000605441de83b1029206640d9844f002b20d41ec863880170654003804b0052000c0a883b7082e05243f0838d03a2113c23e8405024a118435b872d0f29000e00c81ad07ce001c0058cb902ee04d44fb81ef0eee06fc014811d08a2337c0af85cb09da05246ad86af189239c467c81b700061d9c2a98e1307520662005c00b002a014400c81ad000e31bc0f981b7037e046c0a44015800e00640d6800b18de07cc276851307ce009c0288087055a1dec1a585e3000e00640d68c6f03e606dc27685130b1e160c0ca854f06ae090451c84d31469002e00c81ad09da0f9c003813502ee12342498577000e00640d6802900a206fc0058d5d03ae07cc0db8121059e052408081948017) (ReplayFast.packedGroup 6 0x1546c480a71b6e0fa410484af0ab215942ef8d6110760ec424e8deb005a10d421586e7073e01940198d85000201340188a79090602b422e8a44809b0c2c1bb4031800600841f480a700460824007811b0546361400083611c6201340188105021619d4090405580060084019801702360fa40538209023e013c2fa84b300aa110c21d844708660b142d582c9057e041c0ad80c3022e037c0018d85000202bc2e78115000636140008483016e0f445b840df871a1ca40098003002e029c1f4809d1c4207b402e836d138d030e00180a71b0a000409080c30752017453c40c380063614000889511c6233c45a88e111ce235c2ce80df0186160419b81b0824322843828898820f000c08f8055057e16ac223843b0236013c1478033002e0fa405382091b0a0c2c2f28377016a105c67783c301ae004c04e810703f6155c02f405580060fa405382090236013c25985f5023e00cc011801700ba015405789c905820cf202ac003014e01741f4820909660a3c007836d19ce06f418585e500a9047e001801707d2029c011811b041232ac00782a30aaa177c2cf85610b4600cc027805d093202bc2a485cf0e8629ec25c8a76822b2ee45de80e71781042618d80b705dd02be0018d8500022f6c22780af01ef2f347688be0815f306c6f08c26815b0ea42418a5480ab23cc6f788ba8067005c08d80330006029c6c28001185a30c40278c2f0a861a6c2f683df1856362401686e7094a107409980551439013e00183e9014e08246db820f0142378c258856509e6381a019c00301ee029c056805d001e0fa40118017023608246c2800117be2aec5df82a3192200e41d48d2906c20b0c5b78bb3009e02d40938033015e10145ee8ee901ad02b605680f7802e2f5a056c003002e361400080f7075234a405685550b3e16845798ad30c4e084207bc003014e017400b8bbe80bb017400140ad8006361400083a91a520fa405380230412003c08d82a3002e2f7c5b780f7015a339c0958e5704e22e5413c85df1e4a0cc2056c003009e2ecc0568127041e02bc5ee40e58026007c0958d70815b094c12881bd03f502161d38852809f174c2e78bb28047000c030813d0139005e001802107d2029c027813d002e07c41fb83a104123614007843108720edc05c808500460a3c1b082bb1d6a388400d810901ca0ca2011c003100607247148aaf00462a9a042c00303a60fa405382091bda12cc1fb8443001e013c00b8d850002386440181391586150c0aa401780060084042804f027a046c05383e907ee074c1048d850002003c6f6843108720edc22184b3017216fc00b811f054602b41608c910252138466981350242387c0fe8114824314342878596822b048408a89c90e561c445e68053028504d6001802107d2074c2df80a7041212cc09a8bbc8253000c02780a707d20fdc21c84451b0a082408d83b70886074c6f684b3002e047c09e8085015a3244094800f05460b040778109127902160018457010902b6001802107d2074c2df80a707ee110c19e80ac82830f7c0e18d5a8253045c06a80be82432f1c0298120822b0dbc5e98bcb172e0bbc22783d91d0502b6001804f07d2029c1fb8443088a10e40568bb702521f8c395811501de042406a80bf096e13e208ac00307d2029c5db80ad022904a60018bb7009e04f41f480a70412003c08d8d8507ee0edc22181d31bda12cc00b811f086210e405c80ad0252334c0a085931db227220a0c5970a1a086a094c003176e36141f480a70412046c02783f7076e110c0e98ded0966005c08f8445087202b409e80ef0212050476c82e501aa04a20a0c93d024e2f5208fc28f08921ce200bc003014e0fa41fb84431bda046c0e98d850002047c14785550abe0d9c2f18016823f000c0f780a707d20fdc21884390172003c027813d023608240a081bd01de09542788c911b4a062a08ac2f50a1e0b9a027c00302360fa4053809d003e047c056810f022a0f3c22b804e802f005c09c404f8006074c05383e9013a004c027801f0dce0fdc21c83b7088a110c09880d70dfa32dc158801702872f0c5cc8bcd18b62f8209fc443067904ee18482de82732f6c5748af50dda2bb208fc00307d2029c0e982090dce12cc08f85a115562b0c5598e1d158d047e00183e9014e0fdc1db802100060fa4053809d00260184027811b03a6082437384b307ee0e8410f8719087211141518e4f0b7e339c0908135023e2f145e98e1d17a904d60a98bc282432f1c5de8bd918b62e4a08fcd2916d21c1c5b8411b8006029c1f4820b027e0282089c1f70d0e24d2088c58911d90436343863700961f84089838c815702ac5d240b1979a2e646228be080af150c02b402b861e199a00bc211050a0302000cb0f00562be400b8b0b09ca000457f81dd16122c1c2e785050da232040928d5a80572c1c00b8b0b082e2c0c272800115fe2c2419c86cb1bca2c141d88b09002e2c2c0008aff03ba2c0c2418b0f0a12173c2a580b1005600941bf80d115fa1f4c71486fe8203153471e40e5869204340a2402b880a000400b8b0b16122bfc5838b0f0af2153401540b1802e2c2c0008aff16122c3c2bc802b8b9e175a000c0171616000c05380011b6e358401581fd16122c340588deb160502c61ef853d089e0dbc679863280032c1c00080b101ca2c2400180a707d2)))) (q (q (ReplayFast.packedGroup 6 0x2f445b78bdf024a03b405d86491d1501c602583b7071a101420b80170002017c24a819701da07745e8812502222f241d380bb0c9201c2089c05f092a152c2a78bde8223012c0198cfe81c303b4070810081bf2dcc0ef8b86806f00dc32380df0c91005600a8112821b005408840ab802a0432038c015015500860108350800701c4001402f802a00bc001405b8042016a0eac01506ea000a0e9cd89000503be077800281f303e4001409f8042027a043c0870005003600a800c81b7005406d41d180421ca20e7c0210edd073600a86768397008412241c9802a141a0e3c02105b507163858002838700842df41c1898e000a0dfc01508c906f600a81da8373317400141b78656000a0d9c4db000506c600a82e881830084060402d805a000a0d6c0150c6d065e00a8196834b00543cd41a1802a0a6200dc0210035066e00a8686833333d4001414f829e000a0cac01518c5063e01081a480230054008418d802a29ca0c4c0150a45061e01081a0830b0b640014183802a2e6a0c0c015175105de37b800282eb3bac00141719dda000a0b7cda3000505ae00a8c3d000505a6401800282cf1be40014165802a35320b1cc7f0005057e01082ac82bb00843c7415b991e000a051c0a30005018e031800280c30184001415587de000a0a9c0151749054600a8b9c829300545514145802a2e820a1c015042d04f600a8b768273084c0014137802a0da209ac01506d504a600a81f8824f00540fa4121802a071208fc01503950296052800280b30164001411b802a071a08ac015171102860508002813b0274001410b9046000a04ac0950005026604c80028137026c0014109802a2e8a083c015174d041600a8b6281ef00545cf40e987da000a073c3e900050196032800281c300dc333866901bf19446f440c79126235c03688b2818731ac00140178772005a059c003002a02ca05bc01513d902d60018015031e33c40b08374816706343d5837480ff000c00a807e815f000c031819f104502b600a84bb174101e61a0834500f20c12053c0150479024e010800306a2016c0504067800613cc033409198de13b418e8512810b095c6e8833a80bf0edc1c5843b1af600541db87e10f02071a02ec935129601b44804055802a07da022c015030100fe00a8c24802f000c0228059014a241421e807a802b017c00180a7002e3614000801517022f646f684e7178e02145e74015802a00fc00180a707d20fdc1ef8017076201745be8bcd1772114c27385ed026e0dbc070403f8006029c00b803f179500560018015014e0fa400b8d85000201545ee8b8507ee114c02e8439074211145e08bd30eae34a401c8b7101221384049855301de07bc1fc409180720f641b88e330c821a24167838519062ed423e840f172d01560018055002e361400086cd170d01560018d850d36000200ac003014e017400b803f00be13946c28091000202b40018017014e00fc02e8d8500be005400085cf00a9024600180171b0a00045e08bb916f62eec042c37107b61b4a00ac003014e017400a8d850002017c5de80b717b1017e00180a7002e024401fc003085200b200ac003014e0fa400b801500ca1b9c25680e90059005604880150bd600fc02f81fd0109017e00180a707d2005c1258f0a807f000c00b8d8500022df401f8b84802b000c04880a7002e3614000805d002a2df45c28ed116f5005600180a707d2361402e8209012212cc27b80170002114c00a808503fa3c2c0508061028a273471b834904a632540be81ed00be04bc3e6852109f102160018453014e361402e80910002005427183df010a2ee41b781e2810b000c6c280010122029c02e8453010a00565e58bc106e20052042c4e30a7a0212048c003014e0fa41048017041e35bc050806108f101e6279809080cf15ac077404f8d52000a026c28d19f500ce00184391e2900c6260803114d217f453240318bf2180c53340178006029c02e811b009e00c40198079000600c405380af17aa046c02785f5009a003c00b83e9041236240168067095e10cc1b085590aca177c10840af806600c408d80ae80f3000c6c28079000102be00183b707623614000804f00f32f5403c80ad97a63b445e2404d80060084018803307d2029c00b811b009a110c2f28bd50182152427d4079982e30740738c2080ab03dc5e1404d8006013408d83e9014e008c0198031002e1794059800f0412013c5ea836d0bea32b46c48055175e17441bb80b504f612642b082a3037a1d9421d8078809b000c08d80a70062005c2f2804f17aa01342fa80559b42111c079404d8006029c08d801707d2008c0078033006202cc026804f041201540568aaf037902b600180c7095e274c21d83911b3501560018031014e046c1f480170bca2f5402785f5041201546bd8433005a12cc4e34055800636140e482c905820842026c5e5026202fc1bb83070906228a018c003002e01546c480a71b6e0fa410484af0ab215942ef8d6110760ec424e8deb005a10cc21a842b0046003c08d839f05461b9c03280331b0a000405683a9015e013453c8030815f030c18588e4815b000c00b80551b12029c6db83e9041212bc2ac85650bbe37ac01684350856008c007811b073e0a8c1d880331b0a000405680b50eca02bc061c27102b502be18581fb02122802056c003002e) (q (ReplayFast.packedGroup 6 0x1eac15d806a8113060c044890317e902c60a781348097053c025406789da019c058410d80e22f42082c07117ad01e6057806a80bf01e41a181b8809f0a1c14881348067017c00481ad02a62f445eb8bdf0a9e113c0cd800f1576010c1d4805700720dbc08681d70bd20d6c0cb827501f62f240e984a50cf611f4019804f0ff103fe160806a81f7015c1ec807f0c3a188c34e866d0669017e0ee8149001e00240d6819b00e2010e0738059014a0344067804300be027207cc28f058e1d9413d8d4681ef009405240f580d60292076c2bb02fa374a075c17f00d103a60d182c900d5038e490806d138103861e58c4702c203c206fc137017e04c406f81b112de25a44b58269072a2f142058b6881bf04dc05f81310362259a06dc28b0512050a068c0e700b202940ad405f80be038c000406b80d6047a034c06b02350006034800080bf017c000408181020002067c3bd0001033607a80008083010400040a5814a0002021c0430001016602c80008193055407c40bb8a221dda05ac68b021101e614b8078800b001401240b182aa246a056c1551bc502ae3098024806f076401b40a99b220092045c05705fd021e02b868c80ff015c634407d82aa0c1203dc155035501ce074849c80e31894012406f82aa14da034c05900f5017e02c807c80af06ec012404b858204d2024ce29085e311a012c037075200fc0848025020e039c0244025801a074c254802d084e0ec401b83a901fe039c0078433030200940c284ed009606cc04f87dd006100960c08145006e0dec0a9818d09061524012404b801a0ec4016803f09da31bc6ab81b3030231341368433019901260c081c300ad00fe6f6800c80530ea401b4011879e330c669400d806e00e407b83a500a60124039804b001a060407b806b006e0dec00881f3021200a434d8106801b054c02580f700a600dc1d28039009201cc0d782ab01d600fc08281450302017c103868f19023b5409e812b188e003202fc145006e11f4244811504ea311c6cd8035080a0e0a025c0370096036c0a98183028a1a3c64081930211012e056818301ee00dc01c8145009611f4103868f190204247598180809702b407b8053006e0e9401c804900e605140848037074a00e41ec804b0d5e1acc34a839d1be1012e2278d5b0b96355c69b8106809303dc0298037028a00fc08280390c3a186c35885ad0d2a081c58d847d080a04241ec8049030602b40c98d5b02a6172c6ab8e15020d0126084844f08fa00dc02481530096121c08a404b806e0dbc74d81f31c52045c28c813c809305b401b403f828a20ac01bc00902a100d60a2811d0279005e098812f008e0c82005c0e700fe042c0ea8171034a0a7c14580b50192063a004c009002e000400580f7074e014c0848417020a00d4038818102a6336430e86b1028a011427a4035802e00040048417020a002c07b8d13020d002e1d5800b00be05d423b816f01fe00240078017000204240a280350b220fec0ae8cbb007d00d6073805f0012003c1d5816f02ea11dc005803518a202640348133028a005c000847d06f633fc024804b020a04540088c9701da3154055803680d313b40c282bd069a1f7201ac05f00120514084800b001e005c00080e7006a054c034803f827a077c20b8104806b0eac0b7817500be059c29780ef07fe03fc004800f08ee039c04f85310212051423e818109ca113c2e785490a0221f454189a30d9611ac424400b875605bc20e805f02ea002400b8001020e20ec0b381330212105c1ef810501da05140228d0e8013017c073800f076e00d4004800b01fe05d403784f1010d002e00b80010016105c01a83b701160d6c02f8daf0376046c0584009802e00040058417006a00fc04780ed0152017c39e81bb08fa02ec5e58b8f03ce033c30e8179001205cc3298be2819f005c000800b082e00d401f808f01da02a40dd873d00be02ec5c781e71a1a2f2a05dc0ed00a60bfc1d3865d172d02c6341854f0b0a2a044de408f96c22da47698b70811702c40768b72807f002c02f8c97006a105c1db8017000206ec08d817508ee21bc257883b09360a2c07d80cf02ce07341088b73007e179a01ac0170002002c0dd805f08fa023c01a8b99172a2e440cd8c02806b023c01a8417002e00040dd805f08fa022c5e68b6901762f22045c00b00be023c64b80170002105c39e83b70376046c0328175095221bc24d808b0382310402a819b136a26cc4d885f701a22f7a045c05f0016023c1db817510de105c00b811b0115023e20b83b7001e005c005811b00be039c0388069011e05ba05dc1e701c100d61c980710016005c00084170e7a06ec634861d0c46194433680351732066c7874071839e017a01ac00b0336005c00580010376105c39e8e4900bd002e038804b076e0e342088417001e005c00081bb00be1254247849708fa02ec0e2800b0f1a03bc65d8a59006a0d6c787866b0c96037c5b58bcf02322dfa06fcc031d1603b45b7403597aa037c5ed400b817601c4089804b076e0e342028417002e00040dd805f092a11f401a800b02222f2201ac0bb00960edc1c680331789002e27285030d9e1b5430f86350cde08cc0ed803501da049400541db84022dc205dc0710226012c1db838d080a105c00b805f092a11f400083a700a606ec05d88d519b22dcc6018b6a8177) (ReplayFast.packedGroup 6 0x1f3409781c912e617e44ba40038076005c3e6812f01ce004403b8003039608446e0843b088e146c0be82e501aa2ec40d88088802f004400c8009014a0fd401d8037012a02640108211086610ec074844702de02b400b8cef01bd00de00c80a5001e039c00880370422167c164811300d60a5c0cc40178262005c0bd83ca806f039c01b403b8032029407380110076030414b82891ba500ee00882111b82049c0df80b7005d00de0608029852e0a24035401180320294014801100ae00dc01d89e30c12277a01dc6050c0e277201bc011137e270430189bc805300a401b80431cf600c400880190486059c03c81bb0075010e0188043003100de0188025006e061453e8011006206ec2a7803a806f00240188037021a2eea01bc031006e00240828bbc806f00dc019835300620094004844f00a2019402c8bbf17920dbc01c854f01f5016601880590cce015c08040598b9e1534187405186a600a401881370066039c0278151014605dc0fe80510a9a173c015874e80a300cc008805100aa2e540da89b11366180c4d7405180122efc2d486670cd61ac43258e4116de03841b28b82806f00640148031006e010e006824302cd00de01b854d0a8e2f7201bc031002239ec02b803a8063029400c4029803202640688011004200dc01d801907ea00c42a78028807f2efc1d28bc8806f00840088019006e01b41fa8030806f00840e682c3003202640288037044a009201bc913122a17dc48b40218032026c0104011802200dc021805900be006405283f501de14b40ba803e80bf004401b804300b2006405280e70b8208ec06081b9007f111c006835b007d012e0db87dc808700dc02c844700320fd40528043009617ec5318157125900de008803701ce017a02ec433005901662a7804581ee0062008c019014a039c02c83f5002210ec02e84470866011473d816f04860d0c19f800d014606ec04789b5135e17e44d9408f803e0064052816502fe043c52c81e1128a17e44a1405d80b2004402e804580320fd405280e7088e10cc0e1804480bb00641fa80a501ce090c1a1833f026e059c051800d003e004c223805d0f4e024c0b2810f14b207842a6854703e62f7202ec137014209d418b810f14b2017203cc0190292029202cc0e70182006401b80a507ea111c219804582de00340218045009617ec0ac8a62809724ac530806d13bd0116303822f0c022792021c01907ea029401f80430b6617e40714043945a17e4517403f8f3a247c03689bc806f0b1409a402f82e6282c4ff8607142100460eb80330a36145c71a8585088e00cc007859f19a600641fa80a501ce10cc21d80b9002205bc201812d14b2003400f81e10232008e115822d12710066073802303ae00640198d5d005e01640688171034a00dc2238042806f00bc01b80d0805f00fc0ad801901ce00bc025813f022900be01f815b003200bc0798443088e01a40dd80c7117617ec45e402f808a00bc009810b006f006401181d701ce00cc6ae815b01b602c4079402f805e006401181d701ce00cc6ae80b3015e00da022c02f0046075c0b08391031500be0118033092600bc011803302b600640eb8d5d01ce02bc15a81d500b201e416080f2805f039c00c802303ae00cc6ae804503aa1e9c1c8802f057202c2022c0230066124c145814b0089006600c828b0e820116053802f82b60cf200cc15b003205440614019804600cc073815f03ae006401b858b02b6003c05d8027005e053c061403798de04440ea402798de061427680c8803301140118189004e002401b85cb011e033c6288019172d023e02281d9004501160138045019e3142013c0230066056c0eb802709da11a46378ded0245009e0118189007e075c0738027029e04dc05380b1009604f4161802f03aa05ac0a180e504420494047402782b6030a00cc0e700b202740998001017e04945b6860b0032009a05fc0e700b20274099800102822e4c5b6848707a101162e580e7007e041c0a280590002027402281330282042201bc0371719008e0ad80c302b6008c000803f02ba039c025813f01020452050c315026d024e223843b01ad020618e81368003033c000402381ce024c01180dd01ce03cc058804b0586136402b8043819e0202011c0dd01ce167c09f818d0086056c06684470886008c0b88059007e05840c1402381ce04b4011800f054602bc04080c706b600fa021c18d0b3e003c22384430142010c04080af02410286073815d017e29640118117031a04fc2cf80dd001e063c05780ed02d20a8c19683470141063e01f80e7027e110c2238182831b0b2c16480e7027e03740ad8443010200fc0c6818e827f0b1405840dd81ce057405f831d01b902fe0738137017e037606e80c3827e030a05fc15b026e02fc09880cc831f0c0c45d822f11b9063618186070bf2237a0c1c35b018d05fe00f801304f905e62aa855f0bbd03761418c4f01410336454889f0bf6229a020c11701b900060668041000105ce2f58a0b0bf218044fe416d93f616ba0b0c0af001e167c1648079008604820aec15b119205744618601118905760ad88c901ce02c416288c70bfa23120adc0e701250546147829b026905262a7800c827b0c7c09b411f979a12940e9411b819e030a08cc1a104862734051411583761362089c19f00d5044603180591ad2))) (q (ReplayFast.packedGroup 6 0x15c01c8023001611f4003838500321a440e9802d0cda18442528477084e137c0148545002a13b40d98d5d004e075c15e81fd0039003e007801a8053039c007809e8007000c0de402781ce0302011c0030301000600089ba8043000c5ea401f80062dca00ec001046100660018bcc802f000c5cc401580062f82009c003158d002e0018bde801307cc13a8047001e06440d48d691d361fe4637819d058e03d40054001800600045ed81b1002e004c0168049083a109c13a801501ce2f545ef8b8703e6002435e8e8f17c213b40e38d5c8013047422783530d6218fc23181030b96034a000c003002606c400b8015000200245e18bd517be2f3401c83a503e601fc30e80830b5a081c733847d02561dcc5c380bd17c1005e009800300022e640018009178613140c040158006004c0c080010012152c5e180a9023e021a000c0a50001004e008800316e60034001882b17a90046052811a801b000c0048bc28007006400683f50005003600681b08007000c00680e702be178c2c1872b00320294012854f026e0bc4514400d801a000c00a83270026004400c80a5004a0d6c2a68970802300340018011002e177c2c5858d002a002419380130032054c5df835b07ea25b2006c0030022005c2ef858d001a00745e8811d024a2e0c7148b6e803b1524008800d002a000c00b85df0b16163419381d70b9600743618e29035e00d40158100803b002400c80a500e229e200bc0e702be000a00ac011000600542c785df0b7216ec0774015801a00546b48003003a005c33c401d802200cc07380130006057c04b8036802f06dc62640158022000c00e800907e1004e008801d000605e42ad800d06320c74073800f0026027c6b4818b028e028a009c00f01ce000c18e8319002200740bc855b001a0734160809f031500460018011063200340f9801304de35a400b40138022029c0278151001a000c18c81f30bba176c00c850b0026039c05280bb023203fc3d3401381920612008c013001a07cc00180e7001e0054008859f1b820e443a080bb0f4e036c02680a28023004400c80a5004a00241fa854f003e169c6fe83a9074e05d45dc401f8a9e015c2d84015802a0f3c700800c8037011c0c380f900d5005600681f30026004400c80a5004a039c00185dd003603bc27e84ef07ea005441384cc802b00340f980370006062c0d48cc1061a0c940208023087d004e00681f3000617742ed8026801b000c0188013003e0084006832700d2015c4a2893f0c0224e2006c00d005e0052010c00d003e0054276835d000600243b18090802b000c0098045006201a40dd801500420c9c1ad89388043000c009803100d201140dd80150066357a00fc0450086004c0078009001a00c40018021030a012c0308063189a0a2400f8327005100860098031000601a40dd8021002b0c7c00a402185f20c9c019803d007e088a00fc5a10546374c1a282f88027003c004800d0006045c0108323062200ec0c284ed0bb617746c1801307fa01d42b8801f009610f4062401f89da045c00c82bd06ba02642548dd900cd004e006803b030a360c010800309da0c441918019001200c4009801f057a01ec09c805114f201a401280570a9e0ea41fa89ca80a3045c00780f101a9007e02581848027045c00f8013012a043c176403b80aa0086010803b0065010e141800280770034017c0090052000a010c00d004200ec0218037005e31bc276805d086e0d72017c02f0019010e01d8009001a000c2db80290bbd00fe11782e2807b26bc4d28227135500ee01081170006163c2c183290e3600de0b689ff141e18245064021822e003400183190042296401b802f0b1a03541618017003e004c06c4037801a00c4276807d026a0b040128057019500be0aa81d100050086001800d001200a40aa802103a100a6637876308d1008600480031e0a0c2439f80fd014e054418c800f00620b742c6802102d20a9416082c30052015c4da4029805200bc48789f3010a2812017c2a90ce20a9c19d8057135100a602b89a68043000c184873f01fa0c6400682dd0276007c0bb8017032a0a940108029121605344c340298052243c0a6898c80530aa433882a7067626240a6890c8043263c0a68910801b00640528025001a004402b854f00060084017835b005208e43338037007a196c05a403780120ea45e0402f8a9e015c00680110b86076401e8b92805326ec18e89ac80430fd400c40178032039c00b401d8b8a000a00bc1cd190a028a008c6790005003603480308007004400182c1026a00a4018400380320fd400c80a50012010c001802f007e00341ad80208007000c00c80a5006e0042001c04300320294017800d06b6005c004803b0006007400c80a5001a0e945e585bd178d010e00c80a5005e00341ad808d002d00ee00c80a5005e00341ad8009007e2f742a3879c806f355c0758d5c802f005c017c019014a039c0088065005e08440e181b7018100be07481d2802f00641fa8019014a00341ad80170043153c5144003803202940018011005e3704010851a805f00641fa879d145a180c51540178012006400b80a4804307cc03440178f162eea001c0030066000c00c803b002e1f3409780a501ce008402d802502521a044a382271299008600b812f00220844017843b088e05f406a81b1002e) (q (ReplayFast.packedGroup 2 0x20ac00f801300020054045854500320ec40e98073094a1b1c00b8e6900060012000c013004220ac00f83a900ae00e4011800b030a13b46378d570b76075c04080010032014c03f80070156188c24384050cda005c00e8047001207f42b987e300de09ac0d340018762058c00083cd001e01a2009c0130752) (ReplayFast.packedGroup 1 0x110006000400680a90031000e01280010006074c25280870019000e2a58001801a00e4011800b0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22651 : (runProg 6 (evenMask 217) (s22651,get4 s22651 0) p22651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h38 h52 h70 h80 h85 h102 h104 h108 h112 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1152 21),Z5471,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2109 121),(R Z7357 u111 111),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3273⟩,⟨⟨Z192,(R Z4718 u120 120),Z192,Z192⟩,⟨Z1356,(R Z5870 u120 120),Z1356,Z1356⟩,(R u52 Z2545 52),Z3604⟩,⟨⟨(R Z640 u5 5),Z4906,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1526,(R (R Z6720 u6 6) u70 70),Z1526,Z1526⟩,(R Z2774 u38 38),Z3887⟩,⟨⟨Z924,Z5186,Z924,Z924⟩,⟨(R Z1733 u38 38),(R (R (R Z6927 u6 6) u70 70) u111 111),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u57 Z2956 57),Z4246⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1202,Z5616,Z1202,Z1202⟩,⟨Z2188,(R Z7757 u110 110),Z2188,Z2188⟩,Z3355⟩,⟨⟨Z350,(R Z4758 u8 8),Z350,Z350⟩,⟨(R u91 Z1392 91),(R (R Z6054 u6 6) u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2592,Z3665⟩,⟨⟨Z681,Z5010,Z681,Z681⟩,⟨Z1543,Z6761,Z1543,Z1543⟩,Z2813,(R Z4042 u8 8)⟩,⟨⟨(R u91 Z970 91),(R Z5299 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,(R (R (R Z6976 u6 6) u70 70) u110 110),Z1818,Z1818⟩,(R u121 (R u91 Z3038 91) 121),Z4296⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4590,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1232,Z5751,Z1232,Z1232⟩,(R u108 Z2265 108),Z3446⟩,⟨⟨Z475,(R Z4801 u8 8),Z475,Z475⟩,⟨(R u91 Z1425 91),(R (R Z6095 u6 6) u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2653 52),Z3755⟩,⟨⟨(R Z771 u80 80),Z5085,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1584 91),(R (R Z6873 u110 110) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2863,Z4114⟩,⟨⟨Z1027,Z5371,Z1027,Z1027⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6999 u6 6) u70 70),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z3143 121),(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4680 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5784 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2351 u38 38) u48 48),Z3525⟩,⟨⟨(R u27 Z531 27),(R Z4859 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1502,(R Z6550 u111 111),Z1502,Z1502⟩,Z2700,Z3824⟩,⟨⟨(R u65 Z859 65),Z5127,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1643,(R (R Z6903 u6 6) u70 70),Z1643,Z1643⟩,(R u121 Z2936 121),(R Z4174 u120 120)⟩,⟨⟨(R u21 Z1102 21),(R Z5414 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1973 37),(R (R (R Z7036 u6 6) u70 70) u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3206 u128 128),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4516,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1180,(R Z5503 u120 120),Z1180,Z1180⟩,⟨Z2134,Z7643,Z2134,Z2134⟩,Z3282⟩,⟨⟨Z300,Z4726,Z300,Z300⟩,⟨(R u91 Z1379 91),(R (R Z5956 u6 6) u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2560,Z3632⟩,⟨⟨Z648,(R Z4948 u120 120),Z648,Z648⟩,⟨Z1530,(R (R (R Z6726 u6 6) u70 70) u111 111),Z1530,Z1530⟩,(R Z2779 u38 38),(R Z3982 u8 8)⟩,⟨⟨Z930,Z5210,Z930,Z930⟩,⟨(R Z1737 u38 38),(R (R Z6947 u6 6) u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2976 121),Z4256⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4558,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1212,(R Z5713 u120 120),Z1212,Z1212⟩,⟨(R u108 Z2205 108),(R (R Z7782 u110 110) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3384⟩,⟨⟨(R u104 Z398 104),(R Z4767 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u27 Z1396 27),(R (R Z6066 u6 6) u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2632,Z3713⟩,⟨⟨Z690,(R Z5051 u120 120),Z690,Z690⟩,⟨Z1547,(R Z6823 u110 110),Z1547,Z1547⟩,Z2830,Z4052⟩,⟨⟨(R u91 Z979 91),Z5315,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 Z1834 52),(R (R (R Z6981 u6 6) u70 70) u128 128),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z3075 u44 44),Z4304⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4610,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1241,(R Z5757 u120 120),Z1241,Z1241⟩,(R u108 Z2269 108),Z3471⟩,⟨⟨Z491,(R Z4812 u8 8),Z491,Z491⟩,⟨(R u91 Z1429 91),Z6130,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2657 52),Z3799⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5091,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u91 Z1591 91),(R (R Z6885 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2870 52),Z4122⟩,⟨⟨(R Z1039 u116 116),Z5377,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1897 101),(R (R Z7006 u6 6) u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3155,Z4366⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,Z5788,Z1329,Z1329⟩,Z2401,Z3547⟩,⟨⟨(R u91 Z557 91),(R (R Z4890 u8 8) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1506,(R Z6600 u128 128),Z1506,Z1506⟩,(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨⟨Z894,Z5139,Z894,Z894⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6908 u6 6) u70 70),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z2941 121),Z4182⟩,⟨⟨Z1110,(R Z5427 u120 120),Z1110,Z1110⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7135,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R (R Z3210 u110 110) u128 128),(R Z4454 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4530,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1193,Z5508,Z1193,Z1193⟩,⟨(R u108 Z2145 108),(R Z7651 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3326⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4733 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),(R (R Z6030 u6 6) u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2584,Z3639⟩,⟨⟨Z666,Z4965,Z666,Z666⟩,⟨Z1535,Z6731,Z1535,Z1535⟩,Z2797,(R Z3996 u8 8)⟩,⟨⟨Z934,Z5225,Z934,Z934⟩,⟨(R Z1763 u102 102),(R (R (R Z6953 u6 6) u70 70) u110 110),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2980 121),Z4268⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4574 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1222 u8 8),(R Z5721 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u112 (R u108 Z2254 108) 112),(R (R Z7841 u110 110) u128 128),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,Z3390⟩,⟨⟨Z429,(R (R Z4780 u8 8) u120 120),Z429,Z429⟩,⟨(R u27 Z1400 27),(R (R (R Z6082 u6 6) u70 70) u111 111),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2644 u116 116),Z3743⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z5063,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1552,Z6845,Z1552,Z1552⟩,Z2850,Z4082⟩,⟨⟨(R u52 Z999 52),Z5324,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R (R Z6987 u6 6) u70 70) u111 111),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u57 Z3110 57),Z4312⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4626,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1251 u120 120),(R Z5775 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u37 Z2285 37),Z3489⟩,⟨⟨Z506,(R Z4836 u8 8),Z506,Z506⟩,⟨Z1470,(R Z6214 u111 111),Z1470,Z1470⟩,(R u52 Z2661 52),Z3814⟩,⟨⟨(R u16 Z783 16),(R Z5111 u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1598 91),(R (R Z6891 u6 6) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2924 57),Z4140⟩,⟨⟨(R u21 Z1046 21),(R Z5386 u120 120),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1902 101),(R (R (R Z7024 u6 6) u70 70) u110 110),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3173,Z4412⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4700,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1345,(R Z5853 u120 120),Z1345,Z1345⟩,(R Z2406 u48 48),Z3563⟩,⟨⟨(R u108 Z595 108),(R Z4895 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1511,(R (R Z6686 u111 111) u128 128),Z1511,Z1511⟩,(R u101 Z2734 101),Z3864⟩,⟨⟨Z905,(R Z5144 u120 120),Z905,Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6915 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2945 121),Z4190⟩,⟨⟨Z1136,Z5443,Z1136,Z1136⟩,⟨(R u112 (R u104 Z2042 104) 112),Z7205,(R u112 (R u104 Z2042 104) 112),(R u112 (R u104 Z2042 104) 112)⟩,(R Z3259 u128 128),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4540 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1197 u85 85),Z5587,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2159 108),Z7738,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3341⟩,⟨⟨Z334,(R Z4752 u8 8),Z334,Z334⟩,⟨(R u91 Z1388 91),(R (R Z6038 u6 6) u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2588 u116 116),Z3645⟩,⟨⟨(R u16 Z672 16),Z4980,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1539,Z6752,Z1539,Z1539⟩,(R Z2804 u102 102),(R Z4032 u8 8)⟩,⟨⟨(R u27 Z945 27),Z5265,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,(R (R (R Z6958 u6 6) u70 70) u128 128),Z1812,Z1812⟩,(R u57 (R u27 Z3003 27) 57),Z4276⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1227 u8 8),(R Z5747 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u112 (R u108 Z2260 108) 112),Z3432⟩,⟨⟨(R u65 Z450 65),(R Z4796 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),(R (R Z6091 u6 6) u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2649 52),Z3749⟩,⟨⟨(R u16 Z733 16),Z5077,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1564 27),Z6854,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2856 u120 120),Z4098⟩,⟨⟨(R u52 Z1005 52),(R Z5359 u120 120),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 Z1857 104),(R (R Z6992 u6 6) u70 70),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z3136 121),Z4328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5779 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2325 u110 110) u111 111),Z3517⟩,⟨⟨Z510,(R (R Z4855 u8 8) u120 120),Z510,Z510⟩,⟨(R Z1498 u85 85),Z6456,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u52 Z2665 52),Z3820⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z5119,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u16 Z1622 16),(R (R Z6898 u6 6) u70 70),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u121 Z2932 121),Z4154⟩,⟨⟨(R u21 Z1096 21),(R Z5408 u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1969 37),(R (R (R Z7029 u6 6) u70 70) u111 111),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3181,Z4424⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4712 u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1352,(R Z5863 u120 120),Z1352,Z1352⟩,(R u121 Z2525 121),Z3572⟩,⟨⟨(R u108 Z611 108),(R (R Z4900 u8 8) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1516,(R (R Z6714 u6 6) u70 70),Z1516,Z1516⟩,Z2764,Z3874⟩,⟨⟨Z909,Z5154,Z909,Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6921 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2951 57),(R Z4238 u120 120)⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z5460 u120 120),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u57 Z2067 57),Z7254,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3266,(R Z4498 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1158,Z5472,Z1158,Z1158⟩,⟨Z2112,(R Z7365 u111 111),Z2112,Z2112⟩,Z3275⟩,⟨⟨Z193,(R Z4720 u120 120),Z193,Z193⟩,⟨Z1357,(R Z5871 u120 120),Z1357,Z1357⟩,(R u52 Z2553 52),Z3613⟩,⟨⟨(R Z642 u5 5),Z4910,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,(R (R Z6721 u6 6) u70 70),Z1527,Z1527⟩,(R Z2776 u38 38),Z3891⟩,⟨⟨Z925,(R Z5187 u120 120),Z925,Z925⟩,⟨(R Z1734 u38 38),(R (R Z6929 u6 6) u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2973 121),Z4248⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,(R Z5643 u120 120),Z1206,Z1206⟩,⟨(R Z2193 u44 44),(R (R Z7758 u110 110) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3357⟩,⟨⟨Z352,(R Z4762 u8 8),Z352,Z352⟩,⟨(R u91 Z1393 91),(R (R Z6056 u6 6) u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2593 u116 116),Z3666⟩,⟨⟨(R u16 Z683 16),Z5011,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1544,Z6769,Z1544,Z1544⟩,Z2815,(R Z4044 u8 8)⟩,⟨⟨(R u91 Z971 91),(R Z5308 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1821 52),(R (R (R Z6977 u6 6) u70 70) u111 111),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4598,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,(R u112 (R u108 Z2266 108) 112),Z3449⟩,⟨⟨Z478,(R Z4802 u8 8),Z478,Z478⟩,⟨(R u91 Z1426 91),(R (R Z6096 u6 6) u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2654 52),Z3756⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5086,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u91 Z1585 91),(R Z6875 u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2864 52),Z4116⟩,⟨⟨Z1029,Z5372,Z1029,Z1029⟩,⟨(R u101 Z1894 101),(R (R (R Z7000 u6 6) u70 70) u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3144 121),Z4360⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4682,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5785 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2353 u38 38) u48 48),Z3539⟩,⟨⟨(R u91 Z544 91),(R Z4860 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1503,Z6562,Z1503,Z1503⟩,(R u37 Z2703 37),Z3825⟩,⟨⟨(R u65 Z866 65),(R Z5134 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1653 u80 80),(R (R Z6905 u6 6) u70 70),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z2938 121),(R Z4176 u120 120)⟩,⟨⟨(R u21 Z1104 21),Z5415,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1974 37),Z7056,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3207 u110 110) u128 128),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4518,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1182,(R Z5504 u120 120),Z1182,Z1182⟩,⟨Z2135,(R Z7646 u110 110),Z2135,Z2135⟩,(R Z3288 u48 48)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4728,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z5990,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2573,Z3633⟩,⟨⟨Z656,Z4953,Z656,Z656⟩,⟨Z1531,(R (R Z6728 u6 6) u70 70),Z1531,Z1531⟩,Z2784,(R Z3984 u8 8)⟩,⟨⟨Z931,Z5212,Z931,Z931⟩,⟨(R Z1759 u102 102),(R (R Z6948 u6 6) u70 70),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2977 121),Z4260⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1214,Z5714,Z1214,Z1214⟩,⟨(R u112 (R u108 Z2250 108) 112),(R Z7784 u110 110),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,Z3385⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4768 u8 8),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u27 Z1397 27),(R (R Z6068 u6 6) u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2639,Z3716⟩,⟨⟨Z703,(R Z5052 u120 120),Z703,Z703⟩,⟨Z1548,Z6839,Z1548,Z1548⟩,Z2831,Z4054⟩,⟨⟨(R u91 Z980 91),Z5316,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1845 104),(R (R Z6982 u6 6) u70 70),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u108 Z3094 108),Z4306⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4612,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1244,Z5760,Z1244,Z1244⟩,(R u108 Z2273 108),Z3472⟩,⟨⟨Z495,(R Z4826 u8 8),Z495,Z495⟩,⟨(R u91 Z1430 91),(R Z6150 u111 111),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 Z2658 52),Z3810⟩,⟨⟨(R Z776 u111 111),Z5092,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u91 Z1592 91),(R (R Z6887 u6 6) u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2872 52),Z4126⟩,⟨⟨(R Z1040 u116 116),(R Z5378 u120 120),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1898 101),(R (R Z7007 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3158,Z4368⟩⟩,⟨⟨⟨Z141,(R Z4694 u120 120),Z141,Z141⟩,⟨Z1330,(R Z5803 u120 120),Z1330,Z1330⟩,Z2402,Z3548⟩,⟨⟨Z565,(R Z4891 u8 8),Z565,Z565⟩,⟨Z1507,(R (R Z6654 u110 110) u111 111),Z1507,Z1507⟩,(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨⟨Z896,Z5140,Z896,Z896⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z6911 u6 6) u70 70) u110 110),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u121 Z2942 121),Z4184⟩,⟨⟨Z1113,Z5431,Z1113,Z1113⟩,⟨(R u101 Z1996 101),Z7176,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3211,(R Z4456 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4532,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1194,(R Z5547 u120 120),Z1194,Z1194⟩,⟨(R u108 Z2147 108),(R Z7691 u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3331⟩,⟨⟨(R Z326 u5 5),(R Z4740 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1384 91),(R (R Z6032 u6 6) u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2585,Z3641⟩,⟨⟨Z669,Z4976,Z669,Z669⟩,⟨Z1536,(R Z6743 u111 111),Z1536,Z1536⟩,(R (R Z2800 u102 102) u120 120),(R Z4002 u8 8)⟩,⟨⟨Z935,Z5230,Z935,Z935⟩,⟨Z1765,(R (R (R Z6954 u6 6) u70 70) u111 111),Z1765,Z1765⟩,(R u121 Z2981 121),Z4270⟩⟩,⟨⟨⟨Z35,(R Z4576 u120 120),Z35,Z35⟩,⟨(R Z1224 u8 8),(R Z5728 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u112 (R u108 Z2255 108) 112),Z3410⟩,⟨⟨(R u65 Z434 65),(R Z4788 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1401 27),(R (R (R Z6084 u6 6) u70 70) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2645 u116 116),Z3745⟩,⟨⟨Z724,(R Z5069 u120 120),Z724,Z724⟩,⟨(R u27 Z1554 27),(R Z6847 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2853 u120 120),Z4084⟩,⟨⟨Z1000,Z5325,Z1000,Z1000⟩,⟨(R u104 Z1851 104),(R (R Z6989 u6 6) u70 70),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z3112 57),Z4320⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4634 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1252 u120 120),Z5776,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u37 Z2291 37),Z3491⟩,⟨⟨Z507,(R Z4838 u8 8),Z507,Z507⟩,⟨Z1483,Z6224,Z1483,Z1483⟩,(R u52 Z2662 52),Z3816⟩,⟨⟨(R u16 Z789 16),Z5115,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,(R (R Z6892 u6 6) u70 70),Z1606,Z1606⟩,(R u57 Z2929 57),Z4146⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5403,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R (R (R Z7025 u6 6) u70 70) u110 110),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3174,Z4414⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4704,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1347,Z5854,Z1347,Z1347⟩,(R Z2407 u48 48),Z3564⟩,⟨⟨(R u108 Z600 108),(R Z4896 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1512,(R Z6708 u128 128),Z1512,Z1512⟩,(R u101 Z2738 101),Z3866⟩,⟨⟨Z906,Z5146,Z906,Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6916 u6 6) u70 70) u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2947 57),Z4210⟩,⟨⟨Z1139,Z5445,Z1139,Z1139⟩,⟨(R u112 (R u104 Z2046 104) 112),Z7229,(R u112 (R u104 Z2046 104) 112),(R u112 (R u104 Z2046 104) 112)⟩,(R (R Z3260 u111 111) u128 128),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4542,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1198 u85 85),Z5596,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2168 u110 110),(R Z7740 u128 128),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3351⟩,⟨⟨Z335,(R Z4753 u8 8),Z335,Z335⟩,⟨(R u91 Z1389 91),(R (R Z6040 u6 6) u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2589 u116 116),Z3649⟩,⟨⟨(R u16 Z674 16),Z4981,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1540,Z6754,Z1540,Z1540⟩,(R (R Z2805 u102 102) u120 120),(R (R Z4034 u8 8) u120 120)⟩,⟨⟨(R u27 Z954 27),(R Z5273 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,(R (R Z6971 u6 6) u70 70),Z1813,Z1813⟩,(R u57 (R u27 Z3014 27) 57),Z4278⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4586,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1228,(R Z5748 u120 120),Z1228,Z1228⟩,(R u112 (R u108 Z2261 108) 112),Z3433⟩,⟨⟨Z459,(R Z4797 u8 8),Z459,Z459⟩,⟨(R u91 Z1422 91),(R (R Z6092 u6 6) u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2650 52),Z3750⟩,⟨⟨Z739,Z5078,Z739,Z739⟩,⟨(R u27 Z1566 27),(R Z6855 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2857 u120 120),(R Z4106 u120 120)⟩,⟨⟨(R u52 Z1008 52),Z5363,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z1859 108),(R (R (R Z6995 u6 6) u70 70) u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z3137 121),Z4348⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4648,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5780,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2335,Z3519⟩,⟨⟨Z511,(R Z4856 u8 8),Z511,Z511⟩,⟨(R Z1499 u85 85),Z6494,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u52 Z2666 52),Z3821⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z5122,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u16 Z1626 16),(R (R Z6899 u6 6) u70 70),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u121 Z2933 121),Z4156⟩,⟨⟨(R u21 Z1097 21),Z5409,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7030 u6 6) u70 70) u111 111) u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3193,Z4428⟩⟩,⟨⟨⟨Z189,(R Z4714 u120 120),Z189,Z189⟩,⟨Z1353,(R Z5864 u120 120),Z1353,Z1353⟩,(R u121 Z2529 121),Z3575⟩,⟨⟨(R Z612 u80 80),(R Z4901 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1518,(R (R Z6715 u6 6) u70 70),Z1518,Z1518⟩,Z2766,Z3875⟩,⟨⟨Z911,Z5156,Z911,Z911⟩,⟨Z1712,(R (R Z6922 u6 6) u70 70),Z1712,Z1712⟩,(R u57 Z2952 57),(R Z4240 u120 120)⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5461,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u121 Z2093 121),(R Z7259 u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3268,(R Z4500 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4512,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1164 21),Z5475,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2117,(R Z7525 u110 110),Z2117,Z2117⟩,Z3277⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4722,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1377 27),Z5872,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2554 52),Z3619⟩,⟨⟨Z645,Z4911,Z645,Z645⟩,⟨Z1528,(R (R Z6722 u6 6) u70 70),Z1528,Z1528⟩,(R Z2777 u38 38),(R Z3974 u8 8)⟩,⟨⟨Z927,(R Z5189 u120 120),Z927,Z927⟩,⟨(R Z1735 u38 38),(R (R Z6930 u6 6) u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2974 121),Z4250⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4552,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1208,Z5661,Z1208,Z1208⟩,⟨(R Z2194 u44 44),(R Z7767 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3359⟩,⟨⟨(R u104 Z386 104),(R Z4765 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1394,(R (R Z6062 u6 6) u70 70),Z1394,Z1394⟩,Z2594,Z3668⟩,⟨⟨(R u16 Z684 16),Z5020,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1545,(R Z6774 u111 111),Z1545,Z1545⟩,Z2827,(R Z4048 u8 8)⟩,⟨⟨(R u91 Z973 91),Z5313,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1822,(R (R Z6979 u6 6) u70 70),Z1822,Z1822⟩,(R u121 (R u91 Z3041 91) 121),(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4606 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1238,Z5755,Z1238,Z1238⟩,(R u112 (R u108 Z2267 108) 112),Z3469⟩,⟨⟨Z481,(R (R Z4809 u8 8) u120 120),Z481,Z481⟩,⟨(R u91 Z1427 91),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2655 52),Z3757⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5087,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u91 Z1586 91),(R (R Z6877 u111 111) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2866 52),Z4118⟩,⟨⟨(R Z1037 u116 116),Z5373,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1895 101),(R (R (R Z7003 u6 6) u70 70) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3149 121),Z4362⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z5786,Z1307,Z1307⟩,(R Z2354 u38 38),Z3545⟩,⟨⟨(R u91 Z550 91),(R Z4866 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,Z6564,Z1504,Z1504⟩,(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨⟨(R Z878 u85 85),Z5136,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1654 u128 128),(R (R Z6906 u6 6) u70 70),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2939 121),Z4178⟩,⟨⟨Z1106,Z5417,Z1106,Z1106⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7108,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R (R Z3208 u110 110) u128 128),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4520,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1183,(R Z5505 u120 120),Z1183,Z1183⟩,⟨(R Z2140 u44 44),Z7649,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z3289 u48 48)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4730,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),(R Z6010 u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2574,Z3635⟩,⟨⟨Z660,Z4954,Z660,Z660⟩,⟨Z1533,(R (R Z6729 u6 6) u70 70),Z1533,Z1533⟩,Z2786,(R Z3988 u8 8)⟩,⟨⟨Z932,Z5213,Z932,Z932⟩,⟨(R Z1760 u102 102),(R (R Z6949 u6 6) u70 70),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2978 121),Z4262⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1216,Z5715,Z1216,Z1216⟩,⟨(R u108 Z2252 108),(R (R Z7834 u110 110) u111 111),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3386⟩,⟨⟨Z406,(R Z4770 u8 8),Z406,Z406⟩,⟨(R u27 Z1398 27),(R (R (R Z6078 u6 6) u70 70) u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2641 u116 116),Z3718⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z5053 u120 120),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1549,(R Z6842 u110 110),Z1549,Z1549⟩,Z2843,Z4078⟩,⟨⟨(R u91 Z982 91),Z5317,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1846 108),(R (R Z6983 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R Z3100 u116 116) u128 128),Z4308⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4616,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1249 u120 120),Z5767,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2276,Z3475⟩,⟨⟨Z497,(R Z4827 u8 8),Z497,Z497⟩,⟨Z1447,Z6162,Z1447,Z1447⟩,(R u52 Z2659 52),Z3811⟩,⟨⟨(R u16 Z778 16),(R Z5098 u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1596 91),(R (R Z6889 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2874,Z4128⟩,⟨⟨(R Z1041 u116 116),Z5379,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1899 101),(R (R (R Z7008 u6 6) u70 70) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3161,(R Z4406 u120 120)⟩⟩,⟨⟨⟨Z161,(R Z4696 u120 120),Z161,Z161⟩,⟨Z1331,(R Z5807 u120 120),Z1331,Z1331⟩,(R Z2403 u48 48),Z3550⟩,⟨⟨(R u16 Z576 16),(R Z4892 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1509,(R (R Z6672 u110 110) u128 128),Z1509,Z1509⟩,(R u101 Z2729 101),Z3859⟩,⟨⟨Z898,Z5142,Z898,Z898⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z6912 u6 6) u70 70) u111 111),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u121 Z2943 121),Z4186⟩,⟨⟨Z1132,Z5432,Z1132,Z1132⟩,⟨(R u101 Z1997 101),Z7178,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3219,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u85 85),Z5550,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2157 108),(R Z7696 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3337⟩,⟨⟨Z331,(R Z4741 u8 8),Z331,Z331⟩,⟨(R u91 Z1385 91),(R (R Z6034 u6 6) u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2586,Z3642⟩,⟨⟨Z670,Z4977,Z670,Z670⟩,⟨Z1537,Z6748,Z1537,Z1537⟩,(R (R Z2802 u102 102) u120 120),(R Z4008 u8 8)⟩,⟨⟨Z936,Z5258,Z936,Z936⟩,⟨Z1773,(R (R Z6956 u6 6) u70 70),Z1773,Z1773⟩,(R u121 Z2982 121),Z4272⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1225 u8 8),(R Z5739 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u112 (R u108 Z2256 108) 112),Z3415⟩,⟨⟨(R u65 Z437 65),(R Z4789 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1403 27),(R (R Z6089 u6 6) u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2646,Z3746⟩,⟨⟨(R u16 Z726 16),Z5073,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1559 27),(R Z6850 u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2854 u120 120),Z4086⟩,⟨⟨Z1001,Z5326,Z1001,Z1001⟩,⟨(R u108 Z1853 108),(R (R Z6990 u6 6) u70 70),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3118 57),Z4324⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4636 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1253 u120 120),Z5777,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u101 Z2320 101),Z3495⟩,⟨⟨Z508,(R Z4847 u8 8),Z508,Z508⟩,⟨(R Z1494 u85 85),Z6254,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u52 Z2663 52),Z3817⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5116,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1620 16),(R (R (R Z6895 u6 6) u70 70) u110 110),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u121 Z2930 121),Z4148⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5404 u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R (R (R Z7026 u6 6) u70 70) u110 110) u128 128),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z3178,Z4416⟩⟩,⟨⟨⟨Z165,Z4708,Z165,Z165⟩,⟨Z1350,(R Z5857 u120 120),Z1350,Z1350⟩,(R u57 Z2493 57),Z3569⟩,⟨⟨(R u108 Z606 108),(R (R Z4898 u8 8) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1513,(R Z6712 u128 128),Z1513,Z1513⟩,(R u101 Z2740 101),Z3868⟩,⟨⟨Z907,Z5147,Z907,Z907⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6918 u6 6) u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2949 57),Z4214⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z5450 u120 120),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 (R u104 Z2055 104) 112),Z7246,(R u112 (R u104 Z2055 104) 112),(R u112 (R u104 Z2055 104) 112)⟩,(R (R Z3262 u111 111) u128 128),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4544,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1200 u85 85),Z5599,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2170,(R (R Z7754 u110 110) u111 111),Z2170,Z2170⟩,Z3352⟩,⟨⟨Z348,(R Z4754 u8 8),Z348,Z348⟩,⟨(R u91 Z1390 91),(R (R Z6046 u6 6) u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2590 u116 116),Z3661⟩,⟨⟨(R u16 Z675 16),Z5003,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1541,Z6755,Z1541,Z1541⟩,Z2806,(R (R Z4036 u8 8) u120 120)⟩,⟨⟨(R u91 Z964 91),Z5274,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,(R (R Z6972 u6 6) u70 70),Z1814,Z1814⟩,(R u57 (R u27 Z3015 27) 57),Z4282⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4587,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1229,(R Z5749 u120 120),Z1229,Z1229⟩,(R u112 (R u108 Z2262 108) 112),Z3441⟩,⟨⟨Z471,(R Z4798 u8 8),Z471,Z471⟩,⟨(R u91 Z1423 91),(R (R Z6093 u6 6) u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2651 52),Z3752⟩,⟨⟨Z761,Z5083,Z761,Z761⟩,⟨(R u27 Z1570 27),(R (R Z6869 u110 110) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2860 52),(R Z4108 u120 120)⟩,⟨⟨Z1016,(R Z5369 u120 120),Z1016,Z1016⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R (R Z6996 u6 6) u70 70) u111 111),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u121 Z3138 121),Z4352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4676,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5782,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2348,Z3521⟩,⟨⟨(R u27 Z518 27),(R Z4857 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1500,Z6534,Z1500,Z1500⟩,(R u52 Z2667 52),Z3822⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R Z5123 u120 120),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1628,(R (R (R Z6900 u6 6) u70 70) u128 128),Z1628,Z1628⟩,(R u121 Z2934 121),Z4168⟩,⟨⟨(R u21 Z1099 21),(R Z5412 u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1971 37),(R (R Z7034 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3202,Z4430⟩⟩,⟨⟨⟨Z190,(R Z4715 u120 120),Z190,Z190⟩,⟨Z1354,(R Z5865 u120 120),Z1354,Z1354⟩,Z2541,Z3589⟩,⟨⟨Z618,(R Z4902 u8 8),Z618,Z618⟩,⟨Z1519,(R (R Z6717 u6 6) u70 70),Z1519,Z1519⟩,Z2768,Z3879⟩,⟨⟨Z920,(R Z5183 u120 120),Z920,Z920⟩,⟨Z1726,(R (R Z6923 u6 6) u70 70),Z1726,Z1726⟩,(R u57 Z2953 57),Z4242⟩,⟨⟨Z1148,Z5462,Z1148,Z1148⟩,⟨(R u121 Z2096 121),(R Z7264 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3269,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4514,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1173,Z5497,Z1173,Z1173⟩,⟨Z2122,Z7528,Z2122,Z2122⟩,Z3279⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4724,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1378 91),(R (R Z5954 u6 6) u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2557 52),Z3620⟩,⟨⟨Z647,(R Z4917 u120 120),Z647,Z647⟩,⟨Z1529,(R (R (R Z6725 u6 6) u70 70) u110 110),Z1529,Z1529⟩,(R Z2778 u38 38),(R Z3976 u8 8)⟩,⟨⟨Z929,Z5209,Z929,Z929⟩,⟨Z1736,(R (R (R Z6931 u6 6) u70 70) u128 128),Z1736,Z1736⟩,(R u121 Z2975 121),Z4254⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4554,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,Z5671,Z1210,Z1210⟩,⟨(R u108 Z2198 108),(R Z7768 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3382⟩,⟨⟨(R u104 Z389 104),(R Z4766 u8 8),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u27 Z1395 27),(R (R Z6064 u6 6) u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2600 52),Z3670⟩,⟨⟨(R u16 Z687 16),(R Z5047 u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1546,Z6819,Z1546,Z1546⟩,Z2829,Z4050⟩,⟨⟨(R u91 Z977 91),Z5314,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1828 52),(R (R Z6980 u6 6) u70 70),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3052,Z4302⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4608 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1239,Z5756,Z1239,Z1239⟩,(R u112 (R u108 Z2268 108) 112),Z3470⟩,⟨⟨Z488,(R Z4810 u8 8),Z488,Z488⟩,⟨(R u91 Z1428 91),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2656 52),Z3763⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5088,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u91 Z1590 91),(R (R Z6884 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2868,Z4120⟩,⟨⟨(R Z1038 u116 116),Z5376,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1896 101),(R (R (R Z7004 u6 6) u70 70) u111 111),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3150 121),Z4364⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1324,Z5787,Z1324,Z1324⟩,(R (R Z2355 u38 38) u48 48),Z3546⟩,⟨⟨(R u91 Z555 91),(R Z4867 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1505,(R Z6582 u111 111),Z1505,Z1505⟩,(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨⟨Z883,Z5138,Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6907 u6 6) u70 70),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2940 121),Z4180⟩,⟨⟨Z1108,Z5420,Z1108,Z1108⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z7113 u111 111),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R Z3209 u110 110),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1184,Z5507,Z1184,Z1184⟩,⟨(R Z2141 u44 44),Z7650,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3319⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4732,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),(R Z6012 u111 111),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2577,Z3637⟩,⟨⟨Z665,Z4957,Z665,Z665⟩,⟨Z1534,(R (R (R Z6730 u6 6) u70 70) u128 128),Z1534,Z1534⟩,Z2788,(R Z3992 u8 8)⟩,⟨⟨Z933,Z5221,Z933,Z933⟩,⟨(R Z1761 u102 102),(R (R Z6950 u6 6) u70 70),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2979 121),Z4266⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1219,Z5716,Z1219,Z1219⟩,⟨(R u108 Z2253 108),(R Z7840 u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3388⟩,⟨⟨(R u1 Z411 1),(R Z4773 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),(R (R (R Z6080 u6 6) u70 70) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2642 u116 116),Z3742⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z5062,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1551,(R Z6843 u111 111),Z1551,Z1551⟩,Z2845,Z4080⟩,⟨⟨Z989,(R Z5323 u120 120),Z989,Z989⟩,⟨Z1848,(R (R (R Z6986 u6 6) u70 70) u110 110),Z1848,Z1848⟩,Z3105,Z4310⟩⟩,⟨⟨⟨Z88,Z4620,Z88,Z88⟩,⟨(R Z1250 u120 120),Z5774,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u37 Z2278 37),Z3488⟩,⟨⟨Z499,(R Z4828 u8 8),Z499,Z499⟩,⟨(R u21 Z1455 21),(R Z6166 u128 128),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u52 Z2660 52),Z3813⟩,⟨⟨(R u16 Z780 16),Z5104,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1597 91),(R (R Z6890 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2877 52),Z4138⟩,⟨⟨(R u21 Z1044 21),Z5381,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),(R (R (R (R Z7022 u6 6) u70 70) u110 110) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3172,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4698,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1344,(R Z5811 u120 120),Z1344,Z1344⟩,(R Z2404 u48 48),Z3551⟩,⟨⟨(R Z589 u44 44),(R (R Z4894 u8 8) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R Z6682 u111 111),Z1510,Z1510⟩,(R u101 Z2732 101),Z3861⟩,⟨⟨Z901,Z5143,Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6914 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2944 121),Z4188⟩,⟨⟨Z1134,Z5441,Z1134,Z1134⟩,⟨(R u101 Z2000 101),Z7179,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z3258 u111 111) u128 128),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4538 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u85 85),(R Z5555 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2158 108),(R Z7735 u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3339⟩,⟨⟨Z332,(R Z4751 u8 8),Z332,Z332⟩,⟨(R u91 Z1387 91),(R (R Z6036 u6 6) u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2587,Z3644⟩,⟨⟨Z671,Z4978,Z671,Z671⟩,⟨Z1538,Z6750,Z1538,Z1538⟩,(R (R Z2803 u102 102) u120 120),(R Z4016 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z5264 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,(R (R Z6957 u6 6) u70 70),Z1788,Z1788⟩,Z2998,Z4274⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4580,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1226 u8 8),(R Z5743 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u108 Z2257 108),Z3417⟩,⟨⟨(R u65 Z441 65),(R (R Z4795 u8 8) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1404 27),(R (R Z6090 u6 6) u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2648 52),Z3747⟩,⟨⟨(R u16 Z728 16),Z5074,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1560 27),(R Z6851 u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2855 u120 120),Z4090⟩,⟨⟨(R u52 Z1002 52),(R Z5348 u120 120),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R Z6991 u6 6) u70 70) u128 128),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u121 Z3132 121),Z4326⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5778,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2322 101),Z3496⟩,⟨⟨Z509,(R Z4849 u8 8),Z509,Z509⟩,⟨(R Z1495 u85 85),Z6454,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u52 Z2664 52),Z3818⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z5117,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1621,(R (R (R Z6896 u6 6) u70 70) u111 111),Z1621,Z1621⟩,(R u121 Z2931 121),Z4150⟩,⟨⟨Z1095,Z5405,Z1095,Z1095⟩,⟨Z1958,(R (R (R Z7028 u6 6) u70 70) u111 111),Z1958,Z1958⟩,Z3180,Z4418⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4710 u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1351,(R Z5858 u120 120),Z1351,Z1351⟩,(R u121 Z2516 121),Z3570⟩,⟨⟨(R u108 Z607 108),(R (R Z4899 u8 8) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1515,(R (R Z6713 u6 6) u70 70),Z1515,Z1515⟩,Z2753,Z3873⟩,⟨⟨Z908,(R Z5153 u120 120),Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6920 u6 6) u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2950 57),Z4218⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5452,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R (R u104 (R Z2060 u102 102) 104) u120 120),(R Z7251 u110 110),(R (R u104 (R Z2060 u102 102) 104) u120 120),(R (R u104 (R Z2060 u102 102) 104) u120 120)⟩,Z3265,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,Z5606,Z1201,Z1201⟩,⟨Z2181,(R Z7756 u110 110),Z2181,Z2181⟩,Z3353⟩,⟨⟨Z349,(R Z4757 u8 8),Z349,Z349⟩,⟨(R u91 Z1391 91),(R (R Z6048 u6 6) u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2591 u116 116),Z3663⟩,⟨⟨Z678,(R Z5008 u120 120),Z678,Z678⟩,⟨Z1542,(R Z6759 u111 111),Z1542,Z1542⟩,Z2811,(R Z4040 u8 8)⟩,⟨⟨(R u91 Z967 91),Z5276,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,(R (R Z6973 u6 6) u70 70),Z1817,Z1817⟩,(R u121 (R u91 Z3029 91) 121),Z4292⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4588,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1230,Z5750,Z1230,Z1230⟩,(R u108 Z2263 108),Z3443⟩,⟨⟨Z472,(R Z4800 u8 8),Z472,Z472⟩,⟨(R u91 Z1424 91),(R (R Z6094 u6 6) u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2652 52),Z3754⟩,⟨⟨Z764,(R Z5084 u120 120),Z764,Z764⟩,⟨(R u91 Z1580 91),(R Z6871 u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2861,Z4110⟩,⟨⟨Z1026,Z5370,Z1026,Z1026⟩,⟨(R u37 Z1879 37),(R (R Z6998 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3142 121),(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4678 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5783 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2350 u38 38) u48 48),Z3524⟩,⟨⟨(R u27 Z522 27),(R Z4858 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1501,Z6536,Z1501,Z1501⟩,(R u52 Z2670 52),Z3823⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5125,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1634,(R (R Z6901 u6 6) u70 70),Z1634,Z1634⟩,(R u121 Z2935 121),Z4172⟩,⟨⟨(R u21 Z1100 21),(R Z5413 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1972 37),(R (R (R Z7035 u6 6) u70 70) u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3205 u110 110) u128 128),Z4434⟩⟩,⟨⟨⟨Z191,(R Z4716 u120 120),Z191,Z191⟩,⟨Z1355,(R Z5869 u120 120),Z1355,Z1355⟩,(R u52 Z2544 52),Z3603⟩,⟨⟨Z621,(R Z4903 u8 8),Z621,Z621⟩,⟨Z1524,(R (R Z6719 u6 6) u70 70),Z1524,Z1524⟩,Z2771,Z3881⟩,⟨⟨Z922,Z5184,Z922,Z922⟩,⟨Z1727,(R (R (R Z6926 u6 6) u70 70) u110 110),Z1727,Z1727⟩,(R u57 Z2955 57),Z4244⟩,⟨⟨(R u21 Z1151 21),Z5463,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2102 121),(R Z7338 u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3271,Z4504⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22651 ok22651)
