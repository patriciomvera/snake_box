import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s14797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 990869989521752078) (lf 57349) (lf 57349)) (lf 1466515) (lf 7449976939) (lf 878304192388087836)) (node (node (lf 954862087519273109) (lf 8707854079378573721626) (lf 954862087519273109) (lf 954862087519273109)) (lf 4228341791) (lf 16712114389) (lf 1008916280780783688)) (node (node (lf 105014166282383) (lf 130852890460196) (lf 105014166282383) (lf 105014166282383)) (lf 5436448837) (lf 141304358969585) (lf 8855464092651374805076)) (node (node (lf 11879653543) (lf 9445732885811436437596) (lf 11879653543) (lf 11879653543)) (lf 6241869851) (lf 3293509) (lf 16576544836))) (node (node (node (lf 1237127) (lf 6493974571253223391252) (lf 1237127) (lf 1237127)) (lf 2023615) (lf 9298240007368015970476) (lf 1135014319085289502)) (node (node (lf 88520954929301) (lf 8191147090228696973344) (lf 88520954929301) (lf 88520954929301)) (lf 11806492703664705568800) (lf 140754200477940) (lf 1080987063388209219)) (node (node (lf 35736342749209) (lf 8191345257408394657840) (lf 35736342749209) (lf 35736342749209)) (lf 6375989263) (lf 3162371) (lf 12013649934)) (node (lf 1450157) (lf 69825364418591) (lf 3178845) (lf 1062970470351863900))) (node (node (node (lf 13691617436) (lf 8781442893991406600212) (lf 13691617436) (lf 13691617436)) (lf 12416622745) (lf 62129856946257) (lf 963877534318641198)) (node (node (lf 981886983818403986) (lf 1071944679627030560) (lf 981886983818403986) (lf 981886983818403986)) (lf 97926681115943860034904130) (lf 2089087) (lf 1144046259834699888)) (node (node (lf 1008911880453062808) (lf 129749620490308) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 6241820693) (lf 3326245) (lf 1062947928685772826)) (node (lf 855780697969049742) (lf 53332689952801) (lf 3260781) (lf 8707556835206096961550))) (node (node (node (lf 1220629) (lf 8707583863400931000346) (lf 1220629) (lf 1220629)) (lf 12550774941) (lf 2007251) (lf 878307492936286266)) (node (node (lf 10805813397) (lf 90165322743844) (lf 10805813397) (lf 10805813397)) (lf 5436416069) (lf 70927023808625) (lf 8855392014166615818286)) (node (node (lf 1026919682362613922) (lf 130855172161606) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5839167561) (lf 3424567) (lf 16577232932)) (node (lf 7583834161) (lf 15504007331) (lf 3359103) (lf 7305703364793423233038)))) (node (node (node (node (lf 548899) (lf 120955809267726) (lf 548899) (lf 548899)) (lf 12416622741) (lf 62129722712165) (lf 1035935127148740636)) (node (node (lf 5838725143) (lf 6493992592248802672672) (lf 5838725143) (lf 5838725143)) (lf 12953575599) (lf 16443547861) (lf 1135017070347386952)) (node (node (lf 122606218076303) (lf 990888681219326000) (lf 122606218076303) (lf 122606218076303)) (lf 7315497029) (lf 141304358904001) (lf 8855464099248444571744)) (node (node (lf 12416589993) (lf 130856782774366) (lf 12416589993) (lf 12416589993)) (lf 1810525) (lf 3244363) (lf 129754385449028))) (node (node (node (lf 11208351879) (lf 87970862596116) (lf 11208351879) (lf 11208351879)) (lf 9076653869361316282518) (lf 69826572574767) (lf 1135014319756378152)) (node (node (lf 101715631349909) (lf 891800691847757856) (lf 101715631349909) (lf 101715631349909)) (lf 12953460897) (lf 140754200477880) (lf 1144037463741677664)) (node (node (lf 6510092321) (lf 122057602613296) (lf 6510092321) (lf 6510092321)) (lf 16040845519) (lf 3178773) (lf 806232304161914900)) (node (lf 1941677) (lf 140202833862815) (lf 3342685) (lf 1112519965682810988))) (node (node (node (lf 113260302033030) (lf 990873288056635412) (lf 113260302033030) (lf 113260302033030)) (lf 16711688377) (lf 70926084186193) (lf 1080971124630487086)) (node (node (lf 51129505521691) (lf 8707854082677108604960) (lf 51129505521691) (lf 51129505521691)) (lf 56630687899719) (lf 141304358887647) (lf 9150395792063801491480)) (node (node (lf 1017911383462019235) (lf 14764703812) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 134155184283858) (lf 3195179) (lf 98417028661280)) (node (lf 8781505959783715618958) (lf 70925010313297) (lf 3285391) (lf 6493974567954688507918))) (node (node (node (lf 46732801187861) (lf 8191093043734633545754) (lf 46732801187861) (lf 46732801187861)) (lf 16980123821) (lf 2056371) (lf 900827140743299136)) (node (node (lf 1286293) (lf 108862657576996) (lf 1286293) (lf 1286293)) (lf 745551) (lf 70927023743041) (lf 8855446067257749012544)) (node (node (lf 3154452519) (lf 1071977664975962192) (lf 3154452519) (lf 3154452519)) (lf 8120967255) (lf 3359035) (lf 98418102501424)) (node (lf 132503030849705) (lf 134156258156770) (lf 878297595049787416) (lf 96766553096206)))) (node (node (node (node (lf 1597575) (lf 129751902421006) (lf 1597575) (lf 1597575)) (lf 93696104730989123072213014) (lf 68727060930605) (lf 1144021518205829148)) (node (node (lf 14429659287) (lf 8191093047033168429088) (lf 14429659287) (lf 14429659287)) (lf 12819325087) (lf 1040503) (lf 1080980471888609364)) (node (node (lf 8191210140627843104918) (lf 891809488611885104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465223) (lf 141303956250817) (lf 9372063005305799114848)) (node (lf 1342130966965354530) (lf 105180088500219139439820828) (lf 3178833) (lf 13289021510))) (node (node (node (lf 11275534470) (lf 738671708118220820) (lf 11275534470) (lf 11275534470)) (lf 3825639449) (lf 132507192058031) (lf 1008913530458210348)) (node (node (lf 1269787) (lf 1153009474127560736) (lf 1269787) (lf 1269787)) (lf 9445602264933327044768) (lf 17114816699) (lf 1135032463510175844)) (node (node (lf 123705863954585) (lf 130853695766576) (lf 123705863954585) (lf 123705863954585)) (lf 7583965257) (lf 3277083) (lf 1062947928283119636)) (node (lf 26941189316623) (lf 9371954918371161129118) (lf 3391845) (lf 8117234003248553295886))) (node (node (node (lf 3288604687) (lf 1071938082557263892) (lf 3288604687) (lf 3288604687)) (lf 1531963) (lf 132507192107185) (lf 878307492533633076)) (node (node (lf 1279072873855819802) (lf 129753110380576) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 7896134315035445444742) (lf 9445881521099734106302) (lf 8265096200508301541416)) (node (node (lf 88255274378863047984037892) (lf 15838576708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 134155184283796) (lf 3326251) (lf 12013797408)) (node (lf 3288719405) (lf 141302345490593) (lf 3449251) (lf 87970459942926))) (node (node (node (lf 99516339658901) (lf 8117360110635189665818) (lf 99516339658901) (lf 99516339658901)) (lf 864793395117523100) (lf 9224480056518695862450) (lf 1026927930309902400)) (node (node (lf 18144022454287) (lf 1062939679261327396) (lf 18144022454287) (lf 18144022454287)) (lf 1695949) (lf 70926889590849) (lf 9372026958916594040896)) (node (node (lf 15503532199) (lf 1153043558988234832) (lf 15503532199) (lf 15503532199)) (lf 8120967253) (lf 3408193) (lf 1112511165563125808)) (node (lf 132504104607913) (lf 134156258156708) (lf 1035935126880305176) (lf 78070694838286)))) (node (node (node (node (lf 4630683653) (lf 6493947549655459119124) (lf 4630683653) (lf 4630683653)) (lf 1466535) (lf 110016824881924623630434348) (lf 1008913529518686238)) (node (node (lf 14429708439) (lf 792721499911225376) (lf 14429708439) (lf 14429708439)) (lf 17114325151) (lf 2089207) (lf 1135024766928781398)) (node (node (lf 1318945) (lf 999895880608383024) (lf 1318945) (lf 1318945)) (lf 6375989319) (lf 9482770506747171569856) (lf 806241099852414990)) (node (lf 7315267629) (lf 9298167940976811278492) (lf 3293521) (lf 129754385449040))) (node (node (node (lf 1409180) (lf 8117360107336654782484) (lf 1409180) (lf 1409180)) (lf 8120705081) (lf 8855513644349823500462) (lf 1135014320024813612)) (node (node (lf 10404368998033204142098) (lf 8781541979780278698016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630403) (lf 14020088513050675347548) (lf 1135033563021803622)) (node (node (lf 123708011454617) (lf 990900775847247940) (lf 123708011454617) (lf 123708011454617)) (lf 14295916691) (lf 3440927) (lf 990890334647713818)) (node (lf 105015240155279) (lf 53332690051153) (lf 3539303) (lf 6493947546356924235790))) (node (node (node (lf 1812111379) (lf 129752305074196) (lf 1812111379) (lf 1812111379)) (lf 12953542837) (lf 140753663541424) (lf 1035935128759353396)) (node (node (lf 10537361557) (lf 8117360116132747804708) (lf 10537361557) (lf 10537361557)) (lf 1646665) (lf 70927023841401) (lf 9150548923247225389096)) (node (node (lf 125905692598437) (lf 1062958370958999622) (lf 125905692598437) (lf 125905692598437)) (lf 1108003719927611542) (lf 3424565) (lf 806241101328810020)) (node (lf 4362477615) (lf 140752589668512) (lf 3219847) (lf 8117306060842591354894))) (node (node (node (lf 810733705035423890) (lf 84667764604954) (lf 810733705035423890) (lf 810733705035423890)) (lf 4362592315) (lf 8389566565) (lf 1135014321366990912)) (node (node (lf 86441664369572614550765582) (lf 8707854084876131860516) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1695939) (lf 70926621089889) (lf 8855392028460266979400)) (node (node (lf 1384489) (lf 1153051255569743952) (lf 1384489) (lf 1384489)) (lf 8120770585) (lf 3178821) (lf 1112518862144634928)) (node (lf 483379) (lf 131407143297191) (lf 878288799225069596) (lf 1071934784022282254))))) (node (node (node (node (node (lf 155653) (lf 9530114062) (lf 155653) (lf 155653)) (lf 11363716797751741530148) (lf 893035) (lf 878307490923020316)) (node (node (lf 1237015) (lf 122056126218266) (lf 1237015) (lf 1237015)) (lf 8523341883) (lf 16712114357) (lf 1035937878545055816)) (node (node (lf 122606352326799) (lf 8781713118765142343716) (lf 122606352326799) (lf 122606352326799)) (lf 6241787981) (lf 141304358969569) (lf 9298239993616737894484)) (node (node (lf 101716705222821) (lf 129757136912476) (lf 101716705222821) (lf 101716705222821)) (lf 6376087579) (lf 3162439) (lf 135804584968260))) (node (node (node (lf 1368199) (lf 720657308803399700) (lf 1368199) (lf 1368199)) (lf 1368215) (lf 1957999) (lf 878307491728326696)) (node (node (lf 10268893333) (lf 96767761055776) (lf 10268893333) (lf 10268893333)) (lf 141300197744801) (lf 1153058410315284664) (lf 1080987068958376032)) (node (node (lf 4362346527) (lf 120958090969136) (lf 4362346527) (lf 4362346527)) (lf 14966972615) (lf 3318163) (lf 1062947927880466446)) (node (lf 15906250925) (lf 105784551419033653416149022) (lf 3195229) (lf 14899634270))) (node (node (node (lf 1171471) (lf 81369229721620) (lf 1171471) (lf 1171471)) (lf 16711622837) (lf 62129856946225) (lf 1008913530592428078)) (node (node (lf 981886983952621714) (lf 1153009474127659040) (lf 981886983952621714) (lf 981886983952621714)) (lf 97926090784102505085681668) (lf 70927023726687) (lf 1135043458626453624)) (node (node (lf 1335331) (lf 130849266335812) (lf 1335331) (lf 1335331)) (lf 5704818709) (lf 3457321) (lf 806234503990509600)) (node (lf 1071961176731410598) (lf 6510321745) (lf 3309933) (lf 8781343811501069385742))) (node (node (node (lf 29139004497941) (lf 8781370839695903424538) (lf 29139004497941) (lf 29139004497941)) (lf 16980074669) (lf 2007219) (lf 1008913531397734458)) (node (node (lf 10805813397) (lf 990882084149559332) (lf 10805813397) (lf 10805813397)) (lf 1646790) (lf 70927023808609) (lf 8265096207105371308084)) (node (node (lf 1026919682631049378) (lf 999920069864292432) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8120885333) (lf 3473719) (lf 98418102403120)) (node (lf 97318524526761) (lf 1876069) (lf 3383707) (lf 792711605111881742)))) (node (node (node (node (lf 9518817198302440767492) (lf 8707854072781503954958) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148056213) (lf 68726792478821) (lf 1080971123422527516)) (node (node (lf 10268893331) (lf 7305649331493499338784) (lf 10268893331) (lf 10268893331)) (lf 12953575583) (lf 16443547829) (lf 1144024269602144328)) (node (node (lf 122606218043535) (lf 11811717168) (lf 122606218043535) (lf 122606218043535)) (lf 7315628109) (lf 141304224751809) (lf 9150666047623862812768)) (node (node (lf 828759099802173604) (lf 8781713150650979549278) (lf 828759099802173604) (lf 828759099802173604)) (lf 68725987057693) (lf 3260747) (lf 135805524607044))) (node (node (node (lf 13355835527) (lf 8707583860102396117012) (lf 13355835527) (lf 13355835527)) (lf 1515577) (lf 69826438291503) (lf 1144021519011135528)) (node (node (lf 12416393365) (lf 990879885126303776) (lf 12416393365) (lf 12416393365)) (lf 17248559281) (lf 8523849851) (lf 1080989262411497539)) (node (node (lf 88521357631641) (lf 8707863098672456384560) (lf 88521357631641) (lf 88521357631641)) (lf 14966972559) (lf 3277077) (lf 806234503185203220)) (node (lf 1433647) (lf 140202699579551) (lf 3162463) (lf 5903624714399380570126))) (node (node (node (lf 113261375774854) (lf 999880487445594132) (lf 113261375774854) (lf 113261375774854)) (lf 12416524441) (lf 70926084186161) (lf 1116999921649516590)) (node (node (lf 51129237069845) (lf 8781641058972081029152) (lf 51129237069845) (lf 51129237069845)) (lf 98530627489893313900199942) (lf 141304358887615) (lf 8855392004271011168284)) (node (node (lf 1351717) (lf 1062970465587003460) (lf 1351717) (lf 1351717)) (lf 120960574963860) (lf 3244331) (lf 891811143248035872)) (node (lf 1071961176664227982) (lf 53332555735073) (lf 3482023) (lf 720654010268516366))) (node (node (node (lf 83418980732527781374738436) (lf 90170288537626) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148121757) (lf 1859795) (lf 954870336271843392)) (node (node (lf 14832345237) (lf 990882084149657636) (lf 14832345237) (lf 14832345237)) (lf 876623) (lf 70927023611969) (lf 9150593972437638709312)) (node (node (lf 6912548903) (lf 1153042459476590672) (lf 6912548903) (lf 6912548903)) (lf 8120885321) (lf 3440955) (lf 135801497845808)) (node (lf 132504104607919) (lf 129757741858980) (lf 878300893584719896) (lf 8707655914397899292686)))) (node (node (node (node (lf 1597587) (lf 140747018862606) (lf 1597587) (lf 1597587)) (lf 1564857) (lf 68726792429613) (lf 878297595452440606)) (node (node (lf 10671546515) (lf 90170691190816) (lf 10671546515) (lf 10671546515)) (lf 17114325179) (lf 974951) (lf 1117009268907638868)) (node (node (lf 8191210140627843104910) (lf 108863462883376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 6376005711) (lf 141303956119745) (lf 9372063014101892137072)) (node (lf 1342130966965370914) (lf 105181121517887267174711324) (lf 3211601) (lf 16577511494))) (node (node (node (lf 13423018118) (lf 90169885884436) (lf 13423018118) (lf 13423018118)) (lf 8120639541) (lf 140203907735727) (lf 1026927928967725100)) (node (node (lf 32437673631771) (lf 8117459193125526880288) (lf 32437673631771) (lf 32437673631771)) (lf 1597507) (lf 2072701) (lf 1144039662764933220)) (node (node (lf 123708011454623) (lf 140749300564016) (lf 123708011454623) (lf 123708011454623)) (lf 7584096337) (lf 3326235) (lf 806232304564568090)) (node (lf 7449468943) (lf 9371950412022486253726) (lf 3457381) (lf 81373390077966))) (node (node (node (lf 5436088335) (lf 1153002877057892372) (lf 5436088335) (lf 5436088335)) (lf 11585104751532957909018) (lf 141303419363505) (lf 954870335466537012)) (node (node (lf 88521223397525) (lf 130852622024736) (lf 88521223397525) (lf 88521223397525)) (lf 8486430125394151096454) (lf 9445881521099733975230) (lf 8855392010868080934952)) (node (node (lf 95119098552483) (lf 15972810820) (lf 95119098552483) (lf 95119098552483)) (lf 6376054855) (lf 3440943) (lf 16577200160)) (node (lf 35737416622121) (lf 140752589668572) (lf 3473785) (lf 8707583856803861233678))) (node (node (node (lf 117108525703317) (lf 8191147086930162090010) (lf 117108525703317) (lf 117108525703317)) (lf 1135012671697354924) (lf 8389599349) (lf 1035935129564659776)) (node (node (lf 52229017165851) (lf 1071946878650286116) (lf 52229017165851) (lf 52229017165851)) (lf 1679555) (lf 70926889525345) (lf 9372062987713613070400)) (node (node (lf 11745419427) (lf 15838576720) (lf 11745419427) (lf 11745419427)) (lf 6510256153) (lf 3440961) (lf 12013928496)) (node (lf 1080961229026328744) (lf 1892455) (lf 1080971123154092056) (lf 990869989521653774)))) (node (node (node (node (lf 4630814725) (lf 8117261028144852451348) (lf 4630814725) (lf 4630814725)) (lf 1466519) (lf 110016824881924623227781164) (lf 1035935127282958366)) (node (node (lf 1253401) (lf 7305703374689027883040) (lf 1253401) (lf 1253401)) (lf 1581121) (lf 2023655) (lf 1144031966183538774)) (node (node (lf 18144022470681) (lf 11811815472) (lf 18144022470681) (lf 18144022470681)) (lf 7449731143) (lf 9482770506746634698944) (lf 98415820701710)) (node (lf 7315234853) (lf 9298154428528259072156) (lf 3342673) (lf 135805524607056))) (node (node (node (lf 1671324) (lf 8191147083631627206676) (lf 1671324) (lf 1671324)) (lf 8120639513) (lf 9372026984762365821102) (lf 878304193596047406)) (node (node (lf 102815008792731) (lf 990879885126402080) (lf 102815008792731) (lf 102815008792731)) (lf 1728707) (lf 17249050875) (lf 1144040762276560998)) (node (node (lf 864779649745649816) (lf 13288128580) (lf 864779649745649816) (lf 864779649745649816)) (lf 14430134419) (lf 3490079) (lf 1112510064575086618)) (node (lf 131403519221903) (lf 53332690051105) (lf 3178861) (lf 693632412504244238))) (node (node (node (lf 10134659219) (lf 8781713109969049321492) (lf 10134659219) (lf 10134659219)) (lf 12953542829) (lf 140753663525040) (lf 1080971125033140276)) (node (node (lf 10537361557) (lf 96768029491236) (lf 10537361557) (lf 10537361557)) (lf 44535120453701) (lf 70927023841393) (lf 9150593959243499175976)) (node (node (lf 125906229469349) (lf 1071965570347958342) (lf 125906229469349) (lf 125906229469349)) (lf 1108007568553853078) (lf 3473717) (lf 1112485875990003748)) (node (lf 7583703087) (lf 140752589652128) (lf 3375485) (lf 90169483231246))) (node (node (node (lf 954848893111279762) (lf 1062934181703090202) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362592303) (lf 8389566517) (lf 1144021520621748288)) (node (node (lf 88521357615247) (lf 122056797306916) (lf 88521357615247) (lf 88521357615247)) (lf 1794243) (lf 70926621089857) (lf 8855464086054305038408)) (node (node (lf 1333096279248805926) (lf 122060555403356) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 12691792315561036808216) (lf 3195205) (lf 1112519961656279088)) (node (lf 1482931) (lf 1108016365720846502) (lf 878294296783290396) (lf 1152999578522910734))))) (node (node (node (node (node (lf 286725) (lf 1071934784022380558) (lf 286725) (lf 286725)) (lf 11363716797751741530132) (lf 909419) (lf 1008913529384468508)) (node (node (lf 2080579607) (lf 8707863086577828479002) (lf 2080579607) (lf 2080579607)) (lf 4228243487) (lf 16980549861) (lf 1080973874818842696)) (node (node (lf 87421577519247) (lf 891809487940780080) (lf 87421577519247) (lf 87421577519247)) (lf 7315529805) (lf 141304358969537) (lf 8855446079352376918102)) (node (node (lf 11879653541) (lf 8781713149551467921500) (lf 11879653541) (lf 11879653541)) (lf 14967070875) (lf 3162443) (lf 1466436))) (node (node (node (lf 1630343) (lf 7305631310497920057364) (lf 1630343) (lf 1630343)) (lf 2023591) (lf 69826572574823) (lf 900827139132686376)) (node (node (lf 10805780631) (lf 8707655924293503942688) (lf 10805780631) (lf 10805780631)) (lf 12953526449) (lf 1153058410315284664) (lf 1117015865977405536)) (node (node (lf 35736342732825) (lf 8707854091473201627184) (lf 35736342732825) (lf 35736342732825)) (lf 16040714439) (lf 3514795) (lf 1153019920428040206)) (node (lf 1417381) (lf 140202833862871) (lf 3244381) (lf 16577822828))) (node (node (node (lf 3154370575) (lf 1062930883168206868) (lf 3154370575) (lf 3154370575)) (lf 12953526441) (lf 70926084202545) (lf 1026927929101942830)) (node (node (lf 1286173) (lf 8191345248612301635616) (lf 1286173) (lf 1286173)) (lf 97926681079912863791333380) (lf 115457138711704186634747966) (lf 1144050657881211000)) (node (node (lf 303139) (lf 140746078945348) (lf 303139) (lf 303139)) (lf 51132995510293) (lf 3522857) (lf 806241101060374560)) (node (lf 1071953480082833550) (lf 8657838173) (lf 3342701) (lf 9445426598155821203470))) (node (node (node (lf 46731190542357) (lf 738675006653104154) (lf 46731190542357) (lf 46731190542357)) (lf 12953493677) (lf 2056419) (lf 1035935129162006586)) (node (node (lf 1319069) (lf 11006410788) (lf 1319069) (lf 1319069)) (lf 745549) (lf 70927023808577) (lf 8412670166292385923136)) (node (node (lf 1026919682631073957) (lf 14764703824) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5839167513) (lf 3506487) (lf 891811144321777712)) (node (lf 132503030849709) (lf 59930162274341) (lf 3441023) (lf 8117360104038119899150)))) (node (node (node (node (lf 1204359) (lf 9445723835731228196878) (lf 1204359) (lf 1204359)) (lf 16443154597) (lf 68727060930661) (lf 1116999920441557020)) (node (node (lf 10671562903) (lf 738678305187987488) (lf 10671562903) (lf 10671562903)) (lf 17114341567) (lf 16443416757) (lf 1008922877850550356)) (node (node (lf 122608365592719) (lf 1062946276330995760) (lf 122608365592719) (lf 122608365592719)) (lf 1810637) (lf 141304224686305) (lf 9298240000213807661152)) (node (node (lf 3959808045) (lf 130857722298476) (lf 3959808045) (lf 3959808045)) (lf 68725718556701) (lf 3293515) (lf 108863664291910))) (node (node (node (lf 13356032135) (lf 8781370836397368541204) (lf 13356032135) (lf 13356032135)) (lf 4362543157) (lf 110621361578709332567638062) (lf 878300894926897196)) (node (node (lf 12416458905) (lf 10737975328) (lf 12416458905) (lf 12416458905)) (lf 17248559265) (lf 8389615675) (lf 1080989267981631588)) (node (node (lf 106113677910173) (lf 8781650074967428808752) (lf 106113677910173) (lf 106113677910173)) (lf 16040714383) (lf 3490073) (lf 1112485874916261908)) (node (lf 3288719375) (lf 9371954918371161194702) (lf 3318163) (lf 6051198666989325418510))) (node (node (node (lf 113261375897743) (lf 9932767252) (lf 113261375897743) (lf 113261375897743)) (lf 16711622825) (lf 62129722499121) (lf 1135014320159031342)) (node (node (lf 51129505521685) (lf 122056528871456) (lf 51129505521685) (lf 51129505521685)) (lf 98531217785703672605851654) (lf 141304358756543) (lf 8855446047466539712540)) (node (node (lf 29140078370853) (lf 14898937924) (lf 29140078370853) (lf 29140078370853)) (lf 134154714497172) (lf 3260715) (lf 1112497970349654048)) (node (lf 1450033) (lf 8657838161) (lf 3252619) (lf 7305631307199385174030))) (node (node (node (lf 86321931657363) (lf 8707601877799440515098) (lf 86321931657363) (lf 86321931657363)) (lf 16980025517) (lf 1859763) (lf 963877535526600768)) (node (node (lf 1810589) (lf 999889283538616356) (lf 1810589) (lf 1810589)) (lf 876635) (lf 70926889590897) (lf 9371954901322555981888)) (node (node (lf 6912598055) (lf 14898937936) (lf 6912598055) (lf 6912598055)) (lf 5839069209) (lf 3506491) (lf 990890336124108848)) (node (lf 132503030833321) (lf 134155788370084) (lf 878307490654584856) (lf 8781442890692871716878)))) (node (node (node (node (lf 1597603) (lf 9445795893325266255886) (lf 1597603) (lf 1597603)) (lf 1515687) (lf 110016824881924623630630956) (lf 878307491057238046)) (node (node (lf 14429642899) (lf 8707601881097975398432) (lf 14429642899) (lf 14429642899)) (lf 12819226783) (lf 974935) (lf 1135023667417153620)) (node (node (lf 8191210140627843072142) (lf 8781541988576371720240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7449747535) (lf 141303419248833) (lf 806232303759261710)) (node (lf 1417261) (lf 105181121531399715324264476) (lf 3244369) (lf 1466448))) (node (node (node (lf 13423149190) (lf 792714902841458708) (lf 13423149190) (lf 13423149190)) (lf 4362543145) (lf 140203773452463) (lf 1080971124496269356)) (node (node (lf 50031738724379) (lf 108862389141536) (lf 50031738724379) (lf 50031738724379)) (lf 565315) (lf 70926889492573) (lf 1080990367493259366)) (node (node (lf 123705863938201) (lf 8781713125362212110384) (lf 123705863938201) (lf 123705863938201)) (lf 101553901350691461298487368) (lf 3490077) (lf 1112485875318915098)) (node (lf 91277957943850287122137102) (lf 1843297) (lf 3424615) (lf 8707529813608332689422))) (node (node (node (lf 5436219407) (lf 120956211920916) (lf 5436219407) (lf 5436219407)) (lf 16845856923) (lf 132507124990128) (lf 1008913530995081268)) (node (node (lf 10805813403) (lf 792723698934480932) (lf 10805813403) (lf 10805813403)) (lf 8486466154191170060422) (lf 9445881518900173848766) (lf 9150539916047970631720)) (node (node (lf 99517145063587) (lf 1071986461069115460) (lf 99517145063587) (lf 99517145063587)) (lf 1108007568553951430) (lf 3375413) (lf 1062947929088426016)) (node (lf 3288719401) (lf 123709958095008) (lf 3539321) (lf 6493992582353198022670))) (node (node (node (lf 117110136316053) (lf 96767358402586) (lf 117110136316053) (lf 117110136316053)) (lf 1135012671697354908) (lf 8121131109) (lf 1080971125838446656)) (node (node (lf 52228882915343) (lf 1153011673150914596) (lf 52228882915343) (lf 52228882915343)) (lf 1794253) (lf 70926889525313) (lf 8265096218100487585864)) (node (node (lf 15503515811) (lf 15972810832) (lf 15503515811) (lf 15503515811)) (lf 8120868937) (lf 3522881) (lf 16577331248)) (node (lf 1080969475564863656) (lf 13208400242012121219110) (lf 1116999920173121560) (lf 9530015758)))) (node (node (node (node (lf 4764852231) (lf 8191048004439824875540) (lf 4764852231) (lf 4764852231)) (lf 1564839) (lf 132507057823917) (lf 1080971123556745246)) (node (node (lf 2214797333) (lf 792721500716531744) (lf 2214797333) (lf 2214797333)) (lf 70922862469153) (lf 2023639) (lf 1026943873429831776)) (node (node (lf 2214846493) (lf 1062946276331094064) (lf 2214846493) (lf 2214846493)) (lf 5302181903) (lf 9482770504547611443392) (lf 891811142040076302)) (node (lf 59926672416805) (lf 1826911) (lf 3178841) (lf 14765416540))) (node (node (node (lf 1671340) (lf 96766955749396) (lf 1671340) (lf 1671340)) (lf 12953526453) (lf 9372022478413690945710) (lf 878307492130979886)) (node (node (lf 981871590655615122) (lf 10738073632) (lf 981871590655615122) (lf 981871590655615122)) (lf 1859779) (lf 17249050869) (lf 1117024662070427760)) (node (node (lf 1008911880453079196) (lf 120952453726276) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1744981) (lf 3227941) (lf 999897533902471194)) (node (lf 131403384938639) (lf 6510338129) (lf 3195245) (lf 8117261024846317568014))) (node (node (node (lf 10403094675) (lf 6051252716781923729434) (lf 10403094675) (lf 10403094675)) (lf 12953542813) (lf 2056437) (lf 1116999922052169780)) (node (node (lf 1286299) (lf 8707655926492527198244) (lf 1286299) (lf 1286299)) (lf 4899528773) (lf 70927023841377) (lf 8412670155297269645356)) (node (node (lf 810742502202319010) (lf 122059079008326) (lf 810742502202319010) (lf 810742502202319010)) (lf 9076798001593970114710) (lf 3506485) (lf 98417297195044)) (node (lf 35737416605737) (lf 6913040483) (lf 3416479) (lf 9445471634152094990350))) (node (node (node (lf 954862087250813074) (lf 10335420442) (lf 954862087250813074) (lf 954862087250813074)) (lf 4362592287) (lf 16980582645) (lf 954873085252239432)) (node (node (lf 122606352326811) (lf 8707863092075386617892) (lf 122606352326811) (lf 122606352326811)) (lf 1925315) (lf 70926620958785) (lf 8855446078252865290324)) (node (node (lf 1333096279248805924) (lf 8707863122861712195676) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 1794139) (lf 3227973) (lf 135802974158916)) (node (lf 1532083) (lf 1108012517094375590) (lf 878296495806578716) (lf 108861181181966))))) (node (node (node (node (node (lf 286739) (lf 1152999578523009038) (lf 286739) (lf 286739)) (lf 12416622757) (lf 1941613) (lf 1026927927893983260)) (node (node (lf 5838675991) (lf 129752707727386) (lf 5838675991) (lf 5838675991)) (lf 8523341871) (lf 16980549845) (lf 1117002671837872200)) (node (node (lf 105014032031887) (lf 96762392510512) (lf 105014032031887) (lf 105014032031887)) (lf 6241755205) (lf 141304358904033) (lf 9150621006130030886998)) (node (node (lf 12416524453) (lf 129757271130206) (lf 12416524453) (lf 12416524453)) (lf 16846119067) (lf 3195211) (lf 2023492))) (node (node (node (lf 10134610055) (lf 8117288049742616723476) (lf 10134610055) (lf 10134610055)) (lf 2023575) (lf 62129856897071) (lf 1116999921246863400)) (node (node (lf 10805780629) (lf 8781442900588476366880) (lf 10805780629) (lf 10805780629)) (lf 12953526433) (lf 136905708437688) (lf 1135030264486920288)) (node (node (lf 4362346521) (lf 8781641067768174051376) (lf 4362346521) (lf 4362346521)) (lf 13893165199) (lf 3383707) (lf 1153057303823384590)) (node (lf 15906218149) (lf 123710025162911) (lf 3277149) (lf 1071986465699643500))) (node (node (node (lf 95668115988614) (lf 8707754996888236507156) (lf 95668115988614) (lf 95668115988614)) (lf 12953526425) (lf 62129856716849) (lf 1035935128356700206)) (node (node (lf 18143888236565) (lf 120957017227296) (lf 18143888236565) (lf 18143888236565)) (lf 97926681115943859833552900) (lf 115457101795695841518534718) (lf 1144052856904466556)) (node (node (lf 11208532131) (lf 999920069864292420) (lf 11208532131) (lf 11208532131)) (lf 134705007206549) (lf 3162411) (lf 1112485875721568288)) (node (lf 1071961176731410574) (lf 6510321697) (lf 3211631) (lf 6051252710184853962766))) (node (node (node (lf 46732801155093) (lf 8117306067439661121562) (lf 46732801155093) (lf 46732801155093)) (lf 12953428125) (lf 2056403) (lf 1116999922454822970)) (node (node (lf 14832378013) (lf 891802891542118436) (lf 14832378013) (lf 14832378013)) (lf 876621) (lf 70927023743073) (lf 8855392024062220468288)) (node (node (lf 1368103) (lf 1062970465587003472) (lf 1368103) (lf 1368103)) (lf 6510272585) (lf 3522871) (lf 1112497971423395888)) (node (lf 106114751783081) (lf 13134604257418382426148) (lf 878287699444989976) (lf 8191147080333092323342)))) (node (node (node (node (lf 1335431) (lf 122055320911886) (lf 1335431) (lf 1335431)) (lf 16443154581) (lf 62129722662957) (lf 1135014318951071772)) (node (node (lf 10268893319) (lf 8117306070738196004896) (lf 10268893319) (lf 10268893319)) (lf 12819325103) (lf 991351) (lf 1026937276360065108)) (node (node (lf 8191075032088930599054) (lf 1071953475719954480) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1941709) (lf 141304224686273) (lf 9372026976508780085344)) (node (node (lf 1342130966160048162) (lf 140753327095916) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 105181121531399715726983244) (lf 3342667) (lf 135802974240838))) (node (node (node (lf 13490266265) (lf 738671707312914452) (lf 13490266265) (lf 13490266265)) (lf 3825639465) (lf 140203907735783) (lf 878307491996762156)) (node (node (lf 828750302635278484) (lf 1062937480237973536) (lf 828750302635278484) (lf 828750302635278484)) (lf 141300197695649) (lf 17114833147) (lf 1117018065000661092)) (node (node (lf 123705863954589) (lf 129754184122416) (lf 123705863954589) (lf 123705863954589)) (lf 6510223433) (lf 3162395) (lf 135799618699284)) (node (lf 7449485359) (lf 8265145767599913156766) (lf 3514795) (lf 666610814739972110))) (node (node (node (lf 927837191354310790) (lf 1062930883168305172) (lf 927837191354310790) (lf 927837191354310790)) (lf 16711622809) (lf 70926083956785) (lf 1144021519413788718)) (node (node (lf 10478164982626875818004) (lf 8781650066171335786528) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 127008023060679) (lf 140203773386943) (lf 7896161319033439420456)) (node (node (lf 55528894308389) (lf 1062971565098647620) (lf 55528894308389) (lf 55528894308389)) (lf 1098999269653364884) (lf 3309867) (lf 990890335050367008)) (node (lf 35737416622125) (lf 6510223393) (lf 3408249) (lf 8117288046444081840142))) (node (node (node (lf 99516071190675) (lf 792718202181648410) (lf 99516071190675) (lf 99516071190675)) (lf 16979959965) (lf 1728691) (lf 1008913531800387648)) (node (node (lf 1302559) (lf 11006509092) (lf 1302559) (lf 1302559)) (lf 12175328519692063703106) (lf 70926889590881) (lf 9150666030031676768320)) (node (node (lf 11745435815) (lf 1062971565098647632) (lf 11745435815) (lf 11745435815)) (lf 8120885273) (lf 3350935) (lf 1112510066051481648)) (node (lf 132504104607917) (lf 1099008066820260004) (lf 954870333587488792) (lf 891790796243107854)))) (node (node (node (node (lf 106663500726406) (lf 9445804900524521013262) (lf 106663500726406) (lf 106663500726406)) (lf 1515671) (lf 110016382146554406048989228) (lf 900827138461597726)) (node (node (lf 10671546503) (lf 8781388857392947822624) (lf 10671546503) (lf 10671546503)) (lf 17114325167) (lf 2040055) (lf 1117010368419266646)) (node (node (lf 8191210140077751713934) (lf 990888681219424304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5436465167) (lf 9482770506747171700928) (lf 806234502782550030)) (node (lf 3288703013) (lf 123709890928797) (lf 3260753) (lf 2023504))) (node (node (node (lf 13423149208) (lf 792714903646765076) (lf 13423149208) (lf 13423149208)) (lf 4362543129) (lf 9372026984762366017742) (lf 1116999921515298860)) (node (node (lf 50031738707987) (lf 8707755003485306273824) (lf 50031738707987) (lf 50031738707987)) (lf 581699) (lf 14020102025499227619436) (lf 1117019164512288870)) (node (node (lf 123708011454621) (lf 108857020432452) (lf 123708011454621) (lf 123708011454621)) (lf 14430150867) (lf 3359007) (lf 135800021352474)) (node (lf 97318524477583) (lf 6510338141) (lf 3457383) (lf 9445399576558056931342))) (node (node (node (lf 5436219425) (lf 8707854076080038838292) (lf 5436219425) (lf 5436219425)) (lf 1126004372998078618) (lf 1153054011731837104) (lf 1026927929504596020)) (node (node (lf 10805813403) (lf 792723699739787300) (lf 10805813403) (lf 10805813403)) (lf 8486466157489704943750) (lf 2105473) (lf 8265105207707556298792)) (node (node (lf 99517413531813) (lf 13288210502) (lf 99517413531813) (lf 99517413531813)) (lf 1108007568553951382) (lf 3391797) (lf 1153019921635999776)) (node (lf 62125695688745) (lf 1153045214564941984) (lf 3187075) (lf 738668409583337486))) (node (node (node (lf 117110136348821) (lf 8781442897289941483546) (lf 117110136348821) (lf 117110136348821)) (lf 1135012671294636188) (lf 8121131061) (lf 1116999922857476160)) (node (node (lf 86441664369572614550798358) (lf 120957285662756) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1925325) (lf 70926889394241) (lf 8412670170690432434248)) (node (node (lf 15503581351) (lf 1071986461069115472) (lf 15503581351) (lf 15503581351)) (lf 8120967241) (lf 3547567) (lf 1062947930162167856)) (node (lf 434227) (lf 131407143526599) (lf 1135014318682636312) (lf 1062927584633323534)))) (node (node (node (node (lf 1171591) (lf 6051252713483388846100) (lf 1171591) (lf 1171591)) (lf 1564823) (lf 9298240007368016167116) (lf 1116999920575774750)) (node (node (lf 10330428900450345598996) (lf 8117360113933724549152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11806208975238511067168) (lf 13872528070710259515448) (lf 1035951072684589152)) (node (node (lf 35736342749213) (lf 1071953475720052784) (lf 35736342749213) (lf 35736342749213)) (lf 7449862223) (lf 9482761497348356702400) (lf 1112497969141694478)) (node (lf 11879686309) (lf 69825498701915) (lf 3211609) (lf 16577691740))) (node (node (node (lf 13691617436) (lf 8707655917696434176020) (lf 13691617436) (lf 13691617436)) (lf 12416622761) (lf 1974385) (lf 900827139535339566)) (node (node (lf 981886983952629915) (lf 1062937480238071840) (lf 981886983952629915) (lf 981886983952629915)) (lf 55531042054213) (lf 9445872513900345131228) (lf 1135039060579942512)) (node (node (lf 1008911880453079192) (lf 655428) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6241820741) (lf 3309861) (lf 1112511164086730778)) (node (lf 131404458745999) (lf 8657838175) (lf 3244397) (lf 84671925010446))) (node (node (node (lf 14161191059) (lf 87971265249306) (lf 14161191059) (lf 14161191059)) (lf 12550840493) (lf 2007267) (lf 1135014320561684532)) (node (node (lf 14832345243) (lf 8781442902787499622436) (lf 14832345243) (lf 14832345243)) (lf 5436416071) (lf 70927023841345) (lf 9150422825756193669166)) (node (node (lf 1026915284316102818) (lf 8781650087062056714310) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 6510272597) (lf 3359031) (lf 12013830180)) (node (lf 4362477609) (lf 15369789603) (lf 3539325) (lf 792711604306575374))) (node (node (node (lf 954862087519248530) (lf 1062934181703188506) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228341807) (lf 16712114405) (lf 963880284506996808)) (node (node (lf 88521357582479) (lf 129753378816036) (lf 88521357582479) (lf 88521357582479)) (lf 1679437) (lf 70926084087873) (lf 9150593983432754987092)) (node (node (lf 11342766245) (lf 8781650099156684619868) (lf 11342766245) (lf 11342766245)) (lf 6376104027) (lf 3260741) (lf 12013142084)) (node (lf 1466531) (lf 9076870067985174806694) (lf 878297595318222876) (lf 9445624756539425865742))))))
set_option maxRecDepth 524288 in
private def p14797 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x63a512c403031d0b46193802505a1001e003818e941b037c01d43bb860e0d144fd85a7077514a6119849e85cb016400c8a0d143214a4172899b0171284e02c8a12944712c4510c29309a10a4614880c093f700644fd4a1f8656042426441a3834600f24e6c9cd0065277e19f89de93470f944d149d9803e27642d880ab13c5287604c835a934710044d145538586154c1bd4a1b870627d618f85628763007c4fa8a1685a30b441d882d293b301244ec804a94330d0c506845f0585285e00f85ca93eb012402580ab0146276614a89d8933f007c4cf433b86760d621ddc3bb13e9285602e80c0942703cc1c180b8942310140c74107865a0122082c107020928361a18a0c941f01640354a0d813a01aa505c2450315282603c848d00f5281e081832b0991281619680290b861322054c32d01510b2e1a982ca8bb310140a285d8940710142b149fb860e27ea500c32d099127fe193804a93fb0d0c16149fb868a0b0a4fcc049004e08a219bc33706ad27de25d82ee93eb0dfc1c8499d815a26724f4c37f13d117462e889f093e7067c01c45e38032178a4f8c059019602e22e8c52f0ba127be006803293db05140c749eb8af20e042b149e9876e0e424cbc025002d2646178803a92bf158c2dd45dd8bba063a36ac0210061178e20b86db0ba117762a8858e8bb306cc0c745d7828e005a194c385065117461a282c68b97061401845b380ba02f20ddc0a7006102a60dd804a8143028405482288b6306040c482288b5f0c9c01580488763007c4cb432986520ec22d5c48d0da915de249899087eb124c1fa42c3856a0b0a163c2b5058d0b0615a82c0858b0ad4162449f891e127a263c491098d131624884c4859b0adc166420383ee080a165c2b7059515be188895e8a8b15dc2a245218ba214822a8c56f0aa115062b785408a6715bc29945858bb2161229ac5af0a6916362e585b28b1717742d845378bc614da2b1c5d70ac5002e2eb800a8b13175c2d542ef8b160bba2c3c58905dd16162c382ee8acb163417745638b0a0bba108c565042115862b182108a431584108400b8a42002a4f3c0d500760bd405e44a5892e12924e5c511095126ee24d89ba932b0cec4e544a7892e129a16bc2b905ad1b2611c86c884af07f412b44d189321342250c4970941135624c84d487fb126c1fe4993893626521ffc49b07fd0b5615c82d485a30ae4168414983fe0522383c49d13250d5624e835486bb12741ae4357893a0d5a1adc49d06b500a619680288b9b123c383457d8afa17342df89a093b306dc11444c3898610b2010c021004608a22e4c6db082d00a601481bd0095041608282288acf08442bb85668b4f169c2e4857e8a8f27642a349e58426070a4f1c01f00611b4624b86d086b312741ac45b58ba216d24f0c187015600c229dc5af0a75277e1e38390939b02344e649dd872214c42c949db82de070a297c52f13b3175c2bc49d7815e275610a81c293a7007c02549d1803e00d22efc49d0bbd257e18a831312bd0ec61e883b0939f26b42dd45a3814e00ca298c5d90b45132600f8048897b0e1405e40e7861a039c01d44bb8b9214c21d8c4c907610abe25d84bd08e10a8e15182af045126061798971840207fc00b48c587860f3c4624963815a00ca1dfc3bf12c60ef41e1898092c70efc4b583b712e10efe1df83cd078a258a4e6c0350066092c05745c381fe040411445ad8b5a170a4e5c09506ad14b624c82930a59134e24c84d2939308240558078938f085c10981168b1f163c17749c58af6164a254c497095116f62ec85bc894b093c25249c3851a1424158425383f202cc12949c183f2094a2f0c5e30bc1128e24b824d094526fe10f82b08af717642bd45df866e0d622bac5750aee177a2acc5d10ab115a62f18568937b0a540e049139236244c16d890a937705c41fe41e7851205bc0f381c09373125c25149b7892e12920e5c297086605bc0e549b5852e10e2102c1f70409150e2e58542936707f425882568b6f10cc0e241138aae173a087c10f043e044a232c465097d157e2e585b68907125c24182430945155e2ee85568a5b12c426945278a4e157c10845258a4a14b2367c1fd093212c4238452b921a12d448441c7880610620e2c1c5043a071a22fc57f07f7172429543f1893a024419b835687c3125c3674175893605d41f083fa87d70fac22f83f093630cfc1a187b08e1f1bb438784fb0e2126be070803a834f069c187803c8db716fc2cfc5cd0af903ae18680eb007512a612484a88aa715ec2ec859e836b06d410885530ba21582169c2b905a50d4624b824d09510d2e1a5846106a11b6622e846706911b5e0cf803c894f093425346d580ea0d32368c24f09511b3e12784a686bf1b3c36c86db06be1b52367c6cf0dae0d8c36846cf86d20dc436749978092012c01a803301320a541258996935b175c2a349ab8b92169a2a7c2b506120f9400d82c48a47148c2a749a98b0214fe2d6853e8a9317642a444a588fa12924d3c03500662696125818a8b07175c2c1400f801e00d24d1c443082d26862018416933f061401a499d814a08a24cdc5d70a5d14f62e6853c933301b400b4997893605c41144435893210d44cac17707fd0f9e1ee83e6932702441ab47078926125438346df84f209ec36f499187ba0fd20a9c153002d1b2611682370d91) (q (ReplayFast.packedGroup 6 0xae44b845b38802110c2d94a1b80ba0bcc17a8017147a051c08249cf833a100c4e7458f856a163a509c9f10b21082e0d2820a939f273c45a43bb835e06641dd49cf939e27b24fbc38313ee284a1ddca11139e0eea45ac3e5033a105a06fc2d9155e0bc4193832b065a22d454982b5122625cc4b6897508060c2406f85bb077629fc47740df92ea11dc50d80df12c922d645a805712252abe16c8aad803e132454689d29467007c4b84027804e28ca555c8eb032623b2015c49b093a00ac16b4aa983720404023452f93f614bc472497f862a0c4c4bf49e3814e278a45cc315062222e2529c8cb0772233a13bc49b05ad05d60c489ff037206dc2d783270572291400f897104ee0b5c24d817514a522d616d88b4954f007c552c2e3006928460a28a10943725d443e840514352a8e18989f58706158a0c1c37f080a27d20b2c18302c92a86049808d00f10426195810900912a6e0c380308b37007c2d145518aa2166a0b2c20702c927e62e189f884ef127404c8228817709cc05d827689870c7c2614a53803e294c2d84a4d8686293254bc0a313c529f604680ae896f006c25b45d18032174250cc0191431178e18585e2847313c411c49f1860a27c2253c313094d0b9606382e493d30c2454b45c9860e27a2089c23302250eee18483ba863b0c3c54d42cd863a0b321fbc32507ed0b1e18482c6809b0cb4026432981fa0ca2162c3090b920b122efc30d14f9024604885de932b12744ca44a388fe128a54fc08d02292a7614481c887470dfc1d149b5936a10da4d1c0c500750eee0ce89a2832703341dd40b580b216042bc857f0a46158c1fd8193016a01aa54dc1a900792a66074803a952f0d0c1634a95849e26e24efc30713bd2a4e00f803b13220bc454684c8946f0d041c8454b85b6153a29ec53d0a9527a619f89e89427031c50949a9818e283a250c48109410c6615b837f0632158a2ebc3a909a515d61c28a36896f26a4162447786fe27d2089c477022614a2239c2b9005a175a165c31905950a8623d8204847308e423984ad054215d425b447788ee080a285c50b049226da548c4ad13812a3e14b84d4851f0a3c12b49e789060d440b043598b3e161a07dc2b905760d62006c0fb01aa279c01d800d05e20122546c295006600d404b89cd015605bc11443e189020f82111c22303852a2e125822895130d44543c6d100612a161718032950703ec5004a81840e061c0ae4a7d81da29f253fc1a5007929f60d280408a1f143c0a04a7b80ae22ba53cc053115d00fe186803e934b0c0c4d24a7786060f0c19a4a75803e2644095804694e70f3c19a4a718b8a0cd2537c02505a504fe04d83b5027d29b6178803c94d7007c0c481810b86011a506c30d141929a607280388417082c0ae4a6782fe051c0ae4a6583f20a042b34a638702032405c4a618586169c1c74a5f820616ba2d2c5a50b9f167c160435981220d622c5c58b0b9d29761d4829909a91f6e3ed87f507ca204252bc48f04760214290441b82da06d220ac08f0116005a173c41505ce106a1fbc3f705ad294e049801694a30c4c1de8334949b0064527452988ee14a2525c49b093210da524c875089a21f24f8c401062a158a4d2c37f06261612166c01d0599025e04b808d0065165e019803502de2692204c4091126165c0d08a49007927664d58394807f03b40d0803e91cb0e044f84409881223fc3afc30f0ec114ce1a089e88813039c47b84091066294c185875f0fb6281c47d837f11de0ee43b082f10992239407780fb068a21ac1c8853313e11d86072803a8ebf23bc02a88db0b5303945264409881223ec2d4889301c2281c01c87db11de015452545a98b521f6c02988ee8b53102447d87610ebe007c195810d0092042c4ec859791b6015c477440981d623dc1bf83b711de0c4c07480eb11ee0c0c5298a5111ca23fc15a82e1067e0e442d289ab0b3e165c1608335081a102451d45338a6616a252ac2c30b4e0e42529ca551126294c06280a7007603ac52888e505fe23dc47f88ef056a295c46d8055089a1f6c503801f11f600cc1dc831306fe0b6452dc33514b328ac2c94a57818a293252ac0c5007223bc02b8a4a94a703144198a531126033447b830d0075294e41980c501ce23dc065886b11de00ec01c82f10342236c02a87db01f61322528c30f0075293e18082c28323100c0c84a4d834200e2525c1a111b526464c889d294930c3447b88ef11ca0bfc1788039018a039407480dd112620cc43583cb00a60d141c087db072213242d080ef133627c20d1c30f0345291e19689d2948b007c054451d8906057228dc16f031513161c280be850f005c4b88173045106fe14384c4809b06fc080804c894f0dfc181856488fb147428d847d094d27fe01589fe948722ac25a88ae88c3117423083a506ae087c2694a41885e1352257c4af09a528fe1dc83348b67158c2dd841885230a442d94a3d81b216ca51dc2ef147326ac1c74a3781a603f42d945c58ac616422a0c5410b8928d62c8833482a305140a8405b830e05fc0a9805b0451257e0d584388b1f0674200895f1345001e201858f0a66154400349a993520542519c10b0091001e00380b89463100c0cc895f082d0b1e00d83e5058d28be1fc843c945b0b6401b4a2b88061612514c4c9052a274a086c32b021a1322513c4030332) (ReplayFast.packedGroup 6 0x1be2ef81a50ede00e407480dd0e5a14bc39a402780ae1d4a000c0011236000406f802700dd024e184881911e5009e04988bd004e025c0d580c6812f2ae400f899113a6011c17880ef153203740554027804e024c1e0810b073e025c51489d502a50436200844300e102ae055884c820b0ae417140278656274c0d58027021a024c00f81c3042a05bc0b98031015e2a9c15c899900720694063c147088625d2055c0c710f9024e45e8795015600a4500832d0286024c0aa80d900ba2724082415586f62aec54b40938f2a0cb451480291402007c1af88cd012605540748aa082870c24426801902162ae455584730a9d042e426896d0326177c4b240ab917a0cb451480291402050c085801f0f2a0b5411480ab006201b60bc8309033223bc0a2806c828f0c244e788ee8287287c184884d014621f2063c52f12c9028e02c80c71431022e13581608007000c4cd8a6280df25cc000c01f01be051c468800100de2a1405188a70882022a05cc38113e1028e3a28ab680df000418082b5089a01bc05188b9157e050c05c82191122225c0be8a51080228342c989a5111d086622683010a9e01c42cf84010b2a294446740b98356026c2268301056a0cac50f84c901de02e407589cf112e217444783c3070206765098334817311340ce854f00e215e417684011336218c416852f00b202e4465419d90ba207c00c8a4d068614bc02c857f111e0fec18689a300d5050e22688b90602007c15a899113a6011c062832b011a050c05780eb01b205f42a780710afe10044d588cf0b92232a0a1c08d0136113418082130156044450681430a9e01c42bf84011356233c46585331059050e180814282fb224444b885d080227d42c88a5081470004051414391162244127881e80df11340008301003e0ad454280a311720f04037819d0356113400f8097015e03ac0a982f105f200ec01e8999032a050c201835a82a7007c514837b0386036410c8a1b0075025e10f822280df06ac00f832b021a009c04b89db00de070c5338219032a05f40a943c193a60e7e1788a7e86b7289c2ee85230a9216642e3833514a623141cf842c849f0ef4127417d87c605f2165c5810b5a0b9a0bec40313420b142dd8005135a289a051c32d05c61d44556406d87ca12da000c301003e015c55f809b0b2e112422082cb000201b407580ab01460f04347817d11be24b448a892700360d4c19f855282fb0cb45008029020a0dea036c2cb0b2e110455f809b00ae0c041ad8057157e165c2248441059600045588a468003026c180814b00da00bc0be80eb01460f041af892d122a249c1a9800086bf0cb4500802909360dea0bec09b060205f41adc92d122a21041e7824f86a62af20bec32d140228a4046811106b602bc506822b0482093c1e083d506960d7c0be85450baa14a41a1833f107114a637f85290dc51a3e237846308da25c43ac876d06920fbc1f2833f0d1d0b2e17182ca8b2f2afc02b808a833b08544f241538656274c2648027021a007c04b819d05a9025e19589d3004e04344eb408b803e0b8c165806d07d6165c46d8a4708aa1bea036c9d10496007c04b82f105f200ec01e815300da022c057409793a205fc00f8a290992025c088849b13990b2e4e8801f0656274c1658596957f007c542419d80de05cc0b0407180360f940ce82c480df02ac038806f00760bcc14348db87ca236a55dc9d306f605bc10b818a92bb06944f0459d86220c4c4ae437b9452044426442cb803e2aec4c08a7e80030cfc2a9837b000216742c182ca957b00641a185528937007c24d80d9130200ea55cc30d01da00ea468cab911a12ade1968ab6817302e418689a295770cac086802715252ae602b892e956f0b8c556415582aa055c00b8ab585e600f2549c18702fe08a206dc0db0181233616a849b11991b560468228828f037c193814713a62a4c497832713a61b54549ca93156306ac46d8aa38a9e160429189ed8806066c4f64a9380ae113418081ab139e224a524c9c50a9d20662a7801b08e70f94105c1d70b01051e06f8473125e11cc19382b914661324514820b028e206241dc4411261206619384c908e6082c40c82b9146628a45494819857228cc558420b864e1324077820b143e228c41e82e510e9082e07788a3041620f449482e503262924506892284170c0415a820b149a167c2ca8a511251082e41d8a510806164c2c889a5154620e45068818828f0b540bf814704152ace223898c955f0b94443447388e61b52466ca9702211b5602b88d088e70c9c15c8a33099228a4180844d119a2abc07582d5042a05fc0a384730daa01bc0b083e300ae2acc2c085ad13412ace160833f118d2abe1938a1f099203bc02b882910be14bc2ef88c6919b0c9c26482b9146623345578ab180ba11cc24d4aaf864e28a426482b914662a4e00f8111152e016c4f0c0e900710f061e088c4919b1134180805713c2167c2ca8a511199278652688288e9b0c4c1e0833485ab007c08582d48937007c4f0810485ab2784114402b864e00aa06fc0df0936127416c801f05aa1d343c7c2dd0f1d1d3624e849b05b2007c16a82db0e9a015c3b341d7833a16b420181d7134306644d0476585ba25620ebc5230a7e05440eb89ec81bf037c3b2801f12e20ae43c6c2dd0f191d9616d8a3d0eca015c3a54a3d803e))) (q (ReplayFast.packedGroup 6 0x2d605a807d034629144c6407d803e01f416c803502ea02e203ec07d016b081c0c1407d8346011c10c80ef00fa0c04183884f117e259c1728a0d10fd01f600f8047043227341718175006229f412380ef0356068c4b9801f0062026c0d182b5148a216405a8a1f141a293403e8578816b21640a28405062a006c15a813f032a07d421f8a4d0686167c05a859514e6218209fc14b155e04fa10cc01f009216bc17882e3007a078c01a4047803e27fc02382e31399081e17881b9834200f20c1c22913a5058600d819b02c101b61a1806c827f234c44988291422151c10c407d931a261c0c1898280d709ac03e405993f615fc4d583fb068a14bc02c80cd01de04fc035417f894a142c0a041658e3a1c7c23840d380ba034c03c40bb85c6285c2d789ff011a06e40578a81040e0a940b283df07d2117424280bb04ae09ca0bbc1fb03fe05720b9c78d05b61e420b0c3e513da14f40a84153830a2a92026c99f02a60b8c052804c828f27ac4fd410d87ca1022085c41705d60cd2081c3e50596153a080c3cd08920cd205cc2e105ba255a050c2f1075d01b619f8826809b007c0a38a07057200ac5198100800b007c0a38a048003001416c801f02e6001405c800105ba2442000c0b9000a000402680a1043e0b7403640a185b21e641688764809b0004014804d065a001416c80b9003e280401980ad025600ec4c082d10f1e27e2049c3810ba101b64ad83bb11cd001e19e82c6800b001405c8001001a21fc4378309043e20644324005800202e40738221000e16bc1118a01021a0e040bf8309056a024c2008443067e01c4473831b021606640d785dd0af20012003c2210002039c05c80ef0206088c0368161021a0e04297817701c200e40ca800680db088c000810301de088418480e7016202e4196806d0ed21dac48b88d712320e04297833f0a9e0edc41b857f01c226ac1c784b3014101b607780b90002039c1108223050e14bc426806d13c50a1e184881911d5088e10f80008443000407380b9056a259c183833f070208842d78959043e23c400d82c30af228044bb831b14050886073896707020cfc183879b0f3202c415a80ef020614bc4b7884f076e26bc07082f1043e23c400d82c30af215fc4d5838f096602840c18976843300644fe405f80be0d220bfc309056a235c48f89110a9e042c2bc410d91d625a4086891682c30c2415a891911ae247c18f8160800f0e0418482b501261004221807111da0c7c23b81af0b6615e400385dd071a001600282c282ef0c24425883110a20c7c2c740b985c202e20b9c2b912e20b420b0c383080205ca050c04d005227e40508209054e020413a86d904ad050e4fd85a7019b0e041a280cb072102e6000817f019a0c0415a8a0701ce00340a1816101720c4c1dc837f067e088a05cc873125a0f0c05c844102ed0586490897f10e2249c1de8383088206720a1c00d028605820bbc3151469050e503844d012e0cfc1e1840300e2050c18a89888287025c5038301056a088419a82230b260e042bd88690e7a27ec0a1881c82c300340738219140e25fc2268301056a058452885930af6153c526817710ce1ce40a1881a8433039c503897a819b05fc18082b5140e039c10c8935125624940668925067e1ddc3bc8a4d149e20fc00d814311b9086600680e70431093e4e28a4e8433281c18082b50432093c1dc831306020a1c5598334850f0c0415a85930b2215ec0c18a4d0f4e1ea442d833f0286293c00d8902849f22144c58381062a111c1e1840514e108664be8985110225fc2238383080a1714528417f82fe0864497422983562a8a111c301056a100c51585631476164c2bc8335081a0b0210cc21901ce248c1bf8313148e06ac18082b50806129c2b185230af227b44fd87730eea20f40a184088433281c494417f82fe113411180970431058618981610e75089652c81548433039c3ce80e7148e06ac3cf8029009a26740a9844d06020862111ca0101fe088c22682eb00e2281c00f859d0f4600ac080814711f50886110873e8447281c073897b1506113418082b5110608861c083c314b505fe00f80e714022a0c07780ff02fe260c110844f003e039c5418a0101de05fc07f8a07005201344c787a5110e0a8c4ce82290a5e00c40198859047e0b8c070808100f21b6419b833904ae0fdc157827484430c04110831313060ee419a85930af629342c8858907460d4c00f8a07044600ac080814711fe006c19f8a4e8447007c42382e30b4508865038986843f06945344219939e23da0bfc7410f42260429789af0e6105f62c285c682ef0e0c515417386b2153a04bc33f07860c0415a8a510b26025c4d2416194a20e0c52c4155862628fa080c2b9064e27fc2d781010b860a1c0bb899505ad054e00f8147150a00c415c8327005616bc0bf8a33020227e20a3c0ad1535050e00f89e3014e05fc0c38a850b8616ba085c4010636158a06fc3431351036621f895e819b060c2bc40c793f60d1406689d90afd02ae20181990831025e176857b0a6201be160840b071d009e06c8a14800300043cb80010056126424e80df0602009c3bc87470ece0c44037877b0882100404b875b0a9e006c1f2859f058a16540ca874d066a00f43b883b505e20bd41d64097844a08840e183c080df1de45238a01035603bc0378aa30eb5) (q (ReplayFast.packedGroup 6 0xda61b486bf0d7a13c433a440188021a9435384ed0d45102e307860b09da1832200c4010d7e13e4361440189e613bc35e436986d219e4276867686d313ec27a86c286cf0da41bb83670d2d0da634383690cfd0ff617d82f901f60eca1fbc17107fd06a6179803d03420fdc0d483e311860ff4499800100a2201a039c39700e60d2a1fec94507ef0fdc49981b985e606e21fbc3e3039a015c45881a907ed0fe6179803d04ce00ea1fbc00100aa1f421fac48d06990f8e179876087bf004454443db842e26fa1e7c0d701fa131202fc08100be01e21e3c30714c1031e18380c687830d0c42443bb921e06b43fc43b7843a0ff44da4177849605da165c233059507c612281f113850ec623f83e8875f1934278864a8483061c01b800f048205721d6c5cf0b0d0eae292809e82a7080c0a983e6862b05641f5419d862a0672067ca91019e14d42b640f7816603da032c06900ca17aa1d1c08514c90e7e4a582af11c50e56215893082ef05bc0bb420580d20812035c06b00f506a60d48ab481ef0a044e080f70a7615b21c9c4ad04a50b4e02a87d2805b00b41fc82d287230c0c4ee8334834f28e42e04197882a02ba0c4c249137105de14a86d482e711ec101416589022a520a9c58d0ab503ae099804881770594078815301d606540cc8a6901761da20b2c165080e06240b9416582a603ac0d384070312065c3b441538346054c07580f102ee059405d41a781d6066c078417783361d720a9c0eb032a054a075c0eb0f2905ce0d3875c81d702ec0b280eb0f2a0624203845481d70c74075879500aa1c840c0878481d70e4401f80f10f3a05dc06d843f0726100c3c280eb021a05cc05d82c500361d721c9c40301b61e14086817307260b1400d872a872704342f1439188b6114c3b9438f87560a6404c84d308ce0d721c5c285010a149a05bc0b703210e1e15e83ec86f712d4386435f85760bcc1cc834e86b70e14013435985e610841f7433d851207ac158433b817224fc16f893a84a70a04129433986720cec028805511790cee40180570fa10ce645187e900a6246a19bc89f117601543e741078382041c0e1432b8b6a0fd218dc39b07b50c361c6838b0d190b9605c878685ab0b544878441120d0b56226844312850676182819c85a310cc0e1408f865a007c0148033006a064c0478a8a859711d424f405981960162157c3e512910a96183833f0b4a0e52148c08d050f0ea408840b5816a15044d0427188060d62051c3010145033618380cc82870c1c0a14255889a20ea0aac30302a908e613c8238845328f41684093860e024a0b2c0e502c9089e02e829082130c04084421b8132086a04ac095067503c60c48798800703c41e3833f060e0e044ef8a5500061682111c303078628da110c01f12c6281210dc3a7066d016600c805883f707ec11f85c28277029c071813a82bf120c03c408b8116057a10cc433052e1342103c48508ca0fba100c193038507fe0f489da83fb07a428d41f3861e05d203ec38700f9078e2788112836f06dc0f186eb09d21c420f1c4e709fe1bca0dbc4fb09f21384376408f811a023c024419380960a54024418f890226e20c4c0bb031201543af85a90eed062605d875f031e060439140eb81d603840c4418f81761d7c3c4418988c611bc0fd8201069201fa0c1c30f135d0606023800082cb07f40fd81a102c905d606a803a82cb0aa413840bb8176073402b80550e921c540a8c31d000104fe25d88e48177059409f80530e92059409f80530176068c3aa830501b61d2c0bb8743062e152c16d857f135600fc0d0812b0e9e00e4394834502ea03140a882ed0725059602380ba82a30ad401f80dd0e9e051c399413f817611b4234846308de068c0bb80db0e461c5c0b2871b05b6152c2c0853f03360f9400d84031546054416281ab027d05de0cf815282eb07f40fd84b3096a1d5c155827282a706140bb40a385c2028a06dc1ff04020ae44cb40bb8ec60c74000871900a61d1203ec05d04aa036a026c303134a164c0aa4047808e007c026802b02a5013603e804d008d01f6023807d0176069c4a840bb808e06140c080bb02ea0ec205dc047080e02ea0c0c19f02ed05d617886d6808f011c03e8786808f011c03e8a4512a5011e023801f130206e2023c12b008d042618283031295011e00f8047155204240c080308213007c55481090b61011e20481a300fa254403e893f062a1004220830500fa060c456804705a205140cd81ab079e0b640ba818e8307007c1718047151a08620c0c99d036e29d20bac551066901f603e812b8342278205ac19b02a101f603e8a1713e61b5c17881830256132203eca4500fa05d405a890082eb0b644cf89d102ea23bc16d88e8816b16a405a41098302062400f8aa90436089c53589f903c629b205ac07d034602d40c188f1111a20c4184810901462192084ca1f141a2aaa05ac07d016a060c08488328307068c05d4109803e060c1958109099203bc0c98301014621aa0c9c85d0a5e00fc447418388820c540c140b58346216403e81a3016a02ee4cf819f017502d618a83010346007c44a8405032623f408480b483270ad40c989f711f228344364183860229342cf8595066a29441e78890816b2254051886c80fb16a400f8a4500fa02d416c803502ea25d416d8960827f05e421f81a103e5) (ReplayFast.packedGroup 6 0x10d420b80b104fa0da422b842d02d60774290857302460a7a087c471026a187c14d801105f2043a08fc471026a187c137829b06d2004417c8433021f118c02784f6808707e414d81a909e211c413780b100ea187c13e8369046e0214021852101f3033c2178433082e05b423140cf82ce06a41b482bd05720ffc20b816d02d6118c216829703fd02c60d48369057a0ae42498495082e1a5c21783ff074a087426a4043835213c403a861f010a048411b827d04de0a6c1b485390ae60a7c0e680b108662a3c0e2839d008502c614d81d908c501d60d4826f08e20a6c1b484f105720a64097849b08260ea41c78a410866199c34b84170b9a118c36f81f902da01d42fa8237010e14842b58a91016202be27f810e80eb06a414d836908e209bc1d48299011a13fc08a4065835213c414d8013018a0194030815f06d211c4137807500f217d4504807b041e04943338279019e187c14c83a9148202ba067c2bb0166033c1c4834880eb03140d4815f08e209bc14e829b06d2018427882b9029e187c08f81d304fa01d4048865d02e61a5c0fb822d0542199c24a80890aaa155c258852d0a4e14dc2b88219073a03e414f81b108c5074e08f8061018a004c03f8693041e0e3433382790166033a0afc0c50026057c0b2848300fd057e062801302bd02be20b80af092603140d4847104de0a7414d836900c213c415e82bb07120d1c367866703f209e40b980750bea08dc09280cf0166187c24d821b08661a5c231808702da0eac108417380c20314009865d00f208b415085550ad20e4c30f814f853204c414840af892606a4137847105360da427882bb06921b6424684610432197434b846303ee08b4150827b02da155429380890c3e027e14c85d680cb03140d484f105f60bcc03283df013e0e6c349838d10a9027e0d484f10696027c0b9865c813f03140d4847104de0a7414d836909e20af415d82b903ee08b41508555013e11bc0488697069a125422e848904321abc231827b029e10b44dd824b082e02bc0b68526813f08b4150855d0a4a06a4278847104de0aec092834d08c21a5c043809e80cb019424181a909e200540b981d306861a4a0e9c2bb039f12341a74173818a0bec17982bb039d019606281a909e20a6c00a82fb05e60af415d82b900ca0e241cc839b055e0da4137865d053a07dc116847b00c611bc0488697069a125422e848904321abc231827b029e10b44dd824b082e05b405785270ace15542ed85b902e60f9425c8577095a108c5108666815f020c04480af0262187a0a7c27b092a08b40fb814f02d2074c0b985550aae149c2b8808301120a7c30f811905320a1a032c1a907ae0d2c03240698caa01a434640658da201921ebc4f10cba01a41a5869280cb019432980630bdd0ec634880690cb50ebe25d867b0cf2137433742af85f60bcc15d839b09020d32107c2bd0576083c367429d85f6004c0608413017909be25284f109ca1b1a0e7c3f5073503b606284de80cf0af41d84015802a03b426f401589be00541fc806704de19e20b1c15d0cd9019e0d4831d12a212d44a4401589be019c00a81a9063a058c0d0852a82c706a418e829d01ca290a0aec2bb0572119a045c011150d00560d4831d002a022c1f78951096a238c157819b0c65022e0d484f1063a18dc4a884b50336238a00ac31d002a058c0ae808a82c700540e784a302c5073e0d484f109660fe418e83690c6e129422b83af039e0614295406789be09bc03383d709bd115e14b843303fd0f5e179803d03521b0c27286c7094e1a9c1fc836900220be422b81ed07ae0a5c219816f14ba01240e443d783520fe41b4845703da1b0c27286c7094e1a9c00882f9075e0f5c097804b0c42076423a43d789fe13dc31083a907ad115e0d486c309ca1b1c25386a707f20da418e84fb0bee04d427f8457075e13dc3108299011a0ea408a445783ca115a27fc01105f20124025843314b913ee04d80110061019e26f84f9156a09ac27d83510cbe0c741f786b10c52053c36882bb00ce01ae240834880cf17dc009869500d6019a1f7c2bd07dd13ee18e82bd076200544f341638906058a1f7c47f07dd13e626f826f84de2ad227bc123008a1f4227ac079069913b635e86c109b21afa1afc2fb09020d7a274c1a9002601e403f813902ca1002273c40d0c65137e179803a88af10cc22b4413875214b2106c6ad08261afa0aec2bd002a0fac1f4820d02b9134e26984df0d52136435344df89c613bc36344d38d861b1426e86a481d7004417c80ea89a3004415c8aa4898b0af415c8431132512ee25d86c709d61a9a25dc4f709be1aa225bc2931365129e27b84fd0d8511c623886c309fa1a9a021c04301f1129636284df0d85126e0d4847109e2137c52e86c4890b06a433c867709b213bc33d8a5d0cdd0eee1dd81b3035e1f7a23bc63d03c2192223ac0450fbd0fb625183ec88e70d8c335447189e213dc352446f8bea13c42f6446d80aa1fd2234c2bd05721aec4dd862a88cf0e941aa43b785fa0af417c82b9076d05ce116817283e30bf417c81f1048a0cf421e406780ce20ba232c6870d1213643454463875e18f2216c42d0c510fb615e80150a3a11fc1f64453831a192a221c2fd05e626dc4dc847f083d105e20b86b8885b188c2788626882f1adc2788672882b19a434384f10d11)))) (q (q (ReplayFast.packedGroup 6 0x1f8a044c6b10ce21abc0f186568087010c0188678802b00c400a86c681070bf417982bd010611fc0ac842107d1021e043863909ce18d2043c20d0822103c3584085881a25da041c47f070d01de14b82d0809f0274027402d864a00b2018c4b3006101ce183814680d70c140854069860e2952001c0c90005019e18488b480cb0c244e7406385c2025a027c01901bd010615e82b9137500c61fc83df0352010c018867709de19bc1ec8043035219dc277866f0082194411981f7002a19ec1d283a90cda18540318661009e01aa031c089008619dc24781a906d2005433d82bd057612c43678a230432108c2178463082e0a140b685610abe15dc1b18671091219aa027c043002a19ec0d4867709de19bc1d2866d0752013c0398472809f094402186150cee019c3014041802a010c33d81a9057a0aec241867709de19bc027860300c61b3c032866d00d20ea430a8041023617b4045847280d3010c00a867b0062120c33b81a909de19bc027829d06d201a4057861480d30aec15e8015008619ec03186cf090619dc0d484ef0cde013c30180ef00cf0474020406585760af400a80430cf6018c36784830cee06a4277866f009e180c15c83a5071e1c1c30a8041023617b2031c0430062120c33b81a909de19bc02782fb05e6123418d404f8086005433d804f0cd619dc0ae83630cd9013e15d8077072e073a018c0430062013c031866f0da217b425083730cd5018e02780430062019c00a867b02ba19b4368866b06ca17b2027c04f026e137a027c04f139600c2027cab500620bec179826704ca0e64274835f049206a40c4844308fe013c279860b07620c3442a404f8d461814034869d061a103442b403180620aa401881a9009e13bc247801500860af400883690cf619bc03185ed0476019433081f9010a121409782990752027c2118433085e1144054829d022e1174231841707d2020c13f816d0ce215842af8576810b010c02781a909de19bc03185ed00ca19840fc823b002a19ec01881cd091e18540428281010e033c140808503f208ec1b481cd091e15842a180b10c4607b40f4810f0c5d02c611d817a810f0da42118433085e118c20b80450835019600a80430cf614b41d2806480c706a402784ef008619bc00a867b023204c409a829d096e0102018c1a9009e13bc00a8043006219ec3378063052612c429683a50cda0dbc2f68135053a095a031c1a9009e13bc02180310cde005433d82b900c60e3c098866d00d70dbc2f64063808600c40d4804f09de19bc08c8041026a17b40d484ef008619bc00a80630cf501961b7866c80c70dbc0b140418086185433084ad0c06094c059856b0ada156429a80d107120e3433580410bda022c328834b046601841504041850207e400a80430cf606a41b480f914ad00c60d4804f09de004417c80ed008200c426984010c0a04b402485b70cc6190c0c682670c6100c62478015035204cc09b81390bf2184420586010bce0a0422c803103f208ec0428423085e17fc304804502da0e8c0da85b903a207542bb85fd0bf6181c20e83148083005417d801300c604cc09b80bd00821842031c25d0c0900c614680eb0272004421981c902de00c2027c04307f219da020c28d1365005602181a909820054269806509da01ac26c8677016219740208119026604e409b861f0bea1834042823100c60a841d5855c8083013c179825b04ba0102027c1a909b21974255849105f60af400882f900260ae4333828301ee047c133860d0182021c3138245137607c419e82b10d6e192c145842b0c3e013c0598877035a1f0a043c3db08f607dc15c822f0242192c0b4808705620a2c30f8253016615ac42f85590a42046c10280890bea1a4c0488696810f07dc10982470bea018c15085550716021c2934121845e07dc14484c5067a1adc123816b0bea018c15085550ad2149c1298087810e187c34b83a70221047e0d484d90cce03dc1ed865d050611ec0fb84ab09220aec15c86370242192c14484c5067a1adc10a822b048a091c08f81c30c4e17d42aa842302d617842638527073a021c1ae8696824306a426c8637031a199a08fc22b048a080c0a6862681ef07bc0f584530c6d02c600a8043035201ac26c86770982019427684d3047a02c419e825903521364333864b04ca063431b40b18352136408c8133027204dc30f85f50c1a021405882590ccd02c625582bb057203dc1ce83a106aa1a5a045c2bb0b5501ae0d4801509820ae403586950d8600440828465011600ca035c1a9002a130415c82e308ca00541ba86c280cb138426d86c2802b12a42608043002a06a433c83af09b6019c33a866b00ca041433882bf0cd1010e14d83df0086041436181a9082a0ae403583750d2a022e048836b0d3101ae36181a9082a0de42fb40678576004c0b28481031e01ac12184f480cb019c1f6404380ca010c1a880650116010a033c41d00cd01ae15d839700d501d615e82b90d0626ec3124043835213c414d801105f218341b4826f00ea187c021866709620864027829b08c609bc14984b104ae035c27b404380ea06a4137829b06d213c4021846f016208d4116842d0cba09ac31b8457021f063423140b18352047c0fc829b0c3e0da408780b10c6e079400882f900920712058c1a904de11c454783a50d2e022414d82b9057a) (q (ReplayFast.packedGroup 6 0x1b6c033401189f213440dc82fd05f201d4009816f005e00c400a803d0092052c0088289008a056402580410a0a010a025c03109ae012c20686af0226195a022c049007a00540178075010e020c0a5803109ae0112008c049029600f400a802f0062135c03a8011010e020c022c0450822012e32d81130d79011601884d70c5a044c31b40118092004c0b7807503720bf417c81590082004421b8075002600bc00a8049009600c42818297008a101c0b781b900220704000810501661dfc047401180220be404e404980ee004c0b781b9009209340c54049810a085c044803d04e6004c03a802f0062145c14b851f02de06e400882f9038201241d4808a811301d400a840701120fac0434085802605bc0dc818a807b0054009816f00ea06e411f803d02ae062a01ec2fd057a021c0ad848b06b10056042802f0062004c0b7807503720bcc0088015042e084c126823f0a2e147c08383a9007a022e044827501ba03940884015802605bc0dc80150315022617982610075021600a8077802605bc0dc8a0a802b0bcc00a81590079005603a802f0062022c022808505fa0bcc20f814b002605bc0dc82f9002a2ad40ab8077008209344da8089038101de01882bd0572145c21a8076808b125c24c8516802b052c0b78ab502ae0714000808912aa250400a824d00890056223801481170bf403a82f3083e004c0b781b9048a022c54e80010f160222045c24505fa01d4179841f002605bc0dc82f91496079c044c0f100220be402480010b86243453d8940810b0fe417c801105fa01d4179841f01e2004c042849702ee01240b781b903820edc0e2408585fa01d4179841f01e200bc018801302de06e4008851709320a5c0bb810680ef022423c803109ae01dc33986770ca20f9c2c582ca80ef11e436480770d6e054c32e407788f200c426b849f03c6174c32c858d07cd012e0a5808702ae01142068088808b19d435e81e30cb5010e21b81c2805f01d435f802f03c20fe433c402f837201d435f82b9020a1a2419880a8802b000416a890c802701d40dc82fd05f2004c21d80150d7e193436381db085224c200ac2fd00ea0bcc0228083083e0be4009843b00ee06e40258099002a1b0435d864f00861aca00ac07500260be417e843b00ee0114041804b01320bcc20f801509ae06e4255802f010a1ad4356816d085602441ee832b0bc902160dc807505f20bf4009843b00ee011404182f3083e012c04c802f085224d412a891e805f19243238645084a00ba025c2fd05e6107c00a82f90876004402581b90a26022c04f86490c86191c32284250666021204fc2f90022012c0dc80af0d6a10ac04f408b85f20bf421d86c10d52022c32740458026005403a83f90a2d010e213802f881a24d2009c02f051a010c0608503076a1334265829300260bec14c80c305f2004402580750372026405880450c7a1924326864b0c2618ec09182550471011615c856f00ee004c17d80c305660eec18080c9008a1f9c3f687e10f72101416d80f3070629c421384410d7219cc35b82390cc9032603b861d0c36109c49840b181320be4008804b10de247c3f1891901ea02c430940c1805e0a3403a81b9020a026448d80b381661a8c197868481670cc41998680805f0fe401740b1836606bc3f1409f85e602c448f880500a2011404f88c0816302c43f68057055a1f42058c2f300aa014c02288a7013f027c30e40af85f2004402581b905e6076c045869f084e247c3f68053008a229c30c809f825a00ea045c1db0666247c0d987e280ef0af415c83f6805f0be4008804b00ea06e415c809907c6027c017808b0fa2226c0228615015e228403b83530cd902be33a83a9113a0ccc337408b83720ae4059808b020a19a2017c09f00ea02641f181b905f2004402582b9018200bc058808b8116014c057402f8182049c17c801100960bf401787e3008210e40d9891e805f0be4008804b05fa014c02084390fda03240178685084e1a0a064c5f3084e17c2060c2f90022012c17e82bd05721f440d988a7137610e2059c89b01631f840298910813f01d404c83e305f2004402581b9057218f4058889b024604a404f86130752190a058c0750c9202640dc81050c7e0cc4057c2dd120d027e09381230bd22a7c309409988ee07640ed867480eb041403a868901321a641b6836b06c217dc36183e10d29026600880fb006501de15d82b901320d7203ac2b905c60fe403b84c1006206e40088075092e146401982b90eea1e4c3cb878705b6015c04f81310ea501d603b83f9037201d415c833a80eb02ec15e82b9137605e400880750cd202bc0198177013d02be26082fd05f210f431f81d90729027e26082bb00220be402483fd0c2e1c1c33f83a112da24a402a880e812310ac0df407780620ae403b85110a2a142436286a905c60ddc345407780ee0ae40bc809108d20b8c0dc801105721a2c01980fb01721a6c16489050fde015449b409185720b8c0e580310a0e140415e82b9137606e400880330122027c35b83770d3d027e04f867706ee19ba054c0b9120d027e15c891303b2190c07d809f0c81024615c86870d020dc433e809106cd01de05d81b900220be4025816f020a01dc17c80110092012c15c868b00660b940bb409f865e0b244ab409d8402071204bc90707ca2472045c7df05b6) (ReplayFast.packedGroup 6 0x12d400588ea802b098c13482070dce02cc0ec81df07ca1b84369802111d605bc4de80cb013e2192009c0b10781001e0c080090896039c0708039032a087c00384b5100201944754007814e0c2422584d70026001c4758865002a0cfc1c081a70155001e1f2810305ce0b642df89ef0b3e001c03d403584da0204243805e80430c24418801b07ca02d2009c0e30aea017403e83bf07a6282425f870c8013039c0098009140e00d449980450ff6203417083c300421edc4fd81430b02167c3e285ad0b2a07cc06a8815007211340ca806b07ca087c3ee4021940e039c40683c305c20ad43938725135e15d407082f505ee0c3c3e28039102a0e042268043102e0164175831100e21ffc3ee80250376168c046802080b30e041e182e106020ad452d4045806a030449940358ebe0114073800901420f440098a0700b201fc3ef80350fc901fe1a5808700fe1fcc04a87ae810f1134408407f8696025c4044059808a039c00480a107a2004c503839d00fe0b8c06180870696042402c80770fde1fcc3dd87af089a0c4405e405980b202744d886f8808b030448580e701820324491803581ce0024050803d006a0b641a583d10026024c022832910ea022441e409d889a260a01ac0250646027406d83d114de00cc01a80ad014a05c40c58a930546133423e40c98026039c00480a107a20d2c17180c900aa00f437c83330de9032602a891280b31efc02c87b281870b7c3fe4059855a0162060c055002502f61e183410702032c1c840979362024a04ac34101270f0c37e40138012004c499875f07a2039c48b80a1106e087c07282ad11ae241c04a813d012e21bc077809280271d7c00480bd01ce25ac4bc830b128a030442983450032087c00988f48183281c4038979014e087c47a81ad02c22a8c0bc8a2c817b00241e880e7043e0394156803b00c60bfc05e8967127a23ac42483430036004a05ec0e7069602f205fc0cb10f102f605883eb016624fc05bc10d12e502ce38081e10dc901fe06a8175070a03f403f84bc81630d0419f884281430f441568062812b03f406b813c80ff02540504063814e018a004c75f001224bc0048067067202c4004807f01ce087c491809112160dfc1828313056a043419f8403075901fe48380e7122e0c2c1bf82b500021f8c190833f043e235c13882c680cf0004485406381c60502015c02b0ef9002655c800880270f9405b400b8806004a004c00900162542026c05705a5002e005800900630154033400b92e600260188949006202cc22680b10772002402b805500161f2c11483d505b21a840264009843e02cc02a803101620dfc2268109062601fc03189ff045206ac16c81550b261524004406387d61f6c031407f889a01fc49d40638d5628c2018c0b30002018c0188057066d00c610f8063000202cc22680b1062601543ec83bd05c229240184063816602c4226806280f301e416b40b3927e25940598001067102ce058821f0612000405987d700360f9419f80b784160b1a059c32106fe10241f2801b06120ad4059407f856e0dfc18982df04490136201804c801306645158009144901e64ca807900fd02ce20181d70ac901e61f88078816324a44b68055101e00044a640af80360072054c445063e10140d7817d0985023e0db808f015213f427587128153023c0db86f109c61bba04fc0d7017d011612a892e80630c04018401d85c20072002c0450009010e220819c8043061c0108042813b127413b4099805227e2048c2e1121502361928091099e0232048c299052a10ea047c1b70e1e1c2c27286e8811b0c9421b82cf0765022e1e68932805b00b44d3404b85c2012a034c345003201a2044c3c30285021e48580010fd1021602387d881070cfc3f240778fee281c4a740758b7a02aa037c41905da0c141e1833f00dd01ce000895480cf0004408405b8342037401c40498fee011c48640118022065a022c0111465010e008805a802f004400b4041860a040200ec33f049e29da005c0410016068c45b8305003a0c5c45482b5034200fc09580391166209406e885f0702100c03982ef065e26ac0664041803a002c0d0803901ba217c06281a3007e011409582b7062e010c02088ab10460e0420185630b42088a020c2b7062e0b6c46380411051010e45788c910560f0c0334041880601ca00ec00b00921f3401f87cb05b61f3c0d0812b00721eac06280dd003201d442f400b8016012444d80550f99002e024804300ee2ae4021805511320b6c00e8311056e0cdc005882113f615e42c182cd07e627ec2c085230032100c039885f01ba00e401d8195034a0bc417b888907ca17644f682c501b2229a005c2db06020c4415b895d01d2222401c801b0a9606542c085790a46100c00581450ac60c6442f8191008209441ad407780aa0c74452404395721f2c18e87d30f920cdc22682db06220adc20180710f8e06944ae8043007101d61c0804a80cb06b4032406785b6050a024c0470092101c00088ac80930c74024404b867e0f0c0344049830222ba021c0dd00861eaa022c303060a2322021c07310bd002e1848403028a153c2c085790a46158c05b800a80830df41c0887300ba009c05e8227022a023412f8078807b00f44848343107100f619f8341106900c61708334805f03a43d94015879a0f144754013858e))) (q (q (ReplayFast.packedGroup 5 0x14033800512160c740738009000e001421f82e1043e29a40ca800b007a0034180810d0afa0b02006c7eb124a237418b80ae8013246c002c0e70026252410f831d00260024002800708aa0034503801f000e02ec21f832d0052280452380ff08620054010822105c60b5c4ca8357002e11ac0a440218f0600ac397873706260b7c05e4015800e291c2188029065a281c00f80e10b36278c0c582e3041201e2009c15100130c7400980090fe9004e10f80050012001c21f800b1022005440487db05c2100c03885e30f59002602a800580260034002821f0ebe03945348181128200ec4c88195127a21e442188e1028a0bc40d58a2509921534077813e800b003400389af014e060c07089e305e206044c8800908aa13243c081bd004200140fd8a0b010209d436c828e80270c74009893e804314342874013843e001c22a800b00260d2c01080230812039401d82ff005a009c4b3402d860e25cc013c2d900360b0c2c0810d03ad008e012802c80430fac05c82e3016e1bda005c00708aa00244d780a701c20bc417a82f70072002c15680a10276018c4e3850700420b8c01281bb03fa28bc0c54021806600dc011818a80130c7422d4007863a0084497821f0012008407380270a56001c224810911aa00c42c980e514d2065420184190b7626b44f681ab13221f7c18b8091008100c600480070042009c073852b089204242de8a69032a071a013c21f0302001c00484490042039c01387d50fca006c1e484b501060b8400e82e9078d009e010800701ce0424004831714d2065417084d70116112419a85930a6216f42bd854f11b212d403740218012001c01080e7004e252c1e4878b01e2113c08484d700aa1fdc03b800d003e281c1bf887b07a61a84072803b0d9a0bc406580a9032621140398099054e018a013c0210062001a010c21f000e002422780e709ae009c02a8021004a11b452f8327077e0f4c1f581930e120394534839f006a0dea010c027089e039c08484d70042007c50383bf07a60394534803b05e2064c2648a1d0e0a00d438684b512720d4c4a3403589ae05fc13484af011d008622780e70fe61fbc1e484b506220b7c0104027889e039c0c08055002a0b8440484b502061022010c33500ea164a00ac19514d1001e48d800712e5002e069825f004d001e073800909ae112c003893d096a0f14005834b108602c438186fd01ca29a413183d30d960f3c05f400b81ce001c49e830b00120f1425a844b09ae029c0708039043e00d4470870d01560f4c2dd8a07135a1fc40d689ec800f002422580e709ae0604003834b0026087c0728a6900761b2c17a80150e06) (ReplayFast.packedGroup 4 0x240c08001001a014c3f5400d801600240c08001001a014c09587b4801b00340048181000200441e5814300a6016c3e04011801206040008053007e202a006c2e10011002e00580090002003401f805b043e25744f9885f119220ac06283810032012a006c00b001200040068333066200fc02d812b0b52232442f8143105500360058009030200042d487d3112a0c5c01f801b003a2322005c001000a2292004c001001207340028a7a801300040248a79000216a448640018012002c00080050671002e004800b00ae242a005c0051159002655c8009001600342d4812b001e0b644f980c5033e061402380110026014c3d940138796011c18289fb00d2031c029859f05d212d42ca8335087e07d415588128023003c17180250b96026c16c89f3018a01b44148019002227ea006c5a90256231c02d80470019004602d857f10be0fec507400f833e06141208037001e04ac008400d80a61ef405187b080170fac004810d008e2ae42d4800b034200e4204801b002600340308053005d00361e58039018a0d2c170833f054a003420886dc802700e4074834b00da066c36e400d803a0ba4025400b834200e407482e10016153c2bf83fb118e011c02d80530f62013c3de400b810a014c44740098b52011c3fa80531159001e2d480058ebe)) (q (ReplayFast.packedGroup 2 0x4a000c00b000e003418e8051001200fc0048005002604ac00182d9001e102402d80008007000c02d801080030054008800113d2117c02740018002213200ac00112e5004e000893e8023000443e400d800222f2005c00110050026000891a800b2594000c31d000200240c0800b039a0014026400b8016) (ReplayFast.packedGroup 0 0x831d0302)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14797 : (runProg 6 (evenMask 217) (s14797,get4 s14797 0) p14797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h52 h68 h70 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s14797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7146 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 (R u91 Z1296 91) 121),(R u37 Z2703 37),Z4144⟩,⟨⟨(R Z511 u66 66),Z7385,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u27 Z1565 27),(R u121 Z2975 121),Z4564⟩,⟨⟨Z758,(R (R Z7562 u52 52) u116 116),Z758,Z758⟩,(R u37 Z1906 37),Z3295,Z5803⟩,⟨⟨(R u68 Z1021 68),Z7836,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u37 Z2285 37),Z3639,(R (R Z6540 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7190,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1389 91),Z2803,Z4248⟩,⟨⟨Z592,Z7429,Z592,Z592⟩,(R Z1629 u30 30),(R (R Z3099 u108 108) u116 116),Z4659⟩,⟨⟨Z783,Z7673,Z783,Z783⟩,(R u37 Z1973 37),Z3317,(R (R Z6154 u52 52) u116 116)⟩,⟨(R u94 (R u70 Z1135 70) 94),Z2401,Z3742,Z6662⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z7236,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,(R u91 Z1423 91),Z2862,Z4392⟩,⟨⟨(R Z669 u69 69),(R Z7466 u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1733,Z3211,Z4720⟩,⟨⟨(R Z829 u72 72),(R (R Z7745 u98 98) u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u44 Z2130 44),Z3496,Z6282⟩,⟨(R Z1195 u85 85),Z2444,Z3814,Z7065⟩⟩,⟨⟨⟨Z459,Z7304,Z459,Z459⟩,(R u94 Z1534 94),(R u121 Z2933 121),Z4472⟩,⟨⟨(R u70 Z708 70),(R (R Z7523 u98 98) u104 104),(R u70 Z708 70),(R u70 Z708 70)⟩,(R u44 Z1829 44),Z3269,Z5555⟩,⟨⟨(R Z933 u66 66),(R (R Z7792 u52 52) u116 116),(R Z933 u66 66),(R Z933 u66 66)⟩,(R u44 Z2225 44),Z3575,(R (R Z6388 u52 52) u116 116)⟩,⟨(R u8 Z1221 8),(R u121 Z2529 121),Z3880,Z7109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7159 u52 52) u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u94 Z1345 94),Z2754,Z4172⟩,⟨⟨(R u27 Z531 27),Z7399,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1584 91),(R u121 Z2980 121),Z4584⟩,⟨⟨Z765,(R Z7646 u98 98),Z765,Z765⟩,(R u37 Z1911 37),Z3299,Z5839⟩,⟨⟨(R u68 Z1032 68),(R (R Z7844 u52 52) u116 116),(R u68 Z1032 68),(R u68 Z1032 68)⟩,Z2329,Z3665,(R Z6558 u98 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7198 u52 52) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1393 91),Z2815,Z4308⟩,⟨⟨Z603,(R Z7444 u98 98),Z603,Z603⟩,(R u94 Z1646 94),(R (R Z3103 u108 108) u116 116),Z4672⟩,⟨⟨(R u8 Z797 8),(R (R Z7678 u52 52) u116 116),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u101 Z1998 101),Z3412,Z6174⟩,⟨(R u94 (R u70 Z1141 70) 94),Z2418,Z3749,Z6704⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R Z7266 u104 104),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u91 Z1427 91),Z2873,Z4408⟩,⟨⟨Z675,Z7476,Z675,Z675⟩,Z1773,Z3245,Z4988⟩,⟨⟨(R Z878 u85 85),(R (R (R Z7755 u52 52) u98 98) u116 116),(R Z878 u85 85),(R Z878 u85 85)⟩,(R (R Z2164 u98 98) u108 108),Z3519,(R Z6310 u98 98)⟩,⟨Z1199,Z2449,Z3823,Z7070⟩⟩,⟨⟨⟨Z478,Z7315,Z478,Z478⟩,(R u94 Z1541 94),(R u121 Z2941 121),Z4516⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R (R Z7535 u52 52) u116 116),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,(R u37 Z1879 37),Z3273,Z5734⟩,⟨⟨(R u27 Z941 27),(R Z7806 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2229 44),Z3589,(R Z6462 u104 104)⟩,⟨Z1234,(R (R Z2588 u98 98) u116 116),Z4068,(R (R Z7114 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7167 u52 52) u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1377 27),Z2768,Z4188⟩,⟨⟨(R u91 Z548 91),Z7406,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1591 91),(R u57 (R u27 Z3012 27) 57),Z4608⟩,⟨⟨Z773,(R Z7652 u104 104),Z773,Z773⟩,(R u37 Z1959 37),Z3308,Z5851⟩,⟨(R u21 (R Z1067 u5 5) 21),Z2351,Z3689,(R (R Z6586 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),(R Z7207 u104 104),(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,(R u27 Z1397 27),Z2839,Z4344⟩,⟨⟨Z618,(R Z7452 u98 98),Z618,Z618⟩,Z1657,(R u121 Z3144 121),Z4688⟩,⟨⟨Z810,(R (R Z7683 u52 52) u116 116),Z810,Z810⟩,(R u8 Z2030 8),Z3446,Z6222⟩,⟨Z1154,Z2432,Z3776,Z7047⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z7270 u104 104),(R u8 Z361 8),(R u8 Z361 8)⟩,Z1447,Z2889,Z4428⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R (R Z7483 u52 52) u116 116),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,Z1813,Z3259,Z5383⟩,⟨⟨Z906,(R (R (R Z7763 u52 52) u98 98) u116 116),Z906,Z906⟩,(R (R Z2169 u98 98) u108 108),Z3525,(R (R Z6334 u52 52) u116 116)⟩,⟨(R u8 Z1204 8),Z2471,Z3861,(R (R Z7078 u52 52) u116 116)⟩⟩,⟨⟨⟨Z497,Z7337,Z497,Z497⟩,(R u94 Z1547 94),(R u121 Z2945 121),Z4532⟩,⟨⟨Z726,(R Z7543 u104 104),Z726,Z726⟩,(R u101 Z1889 101),Z3277,Z5749⟩,⟨⟨(R u91 Z971 91),(R Z7811 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2235 44),Z3615,Z6476⟩,⟨Z1245,(R (R Z2593 u98 98) u116 116),Z4104,(R (R Z7129 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7176,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1384 91),Z2777,Z4228⟩,⟨⟨(R u91 Z557 91),(R Z7424 u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1598 91),(R u121 (R u91 Z3038 91) 121),Z4644⟩,⟨⟨Z777,(R Z7662 u104 104),Z777,Z777⟩,(R u37 Z1969 37),Z3313,Z6122⟩,⟨(R u21 Z1099 21),Z2379,Z3694,(R Z6618 u104 104)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z7232,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,(R u27 Z1401 27),Z2855,Z4364⟩,⟨⟨(R Z640 u5 5),Z7459,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),(R Z3183 u30 30),Z4704⟩,⟨⟨Z822,(R Z7735 u98 98),Z822,Z822⟩,(R u121 Z2100 121),Z3463,Z6270⟩,⟨Z1182,Z2437,Z3792,Z7056⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7287 u52 52) u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u94 Z1527 94),(R (R Z2910 u104 104) u116 116),Z4452⟩,⟨⟨(R u70 Z702 70),Z7506,(R u70 Z702 70),(R u70 Z702 70)⟩,Z1818,Z3265,Z5394⟩,⟨⟨Z922,(R Z7773 u104 104),Z922,Z922⟩,(R Z2220 u108 108),Z3566,Z6354⟩,⟨(R u8 Z1209 8),(R (R Z2486 u104 104) u108 108),Z3868,Z7089⟩⟩,⟨⟨⟨(R Z506 u66 66),(R (R Z7354 u98 98) u104 104),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u27 Z1554 27),(R u57 Z2951 57),Z4548⟩,⟨⟨Z749,Z7554,Z749,Z749⟩,(R u101 Z1894 101),Z3281,Z5757⟩,⟨⟨Z989,(R Z7816 u104 104),Z989,Z989⟩,(R u44 Z2243 44),Z3632,Z6484⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2639,Z4124,(R Z7135 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1329 u30 30),(R u37 (R u21 Z2710 21) 37),Z4148⟩,⟨⟨Z512,(R (R Z7388 u52 52) u116 116),Z512,Z512⟩,(R u27 Z1566 27),(R u121 Z2976 121),Z4572⟩,⟨⟨Z759,Z7564,Z759,Z759⟩,(R u37 Z1907 37),Z3296,Z5812⟩,⟨⟨Z1026,(R (R Z7837 u52 52) u116 116),Z1026,Z1026⟩,(R u37 Z2291 37),Z3642,(R Z6552 u98 98)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7192 u98 98),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u91 Z1390 91),Z2806,Z4272⟩,⟨⟨(R u68 Z593 68),(R (R Z7430 u52 52) u116 116),(R u68 Z593 68),(R u68 Z593 68)⟩,Z1642,(R Z3100 u116 116),Z4660⟩,⟨⟨(R u8 Z785 8),(R (R Z7674 u52 52) u116 116),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u101 Z1995 101),Z3326,Z6158⟩,⟨(R u70 Z1137 70),Z2404,Z3743,(R (R Z6674 u52 52) u116 116)⟩⟩,⟨⟨⟨Z300,(R (R Z7249 u98 98) u104 104),Z300,Z300⟩,(R u91 Z1424 91),Z2863,Z4396⟩,⟨⟨(R Z670 u69 69),(R Z7467 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1734,Z3219,Z4724⟩,⟨⟨Z830,(R (R Z7746 u98 98) u104 104),Z830,Z830⟩,(R u44 Z2132 44),Z3512,Z6294⟩,⟨(R Z1196 u85 85),(R u44 Z2446 44),Z3816,Z7066⟩⟩,⟨⟨⟨Z471,Z7305,Z471,Z471⟩,(R u94 Z1535 94),(R u121 Z2934 121),Z4488⟩,⟨⟨(R u94 Z709 94),(R Z7525 u98 98),(R u94 Z709 94),(R u94 Z709 94)⟩,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z3270,Z5618⟩,⟨⟨(R Z934 u66 66),(R Z7803 u104 104),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u44 Z2226 44),Z3577,(R Z6454 u98 98)⟩,⟨Z1228,Z2541,Z3881,(R Z7110 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z7160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u94 Z1350 94),Z2758,Z4176⟩,⟨⟨(R u91 Z541 91),Z7402,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1585 91),(R u121 Z2981 121),Z4588⟩,⟨⟨Z768,(R (R (R Z7648 u52 52) u98 98) u116 116),Z768,Z768⟩,(R u37 Z1913 37),Z3303,Z5847⟩,⟨⟨(R Z1037 u116 116),Z7846,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2345,Z3666,(R Z6560 u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7199,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1394,Z2824,Z4312⟩,⟨⟨(R u68 Z605 68),(R Z7447 u98 98),(R u68 Z605 68),(R u68 Z605 68)⟩,(R u94 Z1647 94),(R u57 Z3106 57),Z4679⟩,⟨⟨Z804,Z7679,Z804,Z804⟩,(R u101 Z1999 101),Z3417,Z6178⟩,⟨Z1148,Z2427,Z3750,Z7038⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z7267 u104 104),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u91 Z1428 91),Z2874,Z4412⟩,⟨⟨Z678,Z7477,Z678,Z678⟩,Z1787,Z3246,Z5161⟩,⟨⟨Z883,(R Z7756 u98 98),Z883,Z883⟩,(R (R Z2165 u98 98) u108 108),Z3521,Z6314⟩,⟨(R Z1200 u85 85),Z2450,Z3830,(R Z7072 u98 98)⟩⟩,⟨⟨⟨Z481,(R (R Z7316 u52 52) u116 116),Z481,Z481⟩,(R u94 Z1543 94),(R u121 Z2942 121),Z4520⟩,⟨⟨(R u70 Z715 70),(R Z7540 u104 104),(R u70 Z715 70),(R u70 Z715 70)⟩,(R u37 Z1880 37),Z3274,Z5735⟩,⟨⟨(R u27 Z945 27),(R Z7807 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2231 44),Z3593,(R Z6464 u104 104)⟩,⟨Z1236,(R (R Z2590 u98 98) u116 116),Z4072,Z7115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7169 u52 52) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1379 91),Z2771,Z4200⟩,⟨⟨(R u91 Z550 91),(R (R Z7407 u52 52) u116 116),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1592 91),(R u57 (R u27 Z3014 27) 57),Z4612⟩,⟨⟨Z774,(R (R Z7656 u52 52) u116 116),Z774,Z774⟩,(R u37 Z1960 37),Z3309,Z5870⟩,⟨(R u21 (R Z1068 u5 5) 21),Z2354,Z3690,(R (R Z6588 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R Z7211 u52 52) u116 116),(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,(R u27 Z1398 27),Z2841,Z4348⟩,⟨⟨Z621,Z7455,Z621,Z621⟩,Z1659,Z3158,Z4692⟩,⟨⟨Z813,(R (R Z7684 u52 52) u116 116),Z813,Z813⟩,(R u8 Z2031 8),Z3449,Z6234⟩,⟨(R u21 Z1164 21),Z2434,Z3780,(R (R Z7049 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z7271 u104 104),(R u8 Z362 8),(R u8 Z362 8)⟩,(R Z1470 u30 30),Z2894,Z4436⟩,⟨⟨Z698,(R (R Z7484 u52 52) u116 116),Z698,Z698⟩,Z1814,Z3260,Z5386⟩,⟨⟨Z910,(R (R (R Z7764 u52 52) u98 98) u116 116),Z910,Z910⟩,(R u44 Z2175 44),Z3539,(R (R Z6336 u52 52) u116 116)⟩,⟨Z1206,(R (R Z2482 u104 104) u108 108),Z3862,Z7079⟩⟩,⟨⟨⟨Z498,Z7338,Z498,Z498⟩,(R u94 Z1548 94),(R u57 Z2947 57),Z4536⟩,⟨⟨Z728,(R Z7544 u104 104),Z728,Z728⟩,(R u101 Z1890 101),Z3278,Z5751⟩,⟨⟨(R u91 Z973 91),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2236 44),Z3616,(R (R Z6478 u52 52) u116 116)⟩,⟨(R Z1250 u72 72),Z2594,Z4108,(R Z7131 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7182,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1385 91),Z2779,Z4236⟩,⟨⟨Z565,Z7425,Z565,Z565⟩,Z1606,(R u121 (R u91 Z3040 91) 121),Z4648⟩,⟨⟨Z778,(R (R (R Z7663 u52 52) u104 104) u116 116),Z778,Z778⟩,(R u37 Z1970 37),Z3314,(R Z6130 u98 98)⟩,⟨(R u21 Z1102 21),Z2380,Z3696,(R Z6620 u104 104)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z7233,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,(R u27 Z1404 27),Z2856,Z4376⟩,⟨⟨Z647,(R Z7462 u104 104),Z647,Z647⟩,(R u101 (R u65 Z1703 65) 101),(R u94 Z3188 94),Z4708⟩,⟨⟨(R Z824 u72 72),(R (R (R Z7737 u52 52) u98 98) u116 116),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u121 Z2106 121),Z3465,Z6272⟩,⟨Z1184,Z2439,Z3810,(R Z7058 u98 98)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z7290,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 Z1528 94),(R (R Z2911 u104 104) u116 116),Z4456⟩,⟨⟨(R u94 Z703 94),(R (R Z7508 u52 52) u116 116),(R u94 Z703 94),(R u94 Z703 94)⟩,Z1819,Z3266,Z5400⟩,⟨⟨Z924,(R Z7774 u104 104),Z924,Z924⟩,(R Z2221 u108 108),Z3568,Z6356⟩,⟨(R u8 Z1211 8),(R (R Z2487 u104 104) u108 108),Z3873,(R (R Z7091 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z507 u66 66),(R Z7359 u98 98),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u27 Z1558 27),(R u57 Z2953 57),Z4552⟩,⟨⟨Z752,(R (R Z7557 u52 52) u116 116),Z752,Z752⟩,(R u101 Z1898 101),Z3282,Z5775⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R Z7833 u52 52) u116 116),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u44 Z2245 44),Z3633,Z6488⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z2642 u116 116),Z4128,(R Z7136 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7150 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1330 u30 30),(R u37 (R u21 Z2716 21) 37),Z4164⟩,⟨⟨(R u27 Z518 27),Z7389,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1570 27),(R u121 Z2977 121),Z4576⟩,⟨⟨Z761,(R Z7643 u98 98),Z761,Z761⟩,(R u37 Z1908 37),Z3297,Z5819⟩,⟨⟨(R u68 Z1027 68),Z7840,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u101 Z2317 101),Z3661,(R (R (R Z6554 u52 52) u98 98) u116 116)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7193,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u91 Z1391 91),Z2811,Z4276⟩,⟨⟨(R u68 Z596 68),Z7431,(R u68 Z596 68),(R u68 Z596 68)⟩,(R u94 Z1643 94),(R Z3101 u108 108),Z4664⟩,⟨⟨Z789,Z7675,Z789,Z789⟩,(R u101 Z1996 101),Z3337,Z6166⟩,⟨(R u94 (R u70 Z1138 70) 94),Z2414,Z3745,(R (R Z6692 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z7254 u98 98),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u91 Z1425 91),Z2868,Z4400⟩,⟨⟨Z671,Z7474,Z671,Z671⟩,Z1735,Z3233,Z4728⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7747 u98 98) u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2135,Z3515,Z6302⟩,⟨(R Z1197 u85 85),(R u44 Z2447 44),Z3817,Z7067⟩⟩,⟨⟨⟨Z472,(R Z7312 u104 104),Z472,Z472⟩,(R u94 Z1537 94),(R u121 Z2939 121),Z4496⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R (R (R Z7527 u52 52) u98 98) u116 116),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,(R u37 Z1875 37),Z3271,Z5719⟩,⟨⟨(R Z935 u66 66),(R (R (R Z7804 u52 52) u104 104) u116 116),(R Z935 u66 66),(R Z935 u66 66)⟩,(R u44 Z2227 44),Z3578,Z6458⟩,⟨Z1231,Z2560,Z3883,Z7112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7162,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1351 94),Z2764,Z4180⟩,⟨⟨(R u91 Z544 91),(R Z7403 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1586 91),(R u121 Z2982 121),Z4596⟩,⟨⟨Z770,(R Z7649 u98 98),Z770,Z770⟩,(R u101 (R u70 Z1940 70) 101),Z3304,Z5848⟩,⟨⟨(R u21 Z1044 21),(R (R Z7849 u52 52) u116 116),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2348,Z3668,(R Z6570 u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7200,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1395 27),Z2830,Z4320⟩,⟨⟨(R u68 Z608 68),(R (R (R Z7449 u52 52) u98 98) u116 116),(R u68 Z608 68),(R u68 Z608 68)⟩,(R u94 Z1648 94),(R u57 Z3112 57),Z4680⟩,⟨⟨Z806,Z7680,Z806,Z806⟩,(R u101 Z2000 101),Z3437,Z6188⟩,⟨(R u21 Z1151 21),Z2429,Z3756,Z7039⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R (R (R Z7268 u52 52) u104 104) u116 116),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u91 Z1429 91),Z2875,Z4416⟩,⟨⟨Z684,(R (R Z7479 u52 52) u116 116),Z684,Z684⟩,Z1788,Z3247,Z5174⟩,⟨⟨Z894,(R (R (R Z7759 u52 52) u98 98) u116 116),Z894,Z894⟩,(R (R Z2167 u98 98) u108 108),Z3522,Z6316⟩,⟨Z1201,(R u44 Z2452 44),Z3854,Z7073⟩⟩,⟨⟨⟨Z486,Z7317,Z486,Z486⟩,(R u94 Z1544 94),(R u121 Z2943 121),Z4524⟩,⟨⟨(R u94 (R u70 Z717 70) 94),(R Z7541 u104 104),(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,(R u37 Z1885 37),Z3275,Z5737⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2232 44),Z3595,Z6470⟩,⟨Z1240,(R (R Z2591 u98 98) u116 116),Z4080,Z7116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7171,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1380 91),Z2775,Z4212⟩,⟨⟨(R u91 Z554 91),Z7408,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1596 91),(R u57 (R u27 Z3015 27) 57),Z4616⟩,⟨⟨Z775,Z7658,Z775,Z775⟩,(R u37 Z1961 37),Z3310,Z6110⟩,⟨Z1095,Z2355,Z3691,(R (R (R Z6614 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R Z7228 u98 98),(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,(R u27 Z1399 27),Z2850,Z4356⟩,⟨⟨Z628,(R (R Z7457 u52 52) u116 116),Z628,Z628⟩,(R u37 (R u1 Z1666 1) 37),Z3172,Z4696⟩,⟨⟨Z816,Z7685,Z816,Z816⟩,Z2032,Z3456,Z6248⟩,⟨Z1173,Z2435,Z3787,Z7050⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z7279 u52 52) u116 116),(R u8 Z363 8),(R u8 Z363 8)⟩,(R u94 Z1483 94),(R (R Z2908 u104 104) u116 116),Z4444⟩,⟨⟨(R u70 Z699 70),(R Z7502 u98 98),(R u70 Z699 70),(R u70 Z699 70)⟩,Z1815,Z3262,Z5387⟩,⟨⟨Z911,(R Z7766 u98 98),Z911,Z911⟩,(R Z2217 u108 108),Z3563,Z6338⟩,⟨(R u8 Z1207 8),(R (R Z2483 u104 104) u108 108),Z3864,Z7083⟩⟩,⟨⟨⟨Z501,(R (R Z7339 u52 52) u116 116),Z501,Z501⟩,(R u94 Z1549 94),(R u57 Z2948 57),Z4540⟩,⟨⟨Z739,(R Z7545 u104 104),Z739,Z739⟩,(R u101 Z1891 101),Z3279,Z5754⟩,⟨⟨(R u91 Z977 91),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2237 44),Z3619,(R (R Z6480 u52 52) u116 116)⟩,⟨(R Z1253 u72 72),(R Z2616 u52 52),Z4112,(R (R (R Z7133 u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z7183,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1387 91),Z2792,Z4240⟩,⟨⟨(R u44 Z578 44),(R Z7426 u104 104),(R u44 Z578 44),(R u44 Z578 44)⟩,Z1626,(R u121 (R u91 Z3041 91) 121),Z4652⟩,⟨⟨(R u8 Z779 8),(R Z7664 u104 104),(R u8 Z779 8),(R u8 Z779 8)⟩,(R u37 Z1971 37),Z3315,Z6134⟩,⟨Z1108,Z2382,Z3725,(R (R Z6658 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R Z7234 u52 52) u116 116),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,(R u91 Z1421 91),Z2858,Z4380⟩,⟨⟨(R Z666 u69 69),(R (R (R Z7464 u52 52) u104 104) u116 116),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),(R u94 Z3197 94),Z4712⟩,⟨⟨(R Z827 u72 72),(R (R Z7742 u98 98) u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,Z2117,Z3491,Z6274⟩,⟨Z1193,(R u44 Z2440 44),Z3811,Z7062⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7293,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1529 94),(R u121 Z2931 121),Z4460⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z7509,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,(R u44 Z1820 44),Z3267,Z5475⟩,⟨⟨(R Z930 u66 66),(R (R Z7787 u52 52) u116 116),(R Z930 u66 66),(R Z930 u66 66)⟩,Z2222,Z3569,(R Z6370 u104 104)⟩,⟨Z1212,(R u57 Z2490 57),Z3875,Z7094⟩⟩,⟨⟨⟨(R Z509 u66 66),(R (R (R Z7373 u52 52) u104 104) u116 116),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u27 Z1559 27),(R u121 Z2973 121),Z4556⟩,⟨⟨Z754,Z7558,Z754,Z754⟩,(R u101 Z1899 101),Z3283,Z5798⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z7834,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,Z2276,Z3635,(R Z6536 u98 98)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2644 u116 116),Z4132,(R (R Z7141 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7151 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u94 Z1344 94),Z2753,Z4168⟩,⟨⟨(R u27 Z522 27),(R (R Z7392 u52 52) u116 116),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1571 27),(R u121 Z2978 121),Z4580⟩,⟨⟨Z764,(R (R Z7644 u98 98) u104 104),Z764,Z764⟩,(R u37 Z1910 37),Z3298,Z5829⟩,⟨⟨(R u68 Z1029 68),(R (R Z7843 u52 52) u116 116),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u101 Z2322 101),Z3663,(R (R (R Z6556 u52 52) u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7196,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1392 91),Z2813,Z4304⟩,⟨⟨(R u68 Z602 68),Z7432,(R u68 Z602 68),(R u68 Z602 68)⟩,(R u94 Z1644 94),(R (R Z3102 u108 108) u116 116),Z4668⟩,⟨⟨(R u8 Z794 8),Z7676,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u101 Z1997 101),Z3341,Z6168⟩,⟨(R u70 Z1140 70),Z2415,Z3746,Z6702⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z7262,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u91 Z1426 91),Z2869,Z4404⟩,⟨⟨Z672,(R (R Z7475 u52 52) u116 116),Z672,Z672⟩,Z1737,Z3237,Z4732⟩,⟨⟨(R u65 Z859 65),(R Z7754 u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2162,Z3517,Z6304⟩,⟨(R Z1198 u85 85),(R u44 Z2448 44),Z3820,Z7068⟩⟩,⟨⟨⟨Z475,Z7314,Z475,Z475⟩,(R u94 Z1540 94),(R u121 Z2940 121),Z4504⟩,⟨⟨(R u70 Z712 70),(R Z7531 u104 104),(R u70 Z712 70),(R u70 Z712 70)⟩,(R u37 Z1876 37),Z3272,Z5721⟩,⟨⟨Z936,(R Z7805 u104 104),Z936,Z936⟩,(R u44 Z2228 44),Z3579,Z6460⟩,⟨Z1232,(R Z2563 u52 52),Z4052,Z7113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7163 u52 52) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 Z1352 94),Z2766,Z4184⟩,⟨⟨(R u91 Z546 91),Z7405,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1590 91),(R u57 (R u27 Z3003 27) 57),Z4600⟩,⟨⟨Z772,(R Z7650 u98 98),Z772,Z772⟩,(R u101 (R u70 Z1941 70) 101),Z3305,Z5849⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7850 u52 52) u116 116),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2350,Z3670,(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z7205 u98 98),(R u68 Z187 68),(R u68 Z187 68)⟩,(R u27 Z1396 27),Z2837,Z4328⟩,⟨⟨(R Z614 u108 108),(R Z7450 u98 98),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1651,(R u121 Z3132 121),Z4684⟩,⟨⟨Z807,(R (R Z7682 u52 52) u116 116),Z807,Z807⟩,(R u8 Z2029 8),Z3441,(R Z6196 u98 98)⟩,⟨(R u21 Z1152 21),Z2430,Z3763,(R Z7043 u98 98)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z7269 u104 104),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1430 91),Z2879,Z4420⟩,⟨⟨(R Z694 u30 30),Z7481,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1799,Z3257,Z5382⟩,⟨⟨Z898,(R Z7760 u98 98),Z898,Z898⟩,(R Z2168 u98 98),Z3524,Z6326⟩,⟨Z1203,(R u44 Z2453 44),Z3859,Z7076⟩⟩,⟨⟨⟨Z488,(R Z7335 u104 104),Z488,Z488⟩,(R u94 Z1546 94),(R u121 Z2944 121),Z4528⟩,⟨⟨Z724,(R (R (R Z7542 u52 52) u104 104) u116 116),Z724,Z724⟩,(R u37 (R Z1888 u5 5) 37),Z3276,Z5747⟩,⟨⟨(R u91 Z967 91),(R Z7809 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2233 44),Z3613,Z6472⟩,⟨Z1242,(R Z2592 u98 98),Z4088,(R Z7128 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z7172,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u91 Z1381 91),Z2776,Z4216⟩,⟨⟨(R u91 Z555 91),Z7409,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1597 91),(R u121 (R u91 Z3029 91) 121),Z4640⟩,⟨⟨Z776,(R Z7661 u104 104),Z776,Z776⟩,(R u37 Z1962 37),Z3312,Z6114⟩,⟨(R u21 Z1096 21),Z2368,Z3692,(R (R (R Z6616 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R Z7230 u104 104),(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,(R u27 Z1400 27),Z2853,Z4360⟩,⟨⟨Z637,Z7458,Z637,Z637⟩,(R u37 (R u1 Z1672 1) 37),(R Z3180 u30 30),Z4700⟩,⟨⟨Z819,(R (R Z7733 u98 98) u104 104),Z819,Z819⟩,(R u121 Z2093 121),Z3460,(R Z6256 u98 98)⟩,⟨Z1180,(R u44 Z2436 44),Z3789,Z7052⟩⟩,⟨⟨⟨(R u8 Z373 8),Z7280,(R u8 Z373 8),(R u8 Z373 8)⟩,(R Z1499 u85 85),(R Z2909 u104 104),Z4448⟩,⟨⟨(R u94 Z700 94),(R Z7504 u104 104),(R u94 Z700 94),(R u94 Z700 94)⟩,Z1817,Z3264,Z5390⟩,⟨⟨Z920,(R (R (R Z7772 u52 52) u104 104) u116 116),Z920,Z920⟩,(R Z2219 u108 108),Z3564,Z6346⟩,⟨Z1208,(R Z2484 u108 108),Z3866,(R Z7087 u104 104)⟩⟩,⟨⟨⟨Z504,Z7341,Z504,Z504⟩,(R u94 Z1552 94),(R u57 Z2950 57),Z4544⟩,⟨⟨Z747,(R (R Z7553 u52 52) u116 116),Z747,Z747⟩,(R u101 Z1892 101),Z3280,Z5755⟩,⟨⟨(R u91 Z980 91),(R Z7815 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2240 44),Z3620,Z6482⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2632,Z4116,(R Z7134 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7188,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1388 91),Z2800,Z4244⟩,⟨⟨(R Z586 u4 4),Z7428,(R Z586 u4 4),(R Z586 u4 4)⟩,(R Z1627 u30 30),(R Z3074 u52 52),Z4656⟩,⟨⟨Z780,(R Z7665 u104 104),Z780,Z780⟩,(R u37 Z1972 37),Z3316,Z6136⟩,⟨(R u70 Z1133 70),Z2385,Z3726,(R (R Z6660 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z7235,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,(R u91 Z1422 91),Z2859,Z4384⟩,⟨⟨(R Z668 u69 69),(R Z7465 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1726,Z3205,Z4716⟩,⟨⟨(R Z828 u72 72),(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u44 Z2128 44),Z3495,Z6276⟩,⟨Z1194,(R u44 Z2441 44),Z3813,(R (R Z7064 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z7303 u52 52) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 Z1531 94),(R u121 Z2932 121),Z4464⟩,⟨⟨(R u70 Z706 70),Z7510,(R u70 Z706 70),(R u70 Z706 70)⟩,(R u44 Z1823 44),Z3268,Z5529⟩,⟨⟨(R Z932 u66 66),Z7789,(R Z932 u66 66),(R Z932 u66 66)⟩,(R u44 Z2224 44),Z3572,(R (R Z6386 u52 52) u116 116)⟩,⟨(R u8 Z1218 8),(R u121 Z2523 121),Z3879,(R Z7108 u98 98)⟩⟩,⟨⟨⟨(R Z510 u66 66),(R Z7374 u104 104),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u27 Z1564 27),(R u121 Z2974 121),Z4560⟩,⟨⟨Z755,(R (R Z7561 u52 52) u116 116),Z755,Z755⟩,Z1905,Z3284,Z5799⟩,⟨⟨(R u68 Z1018 68),Z7835,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u37 Z2278 37),Z3637,(R (R Z6538 u98 98) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2646,Z4136,Z7144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14797 ok14797)
