import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37549 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 8707529813608332689422) (lf 155653)) (node (lf 55528894341157) (lf 116557561364524) (lf 999889283538616356) (lf 55528894341157)) (node (lf 1630403) (lf 8486529186987256873000) (lf 1630403) (lf 1630403)) (node (lf 62129454243881) (lf 1112485875721568288) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 927837191354310794) (lf 3350935) (lf 1062927584633421838) (lf 927837191354310794)) (node (lf 3020201997) (lf 105562445316160) (lf 130849266335812) (lf 3020201997)) (node (lf 7449747535) (lf 9298167915131978907694) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 135802974158916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261038683667218452) (lf 3441009) (lf 1153002877057892372) (lf 1261038683667218452)) (node (lf 31339638464533) (lf 139647305891952) (lf 8707908158857985982556) (lf 31339638464533)) (node (lf 14967087323) (lf 9298276022413756923988) (lf 14967087323) (lf 14967087323)) (node (lf 7852564565) (lf 5460875833932270125068) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915351) (lf 954848892238331932) (lf 792721499911225376) (lf 52228882915351)) (node (lf 12953542837) (lf 8265105201110486532124) (lf 12953542837) (lf 12953542837)) (node (lf 70925010313297) (lf 1112519959240359948) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050861) (lf 792710504794947596) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 873787397950750854) (lf 3277077) (lf 7305631307199385174030) (lf 873787397950750854)) (node (lf 6912598055) (lf 878300895061114926) (lf 9445777891021384646692) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 1135009369000722476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 1062947929088426016) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812111379) (lf 3227975) (lf 9445777878926756741134) (lf 1812111379)) (node (lf 105015240155279) (lf 1008922874092453972) (lf 13288210502) (lf 105015240155279)) (node (lf 6510223433) (lf 7896161328929044070458) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946225) (lf 16577511494) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 87971265249306) (lf 10404368998033204142098)) (node (lf 516147) (lf 6862945485923151052828) (lf 516147) (lf 516147)) (node (lf 68725718605853) (lf 9372081019704308629600) (lf 68725718605853) (lf 68725718605853)) (node (lf 974951) (lf 5903624713299868942348) (lf 974951) (lf 974951))) (node (node (lf 122606218043535) (lf 107212987269150) (lf 1071944679626932256) (lf 122606218043535)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 135799216144398) (lf 15369789603) (lf 15369789603)) (node (lf 141304358756543) (lf 1062926485121695756) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 8560027918612425900046) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 878304193998700596) (lf 8781541988576371720240) (lf 89464347826477860678582308)) (node (lf 1695949) (lf 1135023662652096556) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 1112511164757819428) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371454885892) (lf 3359063) (lf 8117288049742616723476) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 1117010368419266646) (lf 8781695123058330501190) (lf 35737416622121)) (node (lf 51132995510293) (lf 1026926275673751616) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926083956785) (lf 135805524607056) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51129237069837) (lf 125353654517827) (lf 10335322138) (lf 51129237069837)) (node (lf 2023575) (lf 1035913683047645212) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 135805256138803) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315284664) (lf 693631312992616460) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346525) (lf 1035935127282958366) (lf 120957017227296) (lf 4362346525)) (node (lf 17114325179) (lf 1134993975838375966) (lf 17114325179) (lf 17114325179)) (node (lf 134706081112293) (lf 81369229582356) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023743073) (lf 1152998479011381260) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 3020005381) (lf 3375413) (lf 990869989521653774) (lf 3020005381)) (node (lf 12416589993) (lf 1026922978950807610) (lf 8707854091473201627184) (lf 12416589993)) (node (lf 5436448837) (lf 136347495825452) (lf 5436448837) (lf 5436448837)) (node (lf 68726792429613) (lf 135801497845808) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 8560081965106489327636) (lf 84023517438318590189256710)) (node (lf 105564995961000) (lf 125353654616164) (lf 1071984262045827152) (lf 105564995961000)) (node (lf 118211661586583) (lf 9150620998433449492552) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 1112516666074136668) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 1135014318682636312) (lf 127553684439066) (lf 88521223348365)) (node (lf 16711622837) (lf 9371783744745506291740) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 1112497969007476748) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 8191075021639542636556) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 864779649745649816) (lf 1026927928699289640) (lf 792723699739787300) (lf 864779649745649816)) (node (lf 141300197744817) (lf 9297996775047603634216) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 806241100657721370) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969537) (lf 8781695091172493295628) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 693632412504244238) (lf 286739)) (node (lf 99517145063587) (lf 123158389325868) (lf 1153011673150914596) (lf 99517145063587)) (node (lf 97926681115943860034904130) (lf 9150620980841263448104) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66528037642341) (lf 1112497970349654048) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435940877) (lf 3473729) (lf 122055320911886) (lf 5435940877)) (node (lf 59926672416805) (lf 1135012668542779456) (lf 15570108484) (lf 59926672416805)) (node (lf 5302181903) (lf 9298276001523035996206) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567638062) (lf 2023492) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805780631) (lf 3391859) (lf 129752305074196) (lf 10805780631)) (node (lf 93091568007182266614972436) (lf 1144050654123114616) (lf 9445795942803289505896) (lf 93091568007182266614972436)) (node (lf 14967070931) (lf 9298167937122211463254) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 6493893502061884063756) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 1008913529384468508) (lf 8117360113933724549152) (lf 88521357615255)) (node (lf 16980074677) (lf 9298167905236374257692) (lf 16980074677) (lf 16980074677)) (node (lf 12987084341976316379168) (lf 1112477078420455438) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 16980549853) (lf 8117360102938608271372) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 8191075022739054264334) (lf 2483200005)) (node (lf 11342766215) (lf 900827139535339566) (lf 11811717168) (lf 11342766215)) (node (lf 57729259987013) (lf 954873077803057196) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 1153019921635999776) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403111059) (lf 3195211) (lf 6493947549655459119124) (lf 10403111059)) (node (lf 131404458745999) (lf 1035944471856726100) (lf 1062958370958999622) (lf 131404458745999)) (node (lf 5839167571) (lf 9298122885732774887482) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202577) (lf 1112518863621029958) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 102814874558611) (lf 3441021) (lf 738675006653104154) (lf 102814874558611)) (node (lf 1564857) (lf 8264898035527627112476) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 1117019159479058534) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 7305577262904345001996) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104918) (lf 878300893987373086) (lf 8117459193125526880288) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 963857187447603230) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1112516660839645198) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 108861046964236) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11342651527) (lf 3408169) (lf 7305703364793423233038) (lf 11342651527)) (node (lf 10920940896786848227364) (lf 1008913530995081268) (lf 1044931877553176624) (lf 10920940896786848227364)) (node (lf 1679499) (lf 1026943867054456876) (lf 1679499) (lf 1679499)) (node (lf 876643) (lf 1112518861339328548) (lf 876643) (lf 876643))) (node (node (lf 99516339658901) (lf 3178845) (lf 9445453623052120358932) (lf 99516339658901)) (node (lf 7583703087) (lf 1035951072684589152) (lf 15838576720) (lf 7583703087)) (node (lf 134155184283858) (lf 9298276011418640646208) (lf 134155184283858) (lf 134155184283858)) (node (lf 111225898279994892218925104) (lf 140754065293392) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 51129237020685) (lf 107212584615960) (lf 1062934181703090202) (lf 51129237020685)) (node (lf 3825639465) (lf 1144000075715149852) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701915) (lf 1112470481216372748) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849851) (lf 8117261023746805940236) (lf 8523849851) (lf 8523849851))) (node (node (lf 6509830169) (lf 1135014319085289502) (lf 130852622024736) (lf 6509830169)) (node (lf 1581121) (lf 1008898681950535720) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 1112510064172433428) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889590881) (lf 129751768203276) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10470137994) (lf 3506485) (lf 1071934784022282254) (lf 10470137994)) (node (lf 8560118009301034123428) (lf 1135009370007896122) (lf 8781713125362212110384) (lf 8560118009301034123428)) (node (lf 6241755205) (lf 1144052852273938476) (lf 6241755205) (lf 6241755205)) (node (lf 110016824868412175078228012) (lf 990890336124108848) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429659287) (lf 3178861) (lf 990873288056537108) (lf 14429659287)) (node (lf 105564995961000) (lf 1135032459752079460) (lf 122060555403356) (lf 105564995961000)) (node (lf 1108003719927611542) (lf 9372081006510169096264) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 1044957171353976926) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 756690508633669660) (lf 8707908122574102265882) (lf 121506840682637)) (node (lf 12416524441) (lf 7822320292945868685340) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 12013633548) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14020102025499227619436) (lf 9445453618654073847820) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1008911880453062808) (lf 1116999921246863400) (lf 8707655926492527198244) (lf 1008911880453062808)) (node (lf 17248559289) (lf 900812291967615016) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266394310) (lf 84667764465690) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224555201) (lf 9445804899425009385484) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 8117261024846317568014) (lf 1335431)) (node (lf 98967322140834) (lf 9329049644) (lf 129753378816036) (lf 98967322140834)) (node (lf 1630279) (lf 9372080988917983051816) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 16577200160) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604685) (lf 3178821) (lf 140747018862606) (lf 3288604685)) (node (lf 1433647) (lf 1008916280780783688) (lf 1044956066809086020) (lf 1433647)) (node (lf 14966972615) (lf 8265042163909842763828) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 135805256138820) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 828750302635278484) (lf 3375481) (lf 9445723839029763080212) (lf 828750302635278484)) (node (lf 12148056213) (lf 1026904284635430936) (lf 12148056213) (lf 12148056213)) (node (lf 16846119067) (lf 9150612004428334268512) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 78074720927756) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357582479) (lf 85771236016156) (lf 8781442900588476366880) (lf 88521357582479)) (node (lf 16980123805) (lf 1035913683719208988) (lf 16980123805) (lf 16980123805)) (node (lf 141302345474209) (lf 806241099852414990) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023726687) (lf 8781442889593360089100) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764852231) (lf 3244315) (lf 9445453619753585475598) (lf 4764852231)) (node (lf 11745419399) (lf 1026916381881040942) (lf 1062946276330995760) (lf 11745419399)) (node (lf 15570903238) (lf 109958679560236) (lf 15570903238) (lf 15570903238)) (node (lf 136904835670185) (lf 135800692441124) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220629) (lf 3178833) (lf 8117261028144852451348) (lf 1220629)) (node (lf 1071961176731410574) (lf 1117009268907638868) (lf 122059079008326) (lf 1071961176731410574)) (node (lf 14698586323) (lf 9298276008120105762874) (lf 14698586323) (lf 14698586323)) (node (lf 62129722695761) (lf 120952453726259) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 792718202181648410) (lf 8043618171440365453450)) (node (lf 1564851) (lf 9297915703657241051164) (lf 1564851) (lf 1564851)) (node (lf 105181121517887267174711324) (lf 9372081023002843512934) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 113643749955258445950943288) (lf 8191020978444014092300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1318945) (lf 878307491057238046) (lf 9445624766435030515744) (lf 1318945)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971973) (lf 806232304161914900) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 8781541968785162420236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13423018118) (lf 3195179) (lf 8191147080333092323342) (lf 13423018118)) (node (lf 11879653543) (lf 107214464221236) (lf 120958090969136) (lf 11879653543)) (node (lf 1695883) (lf 1135030259721961516) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 1153057305299779620) (lf 16846282987) (lf 16846282987))) (node (node (lf 954848893111279762) (lf 3162463) (lf 90169885884436) (lf 954848893111279762)) (node (lf 4362477613) (lf 1117015862219309152) (lf 1044956066809086032) (lf 4362477613)) (node (lf 1098999269653364884) (lf 954873079682203720) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 15570722920) (lf 2023669) (lf 2023669))) (node (node (lf 10805813403) (lf 878307490654584856) (lf 990876586591518746) (lf 10805813403)) (node (lf 4362543129) (lf 9150368772665060474908) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451359) (lf 1112477078286237708) (lf 69825364451359) (lf 69825364451359)) (node (lf 8255135803) (lf 9445426597056309575692) (lf 8255135803) (lf 8255135803))) (node (node (lf 123705863954589) (lf 107213658357800) (lf 8781641058972081029152) (lf 123705863954589)) (node (lf 11806492703664705568800) (lf 6862972514117985091624) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008067021611172) (lf 1062947928283119636) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889394241) (lf 8560280119092047478796) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 3154370575) (lf 3424567) (lf 8117459183229922230286) (lf 3154370575)) (node (lf 1342104577880981538) (lf 954868683447631936) (lf 999907975236206660) (lf 1342104577880981538)) (node (lf 6241755149) (lf 9371810776238875213870) (lf 6241755149) (lf 6241755149)) (node (lf 138554371817700) (lf 1112511165563125808) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429708439) (lf 3342701) (lf 108861583835156) (lf 14429708439)) (node (lf 483379) (lf 126456924340326) (lf 129757271130206) (lf 483379)) (node (lf 6376104027) (lf 9298167936022699835476) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 1071984262045827123) (lf 2007157) (lf 2007157))) (node (node (lf 14832345237) (lf 878297595318222876) (lf 738678305187987488) (lf 14832345237)) (node (lf 1531963) (lf 900805694897848348) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 1112510063635562508) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17249050875) (lf 738667310071709708) (lf 17249050875) (lf 17249050875))) (node (node (lf 15235063971) (lf 95666840125484) (lf 990882084149559332) (lf 15235063971)) (node (lf 106115288670369) (lf 8486457129393218813992) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1044933530176258074) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124213952) (lf 6493920524759159963662) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1597579) (lf 3326223) (lf 9445426598155821203470) (lf 1597579)) (node (lf 125356406538405) (lf 138547794247724) (lf 8781641061171104284708) (lf 125356406538405)) (node (lf 98531217785703672605851654) (lf 1135002771930857516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 999887084515123232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225005489071439884) (lf 3293509) (lf 9445723835731228196878) (lf 1225005489071439884)) (node (lf 7449468943) (lf 1117002671837872200) (lf 1062977062656868420) (lf 7449468943)) (node (lf 14966972559) (lf 9371954894725486215220) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712428351662) (lf 135805658841156) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 32437673615379) (lf 3473785) (lf 6051252716781923729434) (lf 32437673615379)) (node (lf 466995) (lf 8412426952121298173980) (lf 466995) (lf 466995)) (node (lf 68725987057755) (lf 1135030259722092640) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443416757) (lf 8707502790911056789516) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365609119) (lf 1134992877333479452) (lf 990879885126303776) (lf 122608365609119)) (node (lf 1135012671697354908) (lf 1134992876326748188) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 140752589668512) (lf 1112497969141694478) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985967) (lf 9395798028) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1237127) (lf 3490077) (lf 738668409583337486) (lf 1237127)) (node (lf 1384489) (lf 107214061568046) (lf 108863462883376) (lf 1384489)) (node (lf 745551) (lf 1026937269984591916) (lf 745551) (lf 745551)) (node (lf 9150634525732254580904) (lf 135800692539428) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801187861) (lf 3342673) (lf 720657308803399700) (lf 46732801187861)) (node (lf 26941189365801) (lf 1008923977362178134) (lf 140750776959046) (lf 26941189365801)) (node (lf 14698569875) (lf 1008911877164236864) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 135804584968272) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143888236557) (lf 3473791) (lf 8707655920994969059354) (lf 18143888236557)) (node (lf 1564823) (lf 900805692213264412) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 9372081032898448162936) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956283625) (lf 9445399575458545303564) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 53328528793625) (lf 1008893187278503966) (lf 1044923081460154400) (lf 53328528793625)) (node (lf 12953575583) (lf 9298113863140357341214) (lf 12953575583) (lf 12953575583)) (node (lf 64328208785445) (lf 806241100255068180) (lf 64328208785445) (lf 64328208785445)) (node (lf 70927023841345) (lf 999876089399083020) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155211) (lf 3326251) (lf 9445525677347623534606) (lf 1155211)) (node (lf 128104984289445) (lf 878307492936286266) (lf 130853695766576) (lf 128104984289445)) (node (lf 1794187) (lf 1117018059967332396) (lf 1794187) (lf 1794187)) (node (lf 68726792478765) (lf 891811144321777712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 3490145) (lf 7305703368091958116372) (lf 1237015)) (node (lf 62126769446953) (lf 1144037459983581280) (lf 1044957166320730192) (lf 62126769446953)) (node (lf 52232641372183) (lf 8486529204579442917448) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 16577839214) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 1026927927625547800) (lf 1071941381092147226) (lf 121506572230805)) (node (lf 8120639513) (lf 8486340029205837201436) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 1112485874379390988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 7305631306099873546252) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677893785) (lf 878307491728326696) (lf 8781695102167609573408) (lf 106113677893785)) (node (lf 12953575601) (lf 9150368779262130241576) (lf 12953575601) (lf 12953575601)) (node (lf 61029808136231) (lf 1112477079225761818) (lf 61029808136231) (lf 61029808136231)) (node (lf 70926084087873) (lf 8560289126291302236172) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 113811198828687) (lf 3391803) (lf 9530114062) (lf 113811198828687)) (node (lf 1342130966965370914) (lf 1008913531800387648) (lf 120952453726276) (lf 1342130966965370914)) (node (lf 15906480269) (lf 9150539919346505515054) (lf 15906480269) (lf 15906480269)) (node (lf 138554371768524) (lf 1112518862144634928) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 18143619768341) (lf 3260783) (lf 999880487445594132) (lf 18143619768341)) (node (lf 1532083) (lf 136348770959472) (lf 130857722298476) (lf 1532083)) (node (lf 6376087579) (lf 9298194957620464107604) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 1071986461069115443) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 864776899690758172) (lf 8560027928508030550048) (lf 18144022454287)) (node (lf 12819325083) (lf 8412670146501176623132) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 1112516660705427468) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719085) (lf 8560027917512914272268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528894275619) (lf 102263909990444) (lf 8117459195324550135844) (lf 55528894275619)) (node (lf 1597507) (lf 9371900844932887904296) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 806234503990509600) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195139) (lf 81373390077966) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 9445399576558056931342) (lf 286725)) (node (lf 88253503491431971867082756) (lf 116561319460908) (lf 1044925280483409956) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 1026913081534218280) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 98417028661280) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 1071934784022380558) (lf 7600842271574514024582)) (node (lf 7315234853) (lf 107215269527616) (lf 140746078945348) (lf 7315234853)) (node (lf 5436465167) (lf 9298194936729743179822) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 12013142084) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261038684137005078) (lf 3457393) (lf 120956211920916) (lf 1261038684137005078)) (node (lf 64324987297813) (lf 139651063988336) (lf 8707908159957497610334) (lf 64324987297813)) (node (lf 14832853203) (lf 9372062998708729348180) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 5682236762817187397644) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882915343) (lf 954870333855924252) (lf 7305703374689027883040) (lf 52228882915343)) (node (lf 12953542813) (lf 8412724189696705167388) (lf 12953542813) (lf 12953542813)) (node (lf 53332555735073) (lf 1153019920293822476) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050845) (lf 7305703363693911605260) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409392645) (lf 3326231) (lf 720654011073822734) (lf 1409392645)) (node (lf 6912532487) (lf 837765197531136046) (lf 9445804912619148918820) (lf 6912532487)) (node (lf 8486466157489704943750) (lf 900825483422728236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 1071944679626792992) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10134659219) (lf 3293511) (lf 8781713106670514438158) (lf 10134659219)) (node (lf 131404458762415) (lf 1008922877850550356) (lf 990900775847329862) (lf 131404458762415)) (node (lf 7583965257) (lf 954865383100809274) (lf 7583965257) (lf 7583965257)) (node (lf 70926084202601) (lf 999907980940656710) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10404369013426366930962) (lf 3375485) (lf 8117288053041151606810) (lf 10404369013426366930962)) (node (lf 516135) (lf 7084306414808068325404) (lf 516135) (lf 516135)) (node (lf 68725987057749) (lf 1035953266137808996) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 6051198665889813790732) (lf 974935) (lf 974935))) (node (node (lf 122608365592719) (lf 783713205909569566) (lf 1153009474127560736) (lf 122608365592719)) (node (lf 4362592315) (lf 6420223629252828135454) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 9529876494) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824415) (lf 1071933684510654476) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 8707601871202370748430) (lf 13355835527)) (node (lf 10920940892388331929636) (lf 878307492533633076) (lf 11811815472) (lf 10920940892388331929636)) (node (lf 1679555) (lf 1144030862041055276) (lf 1679555) (lf 1679555)) (node (lf 893035) (lf 1044933530847346724) (lf 893035) (lf 893035))) (node (node (lf 83418980840616371656237060) (lf 3490135) (lf 8560009907512451268628) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 1135024766928781398) (lf 14764703824) (lf 3288719401)) (node (lf 12544308438262509879364) (lf 1116998268758130752) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111225898279995991999184976) (lf 130849266335795) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 18143888187405) (lf 878287699444989976) (lf 990876586591420442) (lf 18143888187405)) (node (lf 9076653869361316282518) (lf 85769423519772) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 806222408020246540) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1121531563521933496) (lf 7305604284502109274124) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6509830173) (lf 107212987826206) (lf 122056528871456) (lf 6509830173)) (node (lf 12819226783) (lf 9372080983420424912926) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132901) (lf 98416223453204) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023743041) (lf 120955675049996) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 3020136461) (lf 3391797) (lf 999877188910612494) (lf 3020136461)) (node (lf 128105521225897) (lf 1035935129162006586) (lf 8781641067768174051376) (lf 128105521225897)) (node (lf 6241787981) (lf 138546787516460) (lf 6241787981) (lf 6241787981)) (node (lf 110016824881924623630630988) (lf 11811577904) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268893331) (lf 3408231) (lf 8707655917696434176020) (lf 10268893331)) (node (lf 105564995961000) (lf 125357412712548) (lf 1153049056546455632) (lf 105564995961000)) (node (lf 122609976533143) (lf 1117002666804641864) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 1062970470351863900) (lf 2056419) (lf 2056419))) (node (node (lf 10805813397) (lf 1144021517937393688) (lf 129752707727386) (lf 10805813397)) (node (lf 12953526441) (lf 8265006121918684200988) (lf 12953526441) (lf 12953526441)) (node (lf 122610245099679) (lf 98415686582284) (lf 122610245099679) (lf 122610245099679)) (node (lf 2072701) (lf 8560009903114404757516) (lf 2072701) (lf 2072701))) (node (node (lf 1008894837821505688) (lf 1035935127954047016) (lf 96768029491236) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 8265006128515753967656) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608413863) (lf 1112485875318915098) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358772929) (lf 9445777877827245113356) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 7305604285601620901902) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 125353654517804) (lf 120957285662756) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 9298194933431208296488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 87966299349024) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604687) (lf 3506497) (lf 127552879132686) (lf 3288604687)) (node (lf 59926672416781) (lf 1135014321366990912) (lf 15838576708) (lf 59926672416781)) (node (lf 7449862223) (lf 9372080992216517935150) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 122057803939908) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805780629) (lf 3424627) (lf 8191345242015231868948) (lf 10805780629)) (node (lf 12416622757) (lf 1144050657881211000) (lf 12416622757) (lf 12416622757)) (node (lf 16846151899) (lf 9372081014206750490710) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 639588117464072204) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615247) (lf 1026906486276390940) (lf 8191147090228696973344) (lf 88521357615247)) (node (lf 16980074653) (lf 9371954881531346681884) (lf 16980074653) (lf 16980074653)) (node (lf 141302345490653) (lf 806234502782550030) (lf 141302345490653) (lf 141302345490653)) (node (lf 16980484317) (lf 8191147079233580695564) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 8560009904213916385294) (lf 4630683653)) (node (lf 15503532199) (lf 954870335063883822) (lf 990888681219326000) (lf 15503532199)) (node (lf 57729796874311) (lf 1008916274136809516) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 806241101328810020) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 3260747) (lf 693635711039127572) (lf 14161207443)) (node (lf 855780697969049742) (lf 1035944475614822484) (lf 1071965570347958342) (lf 855780697969049742)) (node (lf 6107603027) (lf 1008908578629353530) (lf 6107603027) (lf 6107603027)) (node (lf 70926084202545) (lf 655411) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6862900449933387776138) (lf 3473789) (lf 90170288537626) (lf 6862900449933387776138)) (node (lf 1515687) (lf 8486258964412544385052) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715726983244) (lf 1135033558256975974) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023639) (lf 666609716033650700) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843104910) (lf 837756401438113822) (lf 8560181050895361425440) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 1008893184392396830) (lf 4228341807) (lf 4228341807)) (node (lf 59930430972003) (lf 1062947927880466446) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445881521099733975230) (lf 8117459182130410602508) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13490135175) (lf 3457321) (lf 792711605111881742) (lf 13490135175)) (node (lf 97318121824421) (lf 1026919680415924276) (lf 1062946276331094064) (lf 97318121824421)) (node (lf 1695939) (lf 1035951066443415596) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 1071946878650048548) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 3244381) (lf 6493992585651732906004) (lf 117108525703317)) (node (lf 35737416605737) (lf 123154631360608) (lf 15972810832) (lf 35737416605737)) (node (lf 120960574963860) (lf 9372062987713613070400) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007733) (lf 14765416540) (lf 1007733) (lf 1007733))) (node (node (lf 10478164982626875818004) (lf 878297595049787416) (lf 891797393983979546) (lf 10478164982626875818004)) (node (lf 3825639449) (lf 7822203199355556839452) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 806229005090111500) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 8559982881516640485388) (lf 8389615675) (lf 8389615675))) (node (node (lf 6510092321) (lf 1144001176099864606) (lf 8191345248612301635616) (lf 6510092321)) (node (lf 70922862469153) (lf 1026913080728453160) (lf 70922862469153) (lf 70922862469153)) (node (lf 1062977070778040484) (lf 1112511163684077588) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889590849) (lf 130851279847436) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 112160656171146) (lf 3522869) (lf 1152999578522910734) (lf 112160656171146)) (node (lf 3959808045) (lf 1135014320964337722) (lf 108857020432452) (lf 3959808045)) (node (lf 7315497029) (lf 9297996778346138517550) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639781) (lf 1112510066051481648) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3195245) (lf 1044916484390289428) (lf 10671546515)) (node (lf 12886352040) (lf 1135032463510175844) (lf 129757136912476) (lf 12886352040)) (node (lf 1108007568553853078) (lf 9371909876321398472788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 1112516666208354398) (lf 1859763) (lf 1859763))) (node (node (lf 14832378013) (lf 85771235459100) (lf 9445804907121590779930) (lf 14832378013)) (node (lf 16711622825) (lf 8265042150715703230492) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194654) (lf 9396215820) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020102025499227619420) (lf 6493992581253686394892) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1335331) (lf 1134999474403246120) (lf 8781442902787499622436) (lf 1335331)) (node (lf 12953460897) (lf 9150485872852442087464) (lf 12953460897) (lf 12953460897)) (node (lf 9076870068535266394278) (lf 98416626106394) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 5682263785514463297550) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 8191048001141289992206) (lf 1597575)) (node (lf 125355601207458) (lf 13087146028) (lf 130852890460196) (lf 125355601207458)) (node (lf 56630687899719) (lf 864786790262095916) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139051561) (lf 990879885126164512) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5436088333) (lf 3195205) (lf 8191345238716696985614) (lf 5436088333)) (node (lf 3288719375) (lf 1026930679290298440) (lf 1062970465587003460) (lf 3288719375)) (node (lf 16040714439) (lf 8265096207105371308084) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983726) (lf 129754385449028) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 3408249) (lf 9445732846229017837588) (lf 1269787)) (node (lf 16443154597) (lf 1008889886931681304) (lf 16443154597) (lf 16443154597)) (node (lf 9224371956933029675162) (lf 9298185957018279116896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 8117206980551277395980) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326807) (lf 107212853608476) (lf 891800691847757856) (lf 122606352326807)) (node (lf 16980025501) (lf 9150620974244193681436) (lf 16980025501) (lf 16980025501)) (node (lf 140752589668572) (lf 1112485874513608718) (lf 140752589668572) (lf 140752589668572)) (node (lf 69826438225983) (lf 9445525676248111906828) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4764917767) (lf 3277083) (lf 6493992582353198022670) (lf 4764917767)) (node (lf 15503581351) (lf 1026927929101942830) (lf 1071953475719954480) (lf 15503581351)) (node (lf 647245) (lf 1117002666804314156) (lf 647245) (lf 647245)) (node (lf 1117020816129425608) (lf 891811143516471332) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 29139004497941) (lf 3211601) (lf 9445426601454356086804) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 1135023663659057236) (lf 127556637229126) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 9372080998813587701818) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 120958292295760) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8043618172539877081226) (lf 3383707) (lf 96767358402586) (lf 8043618172539877081226)) (node (lf 1466535) (lf 9371702679952213475356) (lf 1466535) (lf 1466535)) (node (lf 105181121531399715324264476) (lf 1135043453861691504) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 13872528070710259515448) (lf 8559955859918876213260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18144022470681) (lf 900806796221415454) (lf 10738073632) (lf 18144022470681)) (node (lf 8523341855) (lf 900806794409476126) (lf 8523341855) (lf 8523341855)) (node (lf 59930430971941) (lf 1112477078823108628) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841401) (lf 9445624755439914237964) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13423149190) (lf 3244331) (lf 8560081961807954444302) (lf 13423149190)) (node (lf 15637749927) (lf 1116999922052169780) (lf 122057602613296) (lf 15637749927)) (node (lf 1794243) (lf 1144037459110920236) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 98418102403120) (lf 1941613) (lf 1941613))) (node (node (lf 954862087250813074) (lf 3211615) (lf 8117306064141126238228) (lf 954862087250813074)) (node (lf 62126769446957) (lf 1117015865977405536) (lf 1062970465587003472) (lf 62126769446957)) (node (lf 134155184283796) (lf 9371900862525073948744) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056437) (lf 16577790056) (lf 2056437) (lf 2056437))) (node (node (lf 121506840682651) (lf 954870333587488792) (lf 999883785980477466) (lf 121506840682651)) (node (lf 8120705081) (lf 9297942725255005323292) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 806234502648332300) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 6051252709085342334988) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910169) (lf 783718703467708456) (lf 9445723845626832846880) (lf 106113677910169)) (node (lf 11806492703664705503264) (lf 7822203205952626606120) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892455) (lf 1112518860265586708) (lf 1892455) (lf 1892455)) (node (lf 70926621089889) (lf 8707854071681992327180) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 5301854223) (lf 3473719) (lf 8191246159524894654478) (lf 5301854223)) (node (lf 1342130966160048162) (lf 954870336271843392) (lf 1044943972181000260) (lf 1342130966160048162)) (node (lf 7315496973) (lf 8265042160611307880494) (lf 7315496973) (lf 7315496973)) (node (lf 130307833233612) (lf 1044933531652653104) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14429642887) (lf 3162479) (lf 8707754996888236507156) (lf 14429642887)) (node (lf 417827) (lf 1117019164512288870) (lf 130856782774366) (lf 417827)) (node (lf 6241869851) (lf 9298185950421209350228) (lf 6241869851) (lf 6241869851)) (node (lf 8389599349) (lf 1071984266676387944) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345229) (lf 878300893853155356) (lf 90170691190816) (lf 14832345229)) (node (lf 4228341787) (lf 9150485866255372320796) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 999897532962947084) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 90169349013516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15235080355) (lf 107214061027372) (lf 1044925280483311652) (lf 15235080355)) (node (lf 141300197695649) (lf 954855487496159272) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 1112516661644951578) (lf 1908841) (lf 1908841)) (node (lf 1157564758855778496) (lf 666610814739972110) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1335443) (lf 3490065) (lf 6051252710184853962766) (lf 1335443)) (node (lf 1368103) (lf 138551552344108) (lf 8560289139485441769508) (lf 1368103)) (node (lf 127008023060679) (lf 900822184887795756) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 1044923081459916832) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1225023082331373582) (lf 3342661) (lf 8560289127390813863950) (lf 1225023082331373582)) (node (lf 91277957943850287122137102) (lf 1135017070347386952) (lf 1153049056546455620) (lf 91277957943850287122137102)) (node (lf 16040714383) (lf 8412580091001303466042) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 108857020432435) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738740763) (lf 3506553) (lf 6493974574551758274586) (lf 50031738740763)) (node (lf 516153) (lf 711654510547943452) (lf 516153) (lf 516153)) (node (lf 53332555816989) (lf 1144037459111051360) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298276040562678857908) (lf 8781289767206029213708) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 87421577519247) (lf 1135014318951071772) (lf 999887084515262496) (lf 87421577519247)) (node (lf 138551351525532) (lf 1144000075715706908) (lf 138551351525532) (lf 138551351525532)) (node (lf 140752589652128) (lf 78070694699022) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358985919) (lf 990868890010025996) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1368199) (lf 3359007) (lf 90169483231246) (lf 1368199)) (node (lf 57727112241189) (lf 1116999921649516590) (lf 8117459201921619902512) (lf 57727112241189)) (node (lf 876623) (lf 1035944469373550636) (lf 876623) (lf 876623)) (node (lf 1117020816129196200) (lf 16577232932) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 83417800140907063963435012) (lf 3277139) (lf 7305631310497920057364) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 1026938372113596502) (lf 8560289158177139441734) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 9150593972437638709312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084153425) (lf 127550328799283) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 51129505521691) (lf 3506559) (lf 8781442897289941483546) (lf 51129505521691)) (node (lf 2023615) (lf 954848888547016732) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 135800423866400) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303956185273) (lf 5903651734897633214476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4362346527) (lf 1008913529518686238) (lf 1062937480238071840) (lf 4362346527)) (node (lf 17114341567) (lf 1008893185466564638) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 1112485874916261908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808625) (lf 1044912086343876620) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1171595) (lf 3457325) (lf 891790796243107854) (lf 1171595)) (node (lf 12416524453) (lf 954870335869190202) (lf 140749300564016) (lf 12416524453)) (node (lf 1925259) (lf 1135032458745249836) (lf 1925259) (lf 1925259)) (node (lf 68727060930661) (lf 1112497971423395888) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080579607) (lf 3514795) (lf 792714903646765076) (lf 2080579607)) (node (lf 7583703081) (lf 1144037463741677664) (lf 1071978764487606352) (lf 7583703081)) (node (lf 12618104422856248672278) (lf 1026930673720262728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 999920075568562268) (lf 2056439) (lf 2056439))) (node (node (lf 10537361549) (lf 1035935126880305176) (lf 1153006175592775706) (lf 10537361549)) (node (lf 12953526453) (lf 837755300114546716) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195735) (lf 98415686483980) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816731) (lf 720652911562194956) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863938201) (lf 954870334661230632) (lf 8781713116566119088160) (lf 123705863938201)) (node (lf 12953575585) (lf 9297942731852075089960) (lf 12953575585) (lf 12953575585)) (node (lf 108203214782563847118798886) (lf 806234503587856410) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002337) (lf 8781650055176219508748) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 783713206178758790) (lf 3440955) (lf 990869989521752078) (lf 783713206178758790)) (node (lf 3288703013) (lf 1026926277485690944) (lf 122052099571780) (lf 3288703013)) (node (lf 1695823) (lf 9298113871936450363438) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1071953475719815216) (lf 1957999) (lf 1957999))) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 1044916484390387732) (lf 10330428900450345598996)) (node (lf 1466531) (lf 136352529055856) (lf 8560289170271767347292) (lf 1466531)) (node (lf 6107586587) (lf 1117009263874408532) (lf 6107586587) (lf 6107586587)) (node (lf 8389566565) (lf 1153057310131617900) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 878307490923020316) (lf 8707601881097975398432) (lf 52229017165851)) (node (lf 16845889723) (lf 9150539909450900865052) (lf 16845889723) (lf 16845889723)) (node (lf 70925010329681) (lf 1112518859728715788) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 8707601870102859120652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 29140078370853) (lf 105562444922924) (lf 8560181053094384680996) (lf 29140078370853)) (node (lf 565315) (lf 1008898683024703528) (lf 565315) (lf 565315)) (node (lf 57731273498665) (lf 1112479278651703328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227907) (lf 8117234003248553295886) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 6051225688587089690638) (lf 286727)) (node (lf 88255274378863047984037892) (lf 117657073008684) (lf 1062939679261327396) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 9150611973642008690728) (lf 1859779) (lf 1859779)) (node (lf 66527500754985) (lf 135800424005664) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214715405) (lf 3408193) (lf 1152999578523009038) (lf 2214715405)) (node (lf 7315234829) (lf 1116998270033264704) (lf 14764703812) (lf 7315234829)) (node (lf 6375989319) (lf 1135002771931398190) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567834702) (lf 16576544836) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1261038684137005076) (lf 3482023) (lf 122055723565076) (lf 1261038684137005076)) (node (lf 11363716797751741530148) (lf 1135043454868357240) (lf 9445804944504986124382) (lf 11363716797751741530148)) (node (lf 16846135515) (lf 9372081013107238862932) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 5903597691702104670220) (lf 7852433461) (lf 7852433461))) (node (node (lf 86440483642843358226989070) (lf 963877533110681628) (lf 792721500716531744) (lf 86440483642843358226989070)) (node (lf 16980123835) (lf 1008892085954936860) (lf 16980123835) (lf 16980123835)) (node (lf 70925010313249) (lf 1153057303689166860) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527069) (lf 792710505600253964) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 87970459942926) (lf 2483134469)) (node (lf 11342766243) (lf 878304193596047406) (lf 891809487940780080) (lf 11342766243)) (node (lf 1646665) (lf 1008911876090232876) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1112519960582537248) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 3342663) (lf 9445804900524521013262) (lf 10403094675)) (node (lf 131403519221903) (lf 1026937272601968724) (lf 999907975236288582) (lf 131403519221903)) (node (lf 7584096337) (lf 9150539925943575281722) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 1112511167039520838) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10404369013426501148690) (lf 3391869) (lf 8560009910810986151962) (lf 10404369013426501148690)) (node (lf 93696104730989123072213014) (lf 7379454319987958022172) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 9150621013826612281444) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 6493920523659648335884) (lf 2040055) (lf 2040055))) (node (node (lf 7010483411371519295630) (lf 878297595452440606) (lf 891800692518862880) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 756691606333358110) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 12013649934) (lf 15504007331) (lf 15504007331)) (node (lf 140203773386943) (lf 1152998479011282956) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 9445471634152094990350) (lf 13355901063)) (node (lf 10920940896786378440740) (lf 954870335466537012) (lf 990888681219424304) (lf 10920940896786378440740)) (node (lf 1794253) (lf 1008923970718318636) (lf 1794253) (lf 1794253)) (node (lf 8255299691) (lf 1112516662316040228) (lf 8255299691) (lf 8255299691))) (node (node (lf 86321931657363) (lf 3490139) (lf 8707583860102396117012) (lf 86321931657363)) (node (lf 62125695688745) (lf 1026943869671735392) (lf 14898937936) (lf 62125695688745)) (node (lf 121510330785941) (lf 1135012667536048192) (lf 121510330785941) (lf 121510330785941)) (node (lf 111225898279995991999184944) (lf 135805658841168) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 51129505521685) (lf 711652313336627224) (lf 999883785980379162) (lf 51129505521685)) (node (lf 1515577) (lf 1116978477548273692) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 1112467182681440268) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315186360) (lf 693631313797922828) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53330676293661) (lf 1116999920575774750) (lf 127554087092256) (lf 53330676293661)) (node (lf 17114325167) (lf 900812289283031080) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 135799618797588) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023611969) (lf 122055186694156) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 5167751181) (lf 3424565) (lf 1044913185855406094) (lf 5167751181)) (node (lf 15637815465) (lf 107214866874426) (lf 8560289146082511536176) (lf 15637815465)) (node (lf 7315529805) (lf 139646433361964) (lf 7315529805) (lf 7315529805)) (node (lf 110016382146554406048989228) (lf 12013928496) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671562903) (lf 3424615) (lf 81369229721620) (lf 10671562903)) (node (lf 11879694504) (lf 1117018061242564708) (lf 1071986461069115472) (lf 11879694504)) (node (lf 1108007568553951430) (lf 1135017065582559304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 1112518865097424988) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682645) (lf 711654512359882780) (lf 8560280126788628873242) (lf 121506840682645)) (node (lf 12953526425) (lf 864776897878818844) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 135799081926668) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889607277) (lf 8707583855704349605900) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1008911880453079196) (lf 92368305782824) (lf 8117360116132747804708) (lf 1008911880453079196)) (node (lf 12953526449) (lf 8412616109902717845544) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526599) (lf 98416626008090) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751841) (lf 8781713105571002810380) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 693632413309550606) (lf 1138823)) (node (lf 125906229436579) (lf 125357412614188) (lf 122056797306916) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 1116985074618597416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 98417028759584) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436088335) (lf 3522881) (lf 129751902421006) (lf 5436088335)) (node (lf 59926403915789) (lf 1144019867797536832) (lf 15972810820) (lf 59926403915789)) (node (lf 6375989263) (lf 837768494254080052) (lf 6375989263) (lf 6375989263)) (node (lf 110621361574202983892762670) (lf 135804584968260) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12416393365) (lf 3506547) (lf 8560280123490093989908) (lf 12416393365)) (node (lf 12416622741) (lf 1144052853146370172) (lf 12416622741) (lf 12416622741)) (node (lf 14967070875) (lf 8486529217773582450784) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 7305550241306580729868) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282395) (lf 1026927927893983260) (lf 8560081971703559094304) (lf 105014166282395)) (node (lf 12953493661) (lf 1026906484464451612) (lf 12953493661) (lf 12953493661)) (node (lf 123710025212065) (lf 1112479277443743758) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513900345131228) (lf 8560081960708442816524) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 8707583856803861233678) (lf 4630814725)) (node (lf 11745419427) (lf 1008901983371526190) (lf 999895880608284720) (lf 11745419427)) (node (lf 57729796874309) (lf 1026930672914726956) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 98417297096740) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3293515) (lf 693635711844433940) (lf 14161240211)) (node (lf 1071961176731410598) (lf 116561319690324) (lf 1153030364848586822) (lf 1071961176731410598)) (node (lf 102157552558725185994768402) (lf 9298194943326812946490) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856716849) (lf 1466448) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043492070650799079562) (lf 3506557) (lf 792718201376342042) (lf 8043492070650799079562)) (node (lf 1515671) (lf 756690506821730332) (lf 1515671) (lf 1515671)) (node (lf 105180088500219139439820828) (lf 1144040757645934694) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843072142) (lf 878304192522305566) (lf 8707755003485306273824) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 1144001175226777630) (lf 4228341791) (lf 4228341791)) (node (lf 57731139264581) (lf 1071934784022142990) (lf 57731139264581) (lf 57731139264581)) (node (lf 9445881518900173848766) (lf 8191246158425383026700) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13490266265) (lf 3522857) (lf 96766553096206) (lf 13490266265)) (node (lf 11342766245) (lf 1026927929504596020) (lf 1071953475720052784) (lf 11342766245)) (node (lf 1794255) (lf 123152819290156) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 1071955128611618852) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 3277149) (lf 738671707312914452) (lf 117110136316053)) (node (lf 3288703017) (lf 123152819290179) (lf 17180917840) (lf 3288703017)) (node (lf 1098999269653364884) (lf 9372081002112122585152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 958515) (lf 16577691740) (lf 958515) (lf 958515))) (node (node (lf 88521223397525) (lf 878300893584719896) (lf 108861986488346) (lf 88521223397525)) (node (lf 8120639541) (lf 8264925057125391384604) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 1112473779751305228) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833435) (lf 8707556834106585333772) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521357631641) (lf 1144021518340046878) (lf 8560280130087163756576) (lf 88521357631641)) (node (lf 11806208975238511067168) (lf 1116985074618040360) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1099005867797004452) (lf 1044933529773604884) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889525345) (lf 140746884644876) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13691363466) (lf 3359031) (lf 891790796914212878) (lf 13691363466)) (node (lf 3959791651) (lf 1144021520219095098) (lf 13288128580) (lf 3959791651)) (node (lf 5167947789) (lf 864786793483468846) (lf 5167947789) (lf 5167947789)) (node (lf 139104127590605) (lf 999895880608145456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 3244397) (lf 1062930883168206868) (lf 14429642899)) (node (lf 1466419) (lf 1144039659006836836) (lf 130856648556636) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8412724220483030745172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 1112518865231642718) (lf 1728691) (lf 1728691))) (node (node (lf 10537312397) (lf 107212853051420) (lf 738678304382681120) (lf 10537312397)) (node (lf 16711622809) (lf 8412616103305648078876) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 16577036300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768237) (lf 738667309266403340) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 303139) (lf 1135014319756378152) (lf 90165322743844) (lf 303139)) (node (lf 17248559281) (lf 8265096200508301541416) (lf 17248559281) (lf 17248559281)) (node (lf 9076843046387410583718) (lf 135800021450778) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564759124410592) (lf 5903624714399380570126) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 8559982882616152113166) (lf 1204363)) (node (lf 1026919682362613922) (lf 136348770959404) (lf 8560280132286187012132) (lf 1026919682362613922)) (node (lf 98531217821735768226848834) (lf 1008901980485435436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 990890335050367008) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436219405) (lf 3227973) (lf 8560280120191559106574) (lf 5436219405)) (node (lf 7449485359) (lf 1035937878545055816) (lf 1044957166320730180) (lf 7449485359)) (node (lf 13893165199) (lf 8412670159695316156468) (lf 13893165199) (lf 13893165199)) (node (lf 1076488969238724782) (lf 135805524607044) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 32437673631771) (lf 3424633) (lf 8707908119275567382548) (lf 32437673631771)) (node (lf 16443154581) (lf 1026904285441196056) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 1035951067114553440) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 8190993956846249820172) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282383) (lf 1116978478823964700) (lf 87966299488288) (lf 105014166282383)) (node (lf 105565599989916) (lf 9298194926834138529820) (lf 105565599989916) (lf 105565599989916)) (node (lf 123709958095008) (lf 98415820701710) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711704186634747966) (lf 891789696731480076) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4765048839) (lf 3293467) (lf 738668408778031118) (lf 4765048839)) (node (lf 15503515783) (lf 1035935128356700206) (lf 1153018270220582960) (lf 15503515783)) (node (lf 745549) (lf 1135017065582231596) (lf 745549) (lf 745549)) (node (lf 1117020816129425576) (lf 90165322604580) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46731190542357) (lf 3244369) (lf 6051252713483388846100) (lf 46731190542357)) (node (lf 1071961176664227982) (lf 1135023667417153620) (lf 129755660517446) (lf 1071961176664227982)) (node (lf 14698602707) (lf 8265042170506912530496) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186193) (lf 122052099571763) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1286173) (lf 3408255) (lf 8117360110635189665818) (lf 1286173)) (node (lf 1466519) (lf 783712100156801052) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 1144050653250650224) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872496543863466164280) (lf 8707529812508821061644) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214846493) (lf 900827138461597726) (lf 990879885126402080) (lf 2214846493)) (node (lf 12953575611) (lf 8265096195010743402526) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 806234503185203220) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841393) (lf 9395896332) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 109962438312070) (lf 3260715) (lf 8707655914397899292686) (lf 109962438312070)) (node (lf 101716705222821) (lf 1135014320561684532) (lf 127555160834096) (lf 101716705222821)) (node (lf 1925315) (lf 1035953265466703916) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 135801497747504) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 954862087519248530) (lf 3277151) (lf 8707601874500905631764) (lf 954862087519248530)) (node (lf 7583703085) (lf 1135030260728823904) (lf 1071977664975962192) (lf 7583703085)) (node (lf 1761367) (lf 963880278936961096) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 15839158380) (lf 2007267) (lf 2007267))) (node (node (lf 86322065875085) (lf 1008913529116033048) (lf 1044919782925271066) (lf 86322065875085)) (node (lf 3825541145) (lf 7379535384781250838556) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 1112479277309526028) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 6493974566855176880140) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954585) (lf 878297596123529256) (lf 8560289137286418513952) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 8264925063722461151272) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029942616135) (lf 1071938082557026324) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926621089857) (lf 8781641047976964751372) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 5301985295) (lf 3506487) (lf 8781541969884674048014) (lf 5301985295)) (node (lf 1342130966965370924) (lf 963877535526600768) (lf 1062958370958917700) (lf 1342130966965370924)) (node (lf 15906611405) (lf 8265096203806836424750) (lf 15906611405) (lf 15906611405)) (node (lf 138554371817676) (lf 1112516663121346608) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 7895918115861830975622) (lf 3211631) (lf 9932767252) (lf 7895918115861830975622)) (node (lf 417811) (lf 1135033563021803622) (lf 140752387571806) (lf 417811)) (node (lf 6376087635) (lf 1035944470044786772) (lf 6376087635) (lf 6376087635)) (node (lf 8121131109) (lf 1112519965414375528) (lf 8121131109) (lf 8121131109))) (node (node (lf 8117288054694580748428) (lf 837755301926486044) (lf 8117306070738196004896) (lf 8117288054694580748428)) (node (lf 8254873627) (lf 9298059818845317169180) (lf 8254873627) (lf 8254873627)) (node (lf 53332690051153) (lf 1112511163147206668) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980599021) (lf 8117306059743079727116) (lf 16980599021) (lf 16980599021))) (node (node (lf 1017911383462019235) (lf 98965375057964) (lf 1062939679261229092) (lf 1017911383462019235)) (node (lf 141300197630113) (lf 9150539916047970631720) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243941) (lf 1062947928685772826) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157563659344150720) (lf 7305577264003856629774) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 6493974567954688507918) (lf 1597587)) (node (lf 3154452519) (lf 139647305891884) (lf 8707863092075386617892) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 954865381221548076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807456308923179341512744) (lf 1044933530578911264) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1204243) (lf 3162439) (lf 9445732842930482954254) (lf 1204243)) (node (lf 97318524477583) (lf 1144024269602144328) (lf 1071986461069115460) (lf 97318524477583)) (node (lf 7583965263) (lf 7822320309438543102010) (lf 7583965263) (lf 7583965263)) (node (lf 70926084202605) (lf 108863664291910) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 50031738707987) (lf 3539321) (lf 720660607338283034) (lf 50031738707987)) (node (lf 466983) (lf 756690502258327580) (lf 466983) (lf 466983)) (node (lf 68725718605909) (lf 9298276029010826690656) (lf 68725718605909) (lf 68725718605909)) (node (lf 991351) (lf 9445372553860781031436) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 1144021518205829148) (lf 1044923081460056096) (lf 105014032031887)) (node (lf 138550948823196) (lf 9298275991627431346204) (lf 138550948823196) (lf 138550948823196)) (node (lf 6913040483) (lf 98415820800014) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887647) (lf 999876089398984716) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1630343) (lf 3490079) (lf 8117306060842591354894) (lf 1630343)) (node (lf 57727649128485) (lf 1135014320159031342) (lf 8191246178216592326704) (lf 57727649128485)) (node (lf 876635) (lf 116555749425196) (lf 876635) (lf 876635)) (node (lf 1117020815994978472) (lf 990890335318802468) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 720657309608706068) (lf 83418980732527781374738436)) (node (lf 3288719405) (lf 1026938375871692886) (lf 8781650087062056714310) (lf 3288719405)) (node (lf 1744981) (lf 9298167925027583557696) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 127555362160720) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 15944730714125) (lf 3539327) (lf 891797393312874522) (lf 15944730714125)) (node (lf 1368215) (lf 1008892084880769052) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 135800692301860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315284712) (lf 6051225687487578062860) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830105) (lf 1026907585788018718) (lf 1071944679627030560) (lf 2214830105)) (node (lf 12819325103) (lf 9298167906335885885470) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 98416223354900) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 1062926485121794060) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1269899) (lf 3506477) (lf 78070694838286) (lf 1269899)) (node (lf 128105521160357) (lf 1008908580441292858) (lf 8191345257408394657840) (lf 128105521160357)) (node (lf 8634058124478226382986) (lf 1117019159478976556) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129722662957) (lf 96762392371248) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5838675991) (lf 3391845) (lf 96766955749396) (lf 5838675991)) (node (lf 7583834161) (lf 1035953267949748324) (lf 1153043558988234832) (lf 7583834161)) (node (lf 12618104419007622332438) (lf 9150611991234194735176) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 1112511168515915868) (lf 2023651) (lf 2023651))) (node (node (lf 121506572230797) (lf 107212585173016) (lf 120956614574106) (lf 121506572230797)) (node (lf 12416622761) (lf 9150422815860589019164) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862871) (lf 135799081828364) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 87970325725196) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454621) (lf 1008913530189774888) (lf 9445804910420125663264) (lf 123708011454621)) (node (lf 17248559295) (lf 9371729708147047514152) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643239) (lf 1112479278249050138) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304359002305) (lf 9445732841830971326476) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 927828394254614662) (lf 3506491) (lf 999877188910710798) (lf 927828394254614662)) (node (lf 3288702989) (lf 1026927930309902400) (lf 127550328799300) (lf 3288702989)) (node (lf 5436465223) (lf 1008901981559586862) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 1153019922709741616) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261025489527685140) (lf 3309935) (lf 1062930883168305172) (lf 1261025489527685140)) (node (lf 1466515) (lf 138547794247792) (lf 8781650099156684619868) (lf 1466515)) (node (lf 8255135771) (lf 1135023662652325972) (lf 8255135771) (lf 8255135771)) (node (lf 8389566549) (lf 1153052358504087662) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165847) (lf 900805696709787676) (lf 8781388857392947822624) (lf 52229017165847)) (node (lf 16845856923) (lf 9298113862040845713436) (lf 16845856923) (lf 16845856923)) (node (lf 53332689952801) (lf 1071933684510515212) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249050869) (lf 8781388846397831544844) (lf 17249050869) (lf 17249050869))) (node (node (lf 55528357437477) (lf 107215269134380) (lf 11006509092) (lf 55528357437477)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 792721498770374688) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 8191020979543525720078) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 6493947546356924235790) (lf 548871)) (node (lf 88255274414894044026257412) (lf 123154631229484) (lf 1071946878650286116) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 1035920280788975656) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273269289) (lf 891811143248035872) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3288457229) (lf 3440961) (lf 120955809267726) (lf 3288457229)) (node (lf 26941055082509) (lf 1116999922857476160) (lf 14898937924) (lf 26941055082509)) (node (lf 7449731143) (lf 1144009971320356910) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 1466436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893333) (lf 3359091) (lf 127553281785876) (lf 10268893333)) (node (lf 11363716797751741530132) (lf 1135043458626453624) (lf 8781713156148537688168) (lf 11363716797751741530132)) (node (lf 14832853147) (lf 1008923971792142422) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 6051171644292049518604) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550765582) (lf 1008892087766876188) (lf 96767761055776) (lf 86441664369572614550765582)) (node (lf 12550840477) (lf 9150593952646429409308) (lf 12550840477) (lf 12550840477)) (node (lf 70925010214945) (lf 806232303759261710) (lf 70925010214945) (lf 70925010214945)) (node (lf 16980549869) (lf 96766418878476) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 8117288046444081840142) (lf 4630618117)) (node (lf 11745435815) (lf 878307492130979886) (lf 96762392510512) (lf 11745435815)) (node (lf 44535120453701) (lf 105560632983596) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 1153009474127421472) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3162443) (lf 5903651739295679725588) (lf 14161191059)) (node (lf 131403384938639) (lf 1026937276360065108) (lf 1044943972181082182) (lf 131403384938639)) (node (lf 101553901350691461298487368) (lf 9298113878533520130106) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856913457) (lf 1044943977214443590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008792731) (lf 3416479) (lf 6493992588950267789338) (lf 102815008792731)) (node (lf 1515699) (lf 7822176177757792567324) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 1117018059967430756) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 666609715228344332) (lf 2089207) (lf 2089207))) (node (node (lf 8191075032088930599054) (lf 810734803673841694) (lf 108862389141536) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 900806791724892190) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 1044933529370951694) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106334) (lf 891789697402585100) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 792711604306575374) (lf 13356032135)) (node (lf 10920940896786848227366) (lf 963877534721294388) (lf 999895880608383024) (lf 10920940896786848227366)) (node (lf 1925325) (lf 1144031961552699436) (lf 1925325) (lf 1925325)) (node (lf 909419) (lf 1062947929356861476) (lf 909419) (lf 909419))) (node (node (lf 99516071190675) (lf 3539291) (lf 8781370836397368541204) (lf 99516071190675)) (node (lf 4362477615) (lf 1026943873429831776) (lf 15570108496) (lf 4362477615)) (node (lf 134705007206549) (lf 1144019866925006912) (lf 134705007206549) (lf 134705007206549)) (node (lf 111225898279995991730552880) (lf 140749501890640) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129505521677) (lf 83572212203544) (lf 1044919782925172762) (lf 51129505521677)) (node (lf 4362543157) (lf 1134992876326191132) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 806225706555179020) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 84671790792716) (lf 2056315) (lf 2056315))) (node (node (lf 4362346521) (lf 1134993976845107230) (lf 129753110380576) (lf 4362346521)) (node (lf 17114325151) (lf 954855485616783400) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611234) (lf 990890334245060628) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590897) (lf 127552744914956) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9887797121271134789636) (lf 3473717) (lf 1062927584633323534) (lf 9887797121271134789636)) (node (lf 15637881001) (lf 1116999922454822970) (lf 8781695110963702595632) (lf 15637881001)) (node (lf 5436448781) (lf 1144050653250650156) (lf 5436448781) (lf 5436448781)) (node (lf 110016824881924623630434348) (lf 16577331248) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893319) (lf 3309929) (lf 9932668948) (lf 10268893319)) (node (lf 12886352046) (lf 1117018065000661092) (lf 1153052355081388112) (lf 12886352046)) (node (lf 1108007568553951382) (lf 1144024264971518024) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 1071977664975962163) (lf 2056371) (lf 2056371))) (node (node (lf 10805813389) (lf 878288799225069596) (lf 8560289133987883630618) (lf 10805813389)) (node (lf 16711688377) (lf 9150449837458353291292) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 9395658764) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 8781370831999322030092) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1008911880453079192) (lf 107213658914856) (lf 8191147092427720228900) (lf 1008911880453079192)) (node (lf 12953526433) (lf 8486403086197690269736) (lf 12953526433) (lf 12953526433)) (node (lf 131407143297191) (lf 135800021352474) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751809) (lf 9445795892225754628108) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 84671925010446) (lf 1204359)) (node (lf 125906229469349) (lf 126456924258348) (lf 127554355527716) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 1134999473396514856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500738633) (lf 135800424103968) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219407) (lf 3547567) (lf 130851414065166) (lf 5436219407)) (node (lf 11068532859376786243596) (lf 1144021520621748288) (lf 17180917828) (lf 11068532859376786243596)) (node (lf 7449731087) (lf 8265006135112823734324) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 127555362160708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416458905) (lf 3252619) (lf 8707854076080038838292) (lf 12416458905)) (node (lf 101716973625493) (lf 1144052856904466556) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569883) (lf 1026943867859796064) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 639588118269378572) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326811) (lf 1035935127148740636) (lf 8707655924293503942688) (lf 122606352326811)) (node (lf 16980123829) (lf 9298185919634883772444) (lf 16980123829) (lf 16980123829)) (node (lf 141302345490593) (lf 792711603165724686) (lf 141302345490593) (lf 141302345490593)) (node (lf 2089087) (lf 8707655913298387664908) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3195163) (lf 8781370833098833657870) (lf 1105927)) (node (lf 15503515811) (lf 1008913530592428078) (lf 1044931877553078320) (lf 15503515811)) (node (lf 15638012103) (lf 1035937872303685676) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 90167939989540) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 84672327663636) (lf 7748434236364146507923)) (node (lf 1071953480082833550) (lf 1117009265149542484) (lf 120959567364166) (lf 1071953480082833550)) (node (lf 14430150867) (lf 1135009369001164858) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186217) (lf 2023504) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 8043618172539944263818) (lf 3539325) (lf 7305703371390492999706) (lf 8043618172539944263818)) (node (lf 2023609) (lf 9150341751067296202780) (lf 2023609) (lf 2023609)) (node (lf 105181121531399715726917660) (lf 9298276032309361573990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 13872528070710259515496) (lf 8117234002149041668108) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8191210140077751713934) (lf 864777999202385950) (lf 8781541979780278698016) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 9297942726354516951070) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 720657307662549012) (lf 59930162520133) (lf 59930162520133)) (node (lf 9408965512754617893054) (lf 8560181039900245147660) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11275534470) (lf 3162411) (lf 8117360104038119899150) (lf 11275534470)) (node (lf 128104447402149) (lf 1035935128759353396) (lf 1153018270220681264) (lf 128104447402149)) (node (lf 1925327) (lf 1117015860944044076) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 1112519960850972708) (lf 16846266603) (lf 16846266603))) (node (node (lf 810733705035423890) (lf 3342685) (lf 738671708118220820) (lf 810733705035423890)) (node (lf 62125695672361) (lf 123158389456992) (lf 999920069864292432) (lf 62125695672361)) (node (lf 134154714497172) (lf 8412670170690432434248) (lf 134154714497172) (lf 134154714497172)) (node (lf 111830139851395718072385586) (lf 16577708126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397517) (lf 878304192119652376) (lf 10335420442) (lf 88521223397517)) (node (lf 4362543145) (lf 783712104586002460) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 806232303625043980) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 8781343810401557757964) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910173) (lf 92368305225768) (lf 8707854082677108604960) (lf 106113677910173)) (node (lf 11806492703664705568816) (lf 1134999473395957800) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1099008066820260004) (lf 1112516661242298388) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889525313) (lf 8191345237617185357836) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1171471) (lf 3408183) (lf 108861181181966) (lf 1171471)) (node (lf 7181131821) (lf 900827140743299136) (lf 990900775847247940) (lf 7181131821)) (node (lf 7315628109) (lf 9298023799943902789678) (lf 7315628109) (lf 7315628109)) (node (lf 1135037413930598604) (lf 999897535378866224) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546503) (lf 3309933) (lf 891794095449096212) (lf 10671546503)) (node (lf 434227) (lf 1144039662764933220) (lf 140752253354076) (lf 434227)) (node (lf 1794139) (lf 1008922872280514644) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 1112518865902731368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572181645) (lf 783712106397941788) (lf 7305649331493499338784) (lf 121506572181645)) (node (lf 9150449853405299277976) (lf 8486403079600620503068) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918370892693662) (lf 990890333708189708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768221) (lf 7305649320498383061004) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11208532131) (lf 1144021519011135528) (lf 11006410788) (lf 11208532131)) (node (lf 17248559265) (lf 8412670153098246389800) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266164902) (lf 999897533902471194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564759124410560) (lf 6051198666989325418510) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1335435) (lf 3211535) (lf 8707556835206096961550) (lf 1335435)) (node (lf 125356406513826) (lf 136352529055788) (lf 8707854084876131860516) (lf 125356406513826)) (node (lf 98530627489893313900199942) (lf 95665028186156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 1112510064977739808) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219425) (lf 3260741) (lf 8707854072781503954958) (lf 5436219425)) (node (lf 3154436111) (lf 109964249923656) (lf 1153043558988234820) (lf 3154436111)) (node (lf 16040845519) (lf 1008905280094470196) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 130849266237491) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 50031738724379) (lf 3449251) (lf 9445804903823055896596) (lf 50031738724379)) (node (lf 9002839869819446395028) (lf 8264852999531353325596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555817045) (lf 1117015860944175200) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443547829) (lf 8559928838321111941132) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326799) (lf 1116999920441557020) (lf 10737975328) (lf 122606352326799)) (node (lf 138551351525556) (lf 1116978477548830748) (lf 138551351525556) (lf 138551351525556)) (node (lf 1153045214564941984) (lf 891811142040076302) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634616894) (lf 76971183210508) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1171591) (lf 3326235) (lf 7305649321597894688782) (lf 1171591)) (node (lf 8486285992611741450374) (lf 95666840666158) (lf 891809488611885104) (lf 8486285992611741450374)) (node (lf 876621) (lf 1008922871206674476) (lf 876621) (lf 876621)) (node (lf 1049465172316979368) (lf 98417297195044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801155093) (lf 3293521) (lf 6493974571253223391252) (lf 46732801155093)) (node (lf 1450033) (lf 1144030866671910996) (lf 130855172161606) (lf 1450033)) (node (lf 14430134419) (lf 8412616123096857378880) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 122057803939920) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143888236565) (lf 3441023) (lf 8560081968405024210970) (lf 18143888236565)) (node (lf 1564839) (lf 837755296490553372) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 1144052852273938544) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872528070710259417144) (lf 8781316788803793485836) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 35736342749209) (lf 954870333990141982) (lf 999887084515360800) (lf 35736342749209)) (node (lf 12953575599) (lf 954849989938020382) (lf 12953575599) (lf 12953575599)) (node (lf 59930162274341) (lf 1112479277846396948) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841377) (lf 990868890010124300) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13423149208) (lf 3309867) (lf 8781442890692871716878) (lf 13423149208)) (node (lf 11879653541) (lf 1144021519816441908) (lf 129754184122416) (lf 11879653541)) (node (lf 1925339) (lf 125351842578476) (lf 1925339) (lf 1925339)) (node (lf 59930565189677) (lf 891809487940640816) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 954862087519273109) (lf 3318163) (lf 792714902841458708) (lf 954862087519273109)) (node (lf 4362477609) (lf 1135030264486920288) (lf 1153042459476590672) (lf 4362477609)) (node (lf 52232641470535) (lf 8412724213885960978504) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 16577822828) (lf 2007251) (lf 2007251))) (node (node (lf 10537361557) (lf 1026904287253135384) (lf 1062934181703188506) (lf 10537361557)) (node (lf 8120639529) (lf 7822257242551085383708) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 806241099718197260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 720652910756888588) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454623) (lf 878300894658461736) (lf 9445732852826087604256) (lf 123708011454623)) (node (lf 11806492703664302850080) (lf 8412499016312405999656) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 61029808365639) (lf 806232304564568090) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926620958785) (lf 9445723834631716569100) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9961593105864873598982) (lf 3359035) (lf 9445624756539425865742) (lf 9961593105864873598982)) (node (lf 1342130966965354530) (lf 1008911878976176192) (lf 655428) (lf 1342130966965354530)) (node (lf 14832738445) (lf 954858786031042606) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930598604) (lf 1062947930162167856) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1253401) (lf 3244399) (lf 990873288056635412) (lf 1253401)) (node (lf 1482931) (lf 1144040762276560998) (lf 129757942218856) (lf 1482931)) (node (lf 8255168603) (lf 9150621005030519259220) (lf 8255168603) (lf 8255168603)) (node (lf 8121131093) (lf 1153049056546455603) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 878304192388087836) (lf 8191093047033168429088) (lf 1302559)) (node (lf 11585104751532957909018) (lf 8265096193911231774748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329693) (lf 1044933529236733964) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980599005) (lf 8191093036038052151308) (lf 16980599005) (lf 16980599005))) (node (node (lf 1351717) (lf 107214463729708) (lf 891802891542118436) (lf 1351717)) (node (lf 9445602264933327044768) (lf 9298113868637915480104) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 738678303241830432) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162371) (lf 666610815545278478) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597603) (lf 3227925) (lf 720654010268516366) (lf 1597603)) (node (lf 6912548903) (lf 139651063988268) (lf 8781695104366632828964) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 1026922976333217836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 1112516662047604768) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 3211591) (lf 8707908115977032499214) (lf 1543675923)) (node (lf 131403519221927) (lf 963886881576763476) (lf 1153051255569743940) (lf 131403519221927)) (node (lf 7583965261) (lf 9298059835337991585850) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 135802974240838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 720660608143589402) (lf 10404224882845128286226)) (node (lf 466967) (lf 6420223628153316507676) (lf 466967) (lf 466967)) (node (lf 51133398294557) (lf 9372063005305799114848) (lf 51133398294557) (lf 51133398294557)) (node (lf 1040503) (lf 5682263784414951669772) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076303) (lf 86870747086878) (lf 1062937480237973536) (lf 122606218076303)) (node (lf 138551351476380) (lf 9372062967922403770396) (lf 138551351476380) (lf 138551351476380)) (node (lf 15504023779) (lf 78073312182286) (lf 15504023779) (lf 15504023779)) (node (lf 141304358887615) (lf 1044912086343778316) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 8191093037137563779086) (lf 10134610055)) (node (lf 57728185999397) (lf 1144021519413788718) (lf 8560181059691454447664) (lf 57728185999397)) (node (lf 12175328519692063703106) (lf 1117009263874179116) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 1925227) (lf 999897534573559844) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 3539285) (lf 87970862596116) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 117660831318102) (lf 8707908146763358076998) (lf 62125695688749)) (node (lf 46734814781461) (lf 9371954901322555981888) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 129754385449040) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51129237069845) (lf 123154631229507) (lf 84667764604954) (lf 51129237069845)) (node (lf 2023591) (lf 1026906483658686492) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 16576544819) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445854497302812360888) (lf 6493947545257412608012) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 35736342732825) (lf 1026927928028200990) (lf 1153009474127659040) (lf 35736342732825)) (node (lf 12819325087) (lf 9298194927933650157598) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 135799618699284) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808577) (lf 1071933684510752780) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1155085) (lf 3440943) (lf 9530015758) (lf 1155085)) (node (lf 15637749925) (lf 1008913531397734458) (lf 8560280138883256778800) (lf 15637749925)) (node (lf 1679437) (lf 1135033558256893996) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 98418102501424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838725143) (lf 3457381) (lf 8117360107336654782484) (lf 5838725143)) (node (lf 106114751783081) (lf 1035953271707844708) (lf 1062977062656868432) (lf 106114751783081)) (node (lf 122609976631495) (lf 1035937872975020104) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 1044956071842349148) (lf 2023635) (lf 2023635))) (node (node (lf 14832345243) (lf 1116999920173121560) (lf 122056126218266) (lf 14832345243)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162911) (lf 891811141905858572) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 8117288045344570212364) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454617) (lf 1026913083346157608) (lf 792723698934480932) (lf 123708011454617)) (node (lf 106115691323553) (lf 7822257249148155150376) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 792718200235491354) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969569) (lf 8707908114877520871436) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 927837190347636870) (lf 3522875) (lf 1044913185855504398) (lf 927837190347636870)) (node (lf 7315267629) (lf 1035935129564659776) (lf 129749620490308) (lf 7315267629)) (node (lf 6376005711) (lf 9150593962542034059310) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897071) (lf 108863664209988) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10330428900450345598996) (lf 3342703) (lf 1071938082557263892) (lf 10330428900450345598996)) (node (lf 1482805) (lf 138551552344176) (lf 9445732885811436437596) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 1144030862041284692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566517) (lf 1153057310265835630) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165839) (lf 900827138327379996) (lf 9445471644047699640352) (lf 52229017165839)) (node (lf 1126004372998078618) (lf 9371900838335818137628) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329633) (lf 1071955127001006092) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224653533) (lf 9445471633052583362572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 55528894308389) (lf 109964249595948) (lf 990882084149657636) (lf 55528894308389)) (node (lf 680003) (lf 9371954888128416448552) (lf 680003) (lf 680003)) (node (lf 62129454243913) (lf 806241101060374560) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 8559955861018387841038) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60c4cf538780b64fda4b7c725270d24bea0f896f125e505c22c844927c21c94a138541284a042ca0487410e1650b4a159422a84b1c940069424a85b01647c28f891f0216042608aa0a85701740449131248a489c09e942989822602a13d3e10e4a25bca0b800d03b250960289387009d4f864b7892f27c225bc4978b0515a21f3457c542380b641323a2c7250e8925be1f7941692cb2594038896ea8430aac1198690a82f505c02d901d00b23d540449184a83f00341b28363009d26ae4cf826b135523ae49088ea89a71ec4269934d8e4a4d329e2d3c5060d50761b6934ca6fb006400b800d08a203a49be437785e204541bb541b85e20dda4e5c3a3075226ac43589ca926324cc498541780b2016ca0b94199e12024c8255417810a02347c25415a79e2a12a09c72506d61cfa82cc4f9030604827c9c0a10241224e4908892925f016c82c8059125e3e4aa08c121265620229c3c631270d503e40988811135493e00a81e9071e033a497c089249d2236446888f125d219648b8864a81b02dc1834877926621da14bc29710d9502e1e182aaa807500c50e540980b601647f8cff121b60224792540781124652855c14121555016924923f084e48baa01c9fb0f7e2852a00c22b0bd9221644283cca7ff018c08a8f1ea7ef0edc9fb53fda1723c9c09c90aaa7f716f437753bf8e4a0dac9df53f98166241e4838306a7ef089c16f82aaa7db1c94316873ea7bf01647de828124094f4e39293be96132be458487c115a14ece38e834d27a52b661e2869495032b645658af90fae2a0256cd3b315b21f4c53b4ad98faa1f5c56544d395b2134a580d3df0fa61ef458048c18e3a1bdc26d873527da23029edc713062d2b669ed8ad8a7eb1bcc37b8ab2a7cf1f1c508486b87824f9a402c80510d50c1e1778306a7e71c9c3a987a6a7e325e43ea8990a7df08749ec491b923604024d3c0b3134d4fb6499891095fb2bf43e587c715012bf657e87d515114f661ab871d27b14fae9eb82469097241442553e980ba016c2b081a6a7cf01749f2c2f90eba0dfa56cca8d0fae2b629f1c887122b245c48a53e1a7c22b2c3e48afca7c31f1c3e98ad4a7bf2b2c3dd8ad8853701c414d53dd8206246e401891aa7b71ef43df8a76a7b3091c39a93d79096241448c53d586ae1c7417786f903f64f4e39a830527a3218c48953cfa79e2b543e58a76a79f1f243eb8a88a79b281c3e48a18835703941dc81a4834f069c19c81aa9e7704fc79d53af878e4eba9e5c805111945968b28fd102724732414c91710514ebe02e805b01e24eba9e4c7250e124f1c195873ea7431c9438683610e7d241e41380fe900f201c48386ce904b4e84412482790c6209a9e3c59f0bd94f164428863924e218a9e1c75d0f5521b6403886d0649238649988e0a78320a448b8886a77f1c1c39f4903920a240a853c147214d4ef63738342a7771d4c37753b98e2e0c5a9dbc88307994ed614f8342a7672a143ec8ad0a76303d41a1482b828204e48604803900620aa9d7c565035d4eb617c87270eba1bba4fac9f503fa07ec52549f5941607fc4fa431785ee0c5a9d5d2310ece48aa9d2c059274a4ea614082831f1d4e9e5828b090f722a129d2c05923d347a41428f6aa7471f4458253a192662302158c7530f510abe157833705614e7e0b281e8a73b4e6405e539b83de08da9ccc897104323ec41053978a0e04b29cac72b01d212bc27353938e4a1c249bf5337874a0f54192933711054dde39293768ba31ca411785a50bd5172e2e586d50ba134d665f8d1b0faa347a661ccc31a661ee469a53918e2a171a9c7c7e307761eaa473c1610fff0164035461d913218743ff88e6a71b016423c806ca71723b444ac90f112905be23b816f00d5217e1b3874485370a6c192885f122e21c220fc401083d4e26392938786d61d12269cb0915a21f1454244cb89961b5c26953858da61b94264538385fa03ac9915381845617ba9bfc36b0e854df607280e30ad21164010537b819a133a9bcc36d0e894dde1b68742a6eb016c03f53738466167c2f553718e121cf29b7c05b00fa01fc029805101e20f0c1b49322a6db1acc9b3536b923e213a9b4c3fb1012224420584bd00ce04d42a1536788d616c43325365901e4d8e47d88cca6c30fec2db840ca6bf0fec23585b7005a10329aec70f0ddd215e3ff8856a6b7192c22e53598216033a9abc02d07f6103410393559132210e46b8842a6a714243774851924221429a8c50d08b94d3e323829504e54d363838740a69700b411e85b504094d26008934784ca014a9a2c36904d14d0e1b283f6a683249c484489d923e227299fc01100a54cf63508664a677190c3325339864a218499bc93310d94cd61db82b4a667095c0295331909e247c404532f84be014a993c3c70ea64c9a40ac91f10294cb60848342a657247c4164817905e248440b532991de235c4084841921e210246cc8db11b1136e25484daa64f1c9c2b087db0f5503160628020a64b125c34c53238e5208ac1a153218936020a98fc20b00414c761b281d902214c6e393868f263308cc2f85317a62e34a43068c08a62f17d42fd8c0ca62b17d42fc8ce2a62708ac2f553118bea16742dd4d15868e0bbc10083049a1b345468685fd1a1d345630485f71a294c3e07484e6a61b0d1c1e7530b8b3a176a397c71d0e5d) (ReplayFast.packedGroup 6 0x294096543787be524aa08c10b009d4f861529374a76713e4490537ba926013a9b7c49308394da624d808083f307e43fb5315892a010c04142378bc208da986c01b019d177e2ef841ea61709441308342a57b1254021807ca49f0964175493388da4da230ec3fb0c39249e01b936e924b058c92749218046504248fc6f92765245e3d887408efb125c3be490f892e511a486c72127c1242e13d93a8905704f441549098e324dea482c7212615176e39085da88170fec205440f87f6103a204c3fb081110361fd840c89b71c8c26d47338e3a1cca39bc71d0e6d1cc638e87308e6b1c7439a44dd8e4613723cbc71f0f2d1e5638f8794882b0ff420a441987fa106247dc5f726290c16177830486130bbc184441787fa105a479c3a32619237e0a6943691bb22a4a2548db8932518a454c47d2579223e24b943890ff223c43f484d911e2132440c9171151208e48b882281c3220407048019102200242cc88110b121164408844906f220441b48199102206243ac92110e9002e490800a914f236c45348c391b6230a45ec8db117920e646d88389037236c40d48d1920a237a42dc90510b5231e4938908918b249c49248bb924e237243cc92710f120ee499883a895b23ec25647fb921e1fea450c90f114121c648f88708fef247c3fb48ad923e23ca455c91f11a11b3e48686ce9153242c36744ff918e13fa453c8c509fd12b645d84ac887f22ac21f4875915210fa439c8ad087d21c6453843e864b21d4192486f90e60c92411c87106491fe6437832481c3208c070400b8ff2002a400c80100151ff63fe800a8ff71fec00547f78fee002aa16c05d00b6069aa0ec46b291550060a787ff088a04b29f6c72528392bf61d88afca7931ca4a0053c3896e4f0a158c72705614f1e1b593ec8c3f187c9e453978e524f1a9c7c727271d4e4e02e9396a6e31c949b8485f8e4a217a9bfc72526fd4dce3949372a7031ca49c0412f80ba04ba095c05d025504c602e81308267017409944238802108a03dc05b00f54c8602d93208107016c04147a78e4e1e9a1bfc2f906fd1ebe39387ae8f531c9c3d4412d80ba04b225dc403097501a602c80688e871c943a1473f8e4a1cfa39ec7250e791eb639387ac815f0bf405745ed8e5217b298cc729263117c639485f08bd31ca42f44d158e063452989c729262517ae39485ea8bdf1ca42f744218802108220ec4010839169e20285a683eb0bec0fa407d80b601f2036c05900d94c3e395930e89cb1cac27244ed8e5613b2273c72b09cd13ae39584ea80ff126c03f46e18dc250b24e5c3a7139523e6316939291ab1a242ac88f911f62352a08c13d0142504403354a18bce08daa4fc49308b951fe282947ea93b042ca38949584c20944a04949503c150de02d9436a9371104226853ca9330a749cd48fd853a0d0a46bc8d711f9525e3c88688a92b502402d83df05be0d0c01f807aa9270fc4a47c039291d52461ef82a305d1523e01d8342a91b1904344548b881a52269c5866480d7016423b806aa90f099402b5341864a1b3c9a0886ea90b09741a1407f80b60104153807ea9070d6c1b280cea903066c1a1547f8a061bbaa25d44b090a121c96d547d84ce0d0a41ac857106920be490882ea8f718f431d859f0be151e612f8218a8c7016c286819f28c5202e490880aa8ef100c22e547594f22a3c3de8a86919b233447d8896a8c7518c0965437831650daa2bc75b0f55213ea2b884ea8e70ca41565471806e013a9bcc72526f113a639584e891cb245c472546f86ca013aa36c25b28d70434027490992121b3aa34c0e507860692a33c011042551960088210a8c7003c03e483d91b620f20b7c05902dd51860488fbea8bf3c3ca2ec091204550560729414a8b7089c15654598e5603c4274481f921e207a416c82d28af247c44854558222514e19582aca8a300dc9ba49a78a02269aa27c03700a5020602d8080a89b0f8c1a1873b0fe9512e95e92ab09164a9295ec48108fe4af2836cfa7010e41b2a24c01d08b91df62c7877ca88f1e942b65445821e096c02b54438f3a1a5aa20c4050ddd50fe9b588e8a87b04341a1543b82160142409c881102550e6280879d0b1615b2a19c059286550de0529396a86b016ca19c03700f905a623b805b00d705a403554318e561c9c2b8542f8e561c9c2b3542d86661bac2f5461d8c3a1032a15c16b03d120ce47d88328efb1e742b647718ee21df437743f382c603421f1c3e307e60d0aa13c4430892509617e82fb00414ca69948666a8474ba42c191c2a83f1e743f6541784ce043402a541580a601441b48110a81306440ca8342a7c3087c98548ef88e6008c03393290cc915be46b88ee8ad715bc226856aa79f4b1484480891f894f0e07684e6a74f1c9c1e093c28f571c9c3d54afd8e921c7c3da86810f292be6186810d019d2a369d38af915121ecc5464af98f7e1f2c5864a8595fa2a1458287cf15f14e8e23685b526ad2b46a0a93cf27462b42511c6e50da6133a4d5c32d065206ba4d3c58d0a8122be457843e9347224c45947418e4a1d024b2c9f9022a267a497d417001a016c49781df009e41349c381dd03ae25940ef805d00b200549f08f3f1346033ca04813f1f1216347c58183134e25124d1c381134601c408a8a22934726ac4d153e183ae0174044806322620504922858d248e)) (q (ReplayFast.packedGroup 6 0x1440298227268914ce9b18532ac5f2324297562d82e61ffa994c4732652019ab15c3eb05cd58a60cc81932615589e0a99392ac4b00c420b56238a1a063c2b456218916191ca4b54e589e65392b0fc4792c3b059c3ff561b82ce01a2467c3ef03d120de41b88ceac3320240335617881623342965615894e584eacf88b2ac23062457c948f2a29583e0cd957aac1b01ec14e932cac17118420556098862015ab03c64304ed195632a840ea9a35344a28560589365142b01c03727c158063d687a706521b4c3a055ff8c624dfa33cc6f50e5d19c633884470cf157f63a9855d271d57ee286812eabf315749c786e5261d57de0109425045a0d0a081c0db0372040aafac3b10f2957ce2fb8904abe30aa40ca8080abdf0a5413a55ed89e2118c43955eb885e00f42ef55e98fe61fc4383937eabcf1d4c3ed878cabcb1be439a55e38e9e506aa8ec0432a3957863a48794abbf1bf41a8940cabbb1b4436f84ceabb702dc07f55d9abb22fac5f385f717c95766aec86110c0a3362aeccce10bf63372aebc7cb06a61ccc9f183d0abab192c33a55d38ea61eaaae8c501092e1172ae7c575094d4c963ce9324ab9b1e4468d55cb8b02572635484a68a33129c28c8662ab8f12eca9b55c59096219a424c241109216ea45dc4570ce5212645d8848ab87162ca73543982aa50e2a73c49729cd54d639286348eab19e433987552a691fee14081ed00ce1fec40641978932065c03e55c18efe16442a095bf88ae19ba005c1ed001556f61fa82eaab7721c445854d5814213cca6a55b98506119435886430b6619941028845908a23c2102c1ed040953e60cb94f8ab6f162c2a055b58bc60d0a9aac02d0b6a4d2c9aa840cab67124420f55b18a1a06b29b0c46b26c156be3258696ab5b07b4206884f04e55646a528872a99f0a2432094cf267922be32188af106e2164ac855aba6aa08129b6c27f26d954ae243952aab5323f4ad3c1a100f95646ac88120ab4b190c13f94cf0cc9568e01685b7081d56863218870ab3f190c43a559d8f3a1a42acdd43307865142accc499034650caacbc64304fe09caacac64304e5564e12f8214ab1b11a4ac6840a924f125401e8926ab230024139415d82ba1ffaac7c4690982543cac6c8cd29e9562e1a68730a83b16c4a0e54e983da53a2ac4c84f0819561e235840aaab70284aad55858eba0f043d4550f8056543aac1c499033e50caac0c8c50ed155fe9b1843eaa3f20bca8f5415a82a014299ec5b7267955ee01b88fd261655eaabec3432af70434a38533d8c824cf2a3ec25328f94db6321936caaf313e4abbc48b10e155a601b95692ad9249e20e8927083d23f603e88fd26e955d62189566aae754e40335571854e0aa41a1556f898a54daab6c037288d55ae0d081a3068555a603e9375021a041c47ec3c311f9559e01b9332a9eb15e4a7a556585224dd20acc159014a04c2ab1c0a72ac3137c25d555f813a002406a82ff040d55761068020aab705ec27c8120aab3191c1395493893601f2a40c487292506760ce9480aaaf0434a47555580220852aa9c86d108e091aaa8c4e10975551e2009546aa9f041c1a1554d808e0d0aaa5c0a101791e1623a8785098e150a9a8c64b00ba4d429a0c3bd0565177e24985de8ffb215c3fe437586e60dd49a0554988f21ffaaa3c64b293d5516140806683f307e406055438e1a54a2aa0c0cf0e320342a9fc197093250d2a9ec49b00fe5024a1a553b8b2215029f0c49b27c154e6a07840caa6f193ca9ac64d0ddd54ce050813d20b102fe00d809d04220bfc05f5531850252e632381ed297154bea3f86ef0c9e1172a96c87511a554ae3238874a9df121ca77552986c21d02a93c01b042551de28786ee91c7238c45d85ba8ee71e143b9947f28ee1bbaa92c18b297d548e32388709f2704f47c9550f88d2543aa90c49b2865547e4698556aa3b12549ba551b88525442a8cc0050831545e01b81cd032a0644a8ad30b009d544e23a877f0cdd54462da840caa1f13042055503aa0619baa86c7f50fe61d4c3d7550b87821d743d753fb8b824feaa84c59f0bd5541e220844f0ce5541603e803f0685540e3b18530aa0312bc27354ff906610faa7ec5a90ce553ee3258672a9f312642b654f789e6048a9bdc25705ca5244175829f265a4deaa7ac4f10a594cb6087932ca9e7138c07a54ef8b6a10a4a7754f1913a2242a77c40d0baa224444e8418a9db170c33954e3a9c65392a75c25f009d532601594c8a9d3200444d54e78f3a159aa72c0a1027e048232cc0eb01de008232ac6550a61195e260802b08de196432b8531119a52b2a71c82d295953860078050a9bf07b413954dd912213cc4385351892e4d42a6dc81700ed536601e8020a9af02bc01054d58c8607b4a69c801115d534622087fea99f21c447454cd915e21644008273005e0a4403d54c7a98e09caa65d48f009d5326332938b2959531e42c88ae91031e5c4408936a98b115c34854c387ea0782a60c3f503cd52fe0a69438a97b109402954bb84ca0ba2a5cc29904e552de0f78020a96b0fd417454b390fe24f2a58c1490046019aa57c5e727351df6286877ca95b130420754ab80120812a54c79d0fe1529e084930aa94b235c34354a389e6028409154938baa1062a45c4190d0e235c4515463807a511aa25c25705d5511e12b804ea873) (q (ReplayFast.packedGroup 6 0x24fe07b82ff00ba016402d8b0513d624fc7fc8f11201e41e401180a1027a025423380bb209a20844078067050240ec4bac3eb289524fe58289eb12ea03dc17f805d00b2016c49f8089010e43d48a792430046028409e80bb103a2084995880f112e54cc9e78a2d08e24b0c2c6816b130d28b600b800d00ce0a048fe82570426014c2d48425081a49da4dcc285136711cc033493f9366016402d8beb1f0e01747a38f2d160a27ac4ba835f08b211247cc893f039a074c4c3813f1f8614f4a25965a927f01647da8461005624fc02d8beb1f0e120c02e8f47014235b458289eb01ee0bfc17b845908a226e40c18071279e28b42b6886b078a2974996811502360a7c05d8fcb2a4620724d9c05900ba3d1c7968b0513d6076c4d9858d2df204fc7cc84cb285126ce58289eb03be075402c8fb500b62fac02e8f47279e060c7cc80591f0e26cc02682ea936701640068053136609949bec42d1f8d2c1602c8b05011a02147da4b0580b2016c7888a89812641e24bac35f00b2003402d857312ea04449be93cf13d615f47da8a71810a41e24f5c05900b640947ae89c7811246ca4bac975019205ac2658975019205ac1c38393039a07640d8835f2dfe0c5cb7c89c700a6097c3a196fc938f005c0268213138e18ac3a149c795a2271c9fa8aaf0a462c124e3ca71138e28645448a69160a27ac1d682d1069e5beab7fc70d2df929c62918a71155e272caeb56fd95a21fd44c056f79f6a4f6e83c8087248525d60d8845908920d7c08589750a7a150438c838f0f061d04540898180b2016c9668fcd011242424bac35f2df225d4265899927b60e3c12f96f712d625e416882eb13221294921497586be132c4cc871307120e3c3a196f7130226544ba897912d61bdc1d187d706a60b44b7dc73327c60f32b7cc05900b64b0c7e18089210d5bde02e80590a4a28040318f2d2deb04fc7a34999933214942938ab2933326042918998a803100420184e8829f062c0a794010ffe003c220807cade70f0c028805301de5054086822706855bc602980ef28f941663859376902f060c82c88172c995bbe19e82acaddb0da41a156eb92de4de402756e988620142b73c18b2a415b96185825b04215b8e0f6934eadc31e2437745678a12159ab6fd37703d15b76185825d042157be32395ee8aaf125402192bd083a05dc26a8556adb7025c8cf56d983ea0082345c64703da0a04343885904e51a1602188b70d16235c21e8684adaf00f402956d5811a467ab18c4632c61534601b94d1039a01eab69c29f265956ee22a8020a97f56ec253450f814a52fc28793932da3550426480d0ad9f235c34448ff8d0e216642c88fead9b00f420f56cb8b3e17a2b64c08520cd5b1e07b857303cd5b16220806cad8700dc1308251281201eab60c3eb2855057623b815cad7f02a40c4812cad7b0c4410845df8086177ab5dc16307de0e7ab5cc24d03de0842b5bc0a3020e034ab4cc6472d315ad62e285bf0ddd235603e937502ee0a4446a468b892a22dc45888d7115615642aa817709aa020c21182910ba61a2ab59c1d1257922ee22288baad631204230950f1346572ab57c49b054a1a52a24c05d0a220df4a2456ad8e9a0ecc2a88880ad57170c23c94faad53084c10c81f106261bba9b0c02d26c2226442b856f0b6e11ac0f682830c864d5cb03866905fe0dc43b1839cad4f11b4013840aac6f1354b1b56a5876e0ab2b51c0f109cd5a862e18670ad3f143426f80ad0975576e3c0867089b70f9412a82ea863f0d2caed410581be136a07ec105063e03f2b4ec34d0e655536022954cad37067c09956998f221a12b4bc0e50ad15a5600d80d2ad2709049eb8734ad2318449ec549f8802527a274c0e909d15126a248130ad1f4f44184562589125892b46c78b0f12171ab45c6f70e655a2629a87110f195a1e2b083c70f595a16b429035208216c48215685ad0a16d42db909ead0b419c2d99064ac5b11dcb1655b389d256cc27356458e3a0d6406d882297d73c440478fb497cf59145f585fd17cd5a0e23584611f795a0623684671d0559fe2738422a56b4ad49458427259159f60b5839aacf7037c460565b819a596a071c0e701c60082b3cd6791a8a023c6b25679810e02546d0567782d659d63c1853eacd759a4b355673805659bab38c5b70b663e7ab37c46b0b6210b4206566d9e6a0224800566b9cbe36440448d56acd359a404380951b3959a66b1808f1a85599e7cb808f1e15599642196639022019ab30c5bd28fd597e0768020acbb1794211565b8e320c5ab2ccf01011e3caab2bd6571f1e3c640478fbcacaf595c925808920a9595e04a8087210159560758020aca73de42db8fdeaca359447dd84611f3d5946236846724f9593e963908b011e4952b26c031091201dab25c08720b958ee015960a97cb58ec5f2558b8df2562ab24c91512012e463028b90ac8f21dc49156458c2e18046704c098bfe185430c8c08ac871ca43938690ac8310ac2149276ac7f18849cb563d885a10ac936563bac7658f430c860b180958f6b1d8c0d0c26349ab1dc6150c36183c6014be597ca58ec66d861119c558ee306861719b92f965f48beb0c122f92b1cc641090221c2b1bc1770ad158d60a084f3024158ce45988932a1d58c6278847f10e9151601884188a7f14fc222854481df03bc0728050a68b) (ReplayFast.packedGroup 6 0xa0c02c82811f9106fe02c883b1ef63dfc3578265241d06ae00689df00ba005c02d8213135606fc44481ab13792226505805d00b2016c444883b1ea63c1c0bc8f3c9113282c4fa8281111206d41c6898a837f282c101801704264e944d58a7b05c206fc42d89bd03760a04444c05910d70a0c7b2485b80ba016ca3441bf9416005c109805900b620ec7a98f07011a06fa41dc05b04da0214142904284db0a148bd418780ce20444218204823313cc490400d941604640c3883b001a0a149ef400d801a09b241dc00d0232061c50581bf04db2b142528ae084471be4b4e41bf80b23dc41418fbc830f005c08dc257042504665058203002e4e944b2821680e724c4af040618d021f0c3a795f4801b005c5058203001a084c4d593a503be0baa006cae11416080c03083eb1416080c5708061001a0b9a030c05900b6595c142893e801b251c53d89cb137a2b8450582030362016c113806115da1f0c0398add001a0ad433d8945068e0d4c1a88a4b15ca255c313870d26ed003610181b1001a0ce41de8a6107a6220c43b89312bc64fc408a85470aa6262c55d81db09d6106c028407395c22bb43e1845b08a2016c2e9867d0d220ad41de8a610e9e06fc1e9406194f6016c1e282b50d1e2b74030834706a6292c57287df2a850186505886b14c226f4570805d00b201844ab81db1316018c032c1151e8d01860d88a7b10d629844e58203079a221c48a872105e226f44a080f701b60784411822300c2197c57485392bce1c1c3888ae5154a1f54b4540619112216c441883b0232018403281b100ba016c0b581630236420496990fd22ae01cc27980a104d9046e030806500b2016c044849d2cda06140c380a109f209b208cc05d00b2016c78c8f4d051e3ef40b180730232046c24f8f35005209b24a3cae11416080c0d8805b03ae07540e88a7b12ae262c1a88063127e0b9c11383c3056a19ec4a28aed10d64c9c1cd494580ba0ea43e183d5110624c43ca87470e9e0dfc530493f80b2016c9d296571f0a097c3588f8c924b3f9c1418f7e919f1d2ca0d4829878a1eb23cbc7490f2d1cde1de869684ef550c9c4821484070af416882cd146229ec9c389de82070c944018102838b016c84780591f96022496541bf910624c43ca40ff8052535207ec0fd026a2594101805915aa0e344928a1913f60e8c07f8f5d2a46058c50a83610e1a1d0c18b81bf249e3e1a0dfc96501fa0e344fd82dd142103fe49f896501fa251c1c681c713f503f64b2896b01fa0e3c0df80fd0712259402c805d04063d1c49f8947140e27ec4fc8351038a4e8c08a83a31f9a0f444cf8783110e220c7e18829126204fc29280ff1402036406e8a05275e12bc50e84e70a8e4fc20dfc0fd12ca080c49f805904ee1cdc7ae8947037e27ea39bc1b10712259402c805d04063d1c49f894713f627e41a881150746267c99388cf1f9a0f443c087e5110e3f245088a151f6a24543588736919f1ec4aa1940284ef0e3c07ec27712ca016402e82031e8e24fc4678fcd132225142c88fc3027e251c46781b112ca27ec02c805b04060d445f583d7278203f24a2c05900ba080c7a3805b1e2224fc7ae813b02f23f0ca69942d135e06fc4a2499180b2080c02e8f471f9a259449f83810fd60fbc50c8947142a27e47ae83590de61d2c09d87330ed6245e4628912919f25943d8954314324f9c50a427780b201741018f4708b211242a08fc3027e04ec4cc8f2d1eba1c64186820300b2259449f8277119e3f3213bc91704ee2b424b2c059040625947e482831ee609fc4c88f8692cb50a4aa1820300b23f344b28f2d00ba3d1c22d84490cea0e3c1c9878b137204fc7e14991927e2c124b2c059040656dc7e4896508b6112433a942907260e3c4c88fccab6f0a0c1888f72960b0034a234965840601645828f5d127e04d41888f73050609ec7e48f8707d650a4aa181e903c256dc3c58964ab6f01641018d6d127e0bdc00685932a5358a402755238de6575a13bc38f04ed534e22c84490f0656da9f8c74f0f2d2c260bf915e96032c0458453cd86ba1c5c1078316932325e44c887d52a8626528e1c70d23854e8e3d887d10fae286450a87132a51470e1b0874295ab0e4c4b54925870e27e213bd3cd1429080e49f800d00b609dc492820304fa0a0482694472075249601180251ff20c4481d420380b609dc49f800d15aa013c11c892505fe019c408884320f202548269447207607b41014ad588da417a13bc087011209dc1409243127e0034a2391fc93734fc44ca42778112021c921893f001a013c11c8089124a0bfca2391fd011202140f68025040620fc421936b1022019c4dc843708e209dc1b889eb2df24b241f5878b2cf92a8614093a293570034027492580ba2b5449281412df126064c09121028247024c0c139028e4572492c92513d604e4a694925a3861c6409a893f00ba016c49281e903c214d42c6859113561d044b2ca8513012496550813512ca24fc22c8449124a15024b2c38103ae534c0318964a9a7017456ac05b15a9470e49f8135002a0344550c05d00b62a8409e8ad5a01e02248a74aa180b63fe404490f4927f24fc58291c29333266456a8529154150a622d844927eb1e0433a51c3821627aa136c26d04de534a52eca5d204a05ec8444a5d830605e48e14a2d8b023f324c3c78b0ce9)))) (q (q (ReplayFast.packedGroup 6 0x254179846d004e3ac46f48ee7028220cc407827d00cd0bce04d8dfd1cc602540a8818b11b64af417a82f308da009c1fd8eb11d6a3a6c278943504fa121424d94cd0c8e3b0a6fecdfd012a02447054ef188da009c1439665269537f604d8dfd0126397275dc51128ed39ee01b943a9c971114adf4e35803e0842713c59303c9388e24c80829c370c2c10c4df78882113c33b4dc1872e05441bf46e38da61b8c2e64daf80864af469e84229b475024a824d418b32150269fc64d0bd534f639580f1068534ee1cb8127073d34b63c095d299371ca4a9a4c09aa9e532a04dc09b1afa368a574c4750f1605ac4d34aa18baa15eca7784a7111722b445848558916525a190c6a30f2234b218cc03700b6595498542ed90ae598a13cc70f0b99026e73d82b71afa0c64190846d004e2ba413c885503620fac9f3809b05ce512c128826110360a8444583cd05da4af475d8e351d3610a455042ed85da0bc40c594090da21b6c36e8c0906fe173464d4279ac0600dc23a878b0ce219d42d4844f0c7e4dd4148937305e20bcc75d827910a6225420684250852107c74d485595d239ec23688550882113c24a84990cea388c7058eb11d363ad43b18647028e15e427889f92c5d21565748e7b10a932361f282ea981334f42da8d4090ab00dc9ba829100fa0f0c17682f105e6388c69f8e0b1d62191c0a3827910a6215440f883318123b9c6e0960f1bd12ba673d80370126388c5748e1b1a7610b423a878b154219d46fb844f04ae01f49ba82eb07860a4414e83ed07ca389a574ce7b1c4600dc17682f105de0fac9f382e72896094413082a11b5e5024996807d292a110422781630ce619d49e6878115d23bdc6464daf9a7a35042168aa09a770bb470d8d3b085a36bc5508df72ace55a424a843095430bcc1778aa09c47580c7788e2307d6512c72585b52a3536be709933d1b5d39ee13282e505420a7414882eb27ce0fb41f282652c0600dc17682f105e611b40138e231c4e34fc70583430c8e09e44298857103e2044a918dc11cf6050c758806727460a0471a5523820e51c2713c2ed05e20bcc04984811c4e34ec354864704f20d0c42888f50d121e4470c84992b4d388e76180931c453bde35286a91ded546e17982ef08da3b0c7788e4b085a0a049ab54f781ca0442a79c31104313be60768ef893d700b44f5450f829a143a3fdc0250ff5538e01594e2a99311bca64439ba7e60e6a1e8c7cb07a153be2459698a9ab1194b1c54d388ea5702a5bc47f2bd952c624095caa70f00b4a774657887a195a604c02b270d26f61a689bc933304d44cc48898f8e22225f3cc0917cd4b4e016951a808b0114a7944ad88d64b4a1ffc3ff095952b601594ac923f0bbc48f49058bea24120dfc34d037d15162448544a7e30ebc9f854a789265972a51c46d2d0552262c89676a90311acad15469869a5792a20c3af2bc550b624d95f0a85311c4a58477d831e1df2a10c13f294524362fd890ca83b11aca44840ca8071f949f653c786be596a9e1c72b278536b638493c6903b20746d653e9889e19d24c3c475130d4f9e1f582eaa7bf10a4a4053a388ea09942e1821929f6084c0f781f10ce21dfc9e0801127454f0621785f12a8618d29d1d3a300a94ebe07281aca74b0754b1353a3a7da18f29ccc3b70565198e0c481e08a3b14743314e7b898239ea99ec0270292543c9cc93869dcf05047734ef981d21384b684ee785ea0bc4a7b4d7d81123aaa56ccad90d21207640e8d7c9d2f06341ef81e49cf70bd41778023029203026eac5010b1a14f240ec81d267a39ea40ecec3103a3a5c6ea93a300d13a5e0158e96903b2074017938d1df201b40348e9708ee04d4773816d1baa4e1c41088972cde543c7788425268d207617a82f300da01a474b8477026a0fec77387f7103a4e1c6ea93a382c20234711538785ea0bbc26080c09afb35f40448ec2a67b023c76152d385124cf28abc50702be150a87ec46109021a94a8d90439346129a5f5c1452b1d2c160a88379031a04aa576caed00a2529c0294aed807600e4996930b00ad2ba61c2838b03c12b9605088991122225c42b8871104209e408b80bc8a1b063c2868ae182a204b256ec16d0ffd2b56085944695a30f0c1564ac58b86084a55dc36d0e812a960ca947c94f7175430e4a61884e4d7a525c44d00f928c64208852943b122cac84a19818e008250ac0ed084514be278852e9417100ca204a05826e556a500c1372a9527ee385873c93f30ff4278848510e127d634a8693078e19442b087aa93d756ac20649df895e13924e5c3fb28391a6621594808d271a642278692937b06fc9e8958a9373029409549af8802011ca5b49ab81d204421cdc7ad274e0eec1cd499f8e961daa4b2c6fb12c92416110867f1209264637a861113170d5c39849658cc21d2c3b4495786b25a2a4a3c67b0f29114622d845100b65084157494581e206ba4a0c87710c124fe1de82aa911b1c2caff48898de6185c398485b843a090241dc6ff060d0f461a986f30e960f444468768838b112433941bf8df20c120d5c7e706ce4d32006c44908b619cc00681ab037e29ec41d81bb038e26f44ab885b038920ee00689ea838b2b84518845b08a206ec0e589bd158a4fa457686970d020712101cf191eca02347de41bf81fa005c505821704064e941f68ae1037e) (ReplayFast.packedGroup 6 0x51cc0889743006e016cb9f5473865651caba7d6c528a15d3608883292e735ce40d4574b8936548403f959b01ca06a4a36973982ba494c86e8beb24a15c0604b8b15006e016c24c95832b32569ca19945102ee5ce4b8082ad045a01a4036844301895d262db95aaae7300dc03f962d2e920434b9c8342ae9344cc928882d21b95d1ea2a973f81925cceb5c82acadff126403f943302ee5664ac191331cca5a64b7f90dca8ab1264a2895a72b325152b90c49928a250ccad39599006e016cb1780c92e655c36a27803709325144b909344962b025c01b8051086253ac58a869f2e7e5c34a28573f89364962acec4552b392c5601b8051009e18bca75805b2e7e5d0458a57458152008258ad73108c2478c9af85b7112a2c5445a81c9094d5d0eb62959aae831264acc95a728f95cfea128e2b0b6e2b8a9ebd3d70e615cf6156807aae7700b42db828928395ce6a138adc8193043406480c72e6f1ffc22195f6ae6b0bdcb99c2fb04295cc623e847f24795cbea28972b044e0cb4134572d894e583c92ec58324b94aee35c847b08fa11fca28970f25755caeacd81a928655c8601b97212e53509c0365725ae4a471aa36c03728da5c9e0aa94270ffd5c9604b9256ae47543c975572189325664ad3971e89b300b4a88417d8412008407cc44300d9038608380a301a1027e04f803301f205f426c80e0ae3f096c1268342ae3b0a44b845719ae323e1ab8dc15702615c6604b8f5cad3358bca369698ae2f3f2c7e28f470c823a6ab8ac0e506855c4e2ea8cdeae23041c05180f4ae1f0a449b6570d8522478cb85d35f1132215cb84c6430506537ab83d04308114db62d8864304fe4db4001941cadf74d7c01685b71cb22262ad5c641283950fe2ef95ab287e5bec92b57058d621a7c93356fba87e5a0c24a943302ee10048919629085e5becb81d5832e03437489996ff905a58b492856fba30e5bec3589254adfb056c03456fb88c2495492990dd2c1e00acb7cc8b3112659baadac1ef2d7950feada943ead33548c0d4543f812e471a9b6d36d287e565aadac4950802448cb14842f2b6a5a0e0b68068ace715f4a1155b5812e56d444c856f26da4712adad1c52ce642faa0bc42f282e56d420f55abab563e1ab07c47f0afa129aad5d5ab2c1d58be01b81a12d3151b601b946d033956ae20091232d062264ad5842f124d56aead5966f00064db4474936b2c5e565ab41d6832da310bcb4ec4012246249ab4cd46d06854c561549314ad0715bc9b695ab812e3d8a704c4952b55177e2ef8eaf0e561ca421280370842109c70480971cb53966144856f0c863964b3bc27f267559b674e84291d79396642b8843040a0b14a6f45df8bbe3ab421396651cb2025c7035665806e016cb31c401284950e614a8688a643029402d8443088a0084a1c81ef0339177e21285df2d8a58a22efc5df1f69068e15481a32641049624c80370249469e1448643234d533e1fd94ceacbb53544585485849e5212b2ad527042604cc00f83bd2bed469eb2e96548bbf109c2ef9239012e469a9cdc5e1273512b614a827f09595976a1f94deacb713e4a7f8a04a35705148d554f5814a055c06751ab898253d22efc5df235512b697f943f095959562db82890cc9177e24a84250086107c2f185df15a34af4568951cac5f0a44a8e560f812e3d928d5d60f088212548d5806d2c7146ae21691ab012e5012b07d60f084a58bcb1496399f7610a47d3562f884a10b42138faf2c5300dca1996f328a1583e212892682b3141c0ac512380b600dca12408185420204853c3b905cd20ae41590a70286052489150a79056429c85855ff84320e3c17555f185ee0bec10b55eda2e216d48dc40ad9bbe04c4056953691b704d40a0814711b6375aad3c03f2b4d57961408e36abc747fc97f92d4abaf0c440b195cb87d60e7aae0c44508ae19d2adbc043257a064447e55ab8e521cac0218422ab47062c0975591895e1322ac7c067281e102aabbc28123f5556e150819500f5556618c8056905b543c41694e4a5fb120423f92fcaa9f0a04726426387e2098c1755535821651c2a97c78b0ce1546e8be86a922fd5416a87940f285146be240847d235d475e2ba858123ad47668ec917d29df16d4a66c1ed13d5525e85f950f2381525618c951d05420a7495e8495080200dc02d952328e25094086957b1a7a4fa6394842286330984132951d05420a7495e84950802580c01b805b284a34f421187290ba20c628d5c42d084e46aa9a5c037267b10c402951d1a2ea474497fc1ed2ab145e623a952e9def11049f44ee789021a942534ec3850245e275ac28123f93ac614092029d5711fc74dc4f910e139b627886472aed398e12a8e1a9cbb13cc27891529caf126401b95a89c1700dc9a34dfd85ee0be41ce4ddf85fa0be40984d8f81d603940674d7da2ea050488c49a78afa161c97f48df80fa066c47e4833893204960cf807c813735f40928d9b013635f409280951b1d0bd60a9818b2726003c03e42f384b6013a092c125012a3aaa092c09b1bfa0bcc3c5847502d6269c73682f505e211b40138e5d11be377c27c8833024a05dca1a8de9889e261a419c47f07f620c4419882f112a10fc469863f0cee16a42068425084e12842ab8e5691bf05ac3c584750a0e062c46f9157025a50d40568df70e2a133a179c09b1cc6)) (q (ReplayFast.packedGroup 6 0x191c6fac1ed298d35d66fa8ee3284e20b44738dd09adf1184673c5b504f653320b2c0c502ca109421684271ada35a47e38fa9006e335624a841f257a178c0ca8191176751f4996805690eb21d447a416582ca3e1a4efc47f2b9d0ac63ee82b0861b062cb134165818a00dca9f8fc90d7205944ef8d6f19ce0c34a9a943b1ada2ecc133953d1ae92ece35c938b086250fca8e49df82ca3f2435c80c52a7e00dc1798d73021635b45d9825f00a610bc4ef8d692a79277e454830d88c23cb47e28fc328a6543a0b2c0c519aa05940858d6d061a0bf417b80ce861b031466a810b006e50eca9a81652a7e0c341338253085e502403d81e1076e51f4b8889df01c10c3606281650862547495e822728120c341b180d703d214d41cf4cd59f921ae401b846119aa515424d93750522469c7b954558d7235d67e596291ee5339e35c843b08fe5cec7bb4cd59ad22ecc062803704be014c217816b2a7e35cc6b6810905e63f2435c846100b654f44548cd5286a01ec225844d19ce4cb4afb81ef046635d42b98591094e22cc47596b92a8618d42d496769aeb526c10987150966133a673c46107f60f6c1de81e52b4615cc253971711613356062953f1ae635b401b82f31766097c0298fc90d72074ca0481d503de3f14109862b17f633543c187f497f72fec16b8cb899ab15ec7e64bb39ada35a40628d73021200dc1798fc90d7254fc9b684eb086235d40298cd5049a5c7ca04807b17660f142a98ce6a6db016c20084952a3a4af40ca94092bee08cc920d3c3084535ce01b82f32482013c20084951c124af41269123032a368a179c10f05e535be2308d531ae64db46b754538aea410a9c5c4611ef23f447ec936da6be15d423f90429aeb54fc7d6847d2a7e35d47988fad1ae63f64015953d294a3f6a990c0372a6a042c126825b2482502495e513b88d610349c586689c6f028c0104d8f8c82121c4384b1587761eb256ec69f0c8216dc141941c914f15d4278961482ab055403446cf914e1b3a4fcc64313f114cea8784c1028a14cc44b48e38bce108a2efc4c1238108b6321827f0ccd05f6320866682df1e8c3b040c98b3a238c2ed40c5818a3abc06285df019205bc0be833f06760ab4ba7417daa4205dcb168e6b00d205b40ad8dbb105a378a0b7c0971c2103260628d51012e3562062c0c9248603242ef8b152dde05bc062817d0d421904b9d91fc82fb11acb7d9206818b03140b7974f28da00dca7594730222525ca36803729d6097ca3981112b320ab411696bc818b05bc56e80c52e9e0a440be4adda37a46e414a96fe818b03140b7974f052238dcb62946d2b36514c99041a1880210c2062c49928a2569cacc816f006e016c156832b044e08b4027811126961004062806882fb5bfc9b686a125c105be0d0817d02de363c8d9416f8936566c03f9521006e016c0b7913b15ba110ca13959728aa51f4a35559781d6565cb6c513b806e44ec08394ea9b1f0684b1692c521ea2fac961417dac0a0a440be96ff237105f6b0282912e02068403f9521093638dc0be8d8f02aa029457c819c9b1f5cacb97952282fb581414897010936566c03f9521006e016c89d969901d605f40b68d8e9c6f5c34b7f92d917d658b496841a1ac0a126cacd807f2a4211acb81970f2c5e0684b7d8e36834354840d0849b2b3601fc01b83432e8251aab17c49b2b3601fca90825f2c5e0becb5e570f83420a4401b97012c5e0d0c086804f047211ac13f936d0d66480c0f68e7ca6db11ac8d3936d24055c36b7f90faae07560ca9081772c5a43d48a7882d25855c0675e96ff8d664db2b77c0c91f6952962ea85b10d421904235840d283a187444c82b9294950fe359970e962b4b24064c5df287e5c64b9280c9162a461aacec4f329a92c5606486b9162a5674b77565dacba129ab77d173239258a6320973aab3b2c5435c80c908c2581414891a722e5565e37486d5099205b4070545583525c9c1a14b15819200dc9208b152e9e5154a39946d0222525eb629321806e566cb9582ad02aa0ccc99087fea8db0ce4b775455806e016c24c95992b4e5d1a58ac03724821ae423096052a420a440728b1504be515489d811106be09fca3685a90431515635c8b1504be548401b924101ca5814148807f08c2515408897210b5209fca36545584be581401b9241021a0d7c148806d042211dc0f594552b2d51b63219677283a23a4001936b2b2d51564298895292d2c56b028291093610c458a9628a4830144a7584309cfb16dc4f54e1da0864d7a58ad36d1c39032604b8b152e021a7c0648e7d021a041c73292590936548403f819d2e5539f604b8b152e021a7c0648e7ca277126ca90807f28da5caa73ed25909365484acd80e52e710326b80869f0d6a2c5404b846107f61264ac195992b4e5144148970d019239f40b7810d1cca0d0c153864323d6490489d926303da0a0c23e84f3298d39f624c943302ee5c0a064c49928a2569cacc803700b6097ca2a80c92e66097ca2784992866566401b805b00fe5a64b9094251cfa1884ace5455adfe5152b96c79d0b161fcab86c4312e195c0658a809708c20fecb8097312e7a5d0cb9b962d2e5a22cc458889326be479c8f291eb09e25352b9bc03700b65814a9080e503525d340aa80a5021a5cdab9ec0372e965cfc19c833d01ca5cf2b9fd74b2e9e) (q (ReplayFast.packedGroup 6 0x199295bcebb02654abe83c842720dd4aae21796d6a4c7042c9cf525fa65a532a90dc3f52895469e2db935f1132210c42b90f1ae3a0ba411c82049dc318f431d859f0b9d3a6e013814909825324a148655887a203c9b1880d112a11ac32a4e65804e14ec2a084bd026a563a186c50702be1502062c31129e9000e0629257018a000c2369243061a478c2db828d006e3994212842d084e495491c84952bd6107c92c85d30d3e1204320866511d222b4ab286869ccb0a342db8037004e457c9af92591132126c42b8e9a861b000c14280c524860c34212842d1dc24952186c0c5000643c486e950524a2469c7338e65248611b401383fb2a7e3bec92992590c82457c4e5915d0b524954899825f2a4e0c328d3d169248543c687880c52486000c8b4c093230d459e95e81912209457e34f95aaa29b190c4e550f1821635ca766c0670b5254e2062cecd018a4b22257d71109ca12bc256c16301c10316878953f1d9a000c236802705164b148a680c521ea457c256849b286a05dc0c593b3229d12b68fe84ad2595457e7568eaf1ae63bec08492cb220a190435092a1283a10a42128ee1258d03167568eaf006e4c84a1d84250189453676690f12a7e4b147568eaf00060a2c01b846d004e0fec02d85a90b6216dc96391fd04be53ac1798efb2642042496590f50c824534a1a807b089a4574b2a914ea2bb04f4abc9618a29b00dc179825f281244e60f78212a22b43ec8aa93b325b1441601b82f32a7e1004704912326d943ce2db9170a1e33b3400190e3812246ca297c5790a5d3bee01b82f32a793bbe97b85b524213bb60b896749d375c749ba4485890a3a6a322c64525c13b8601b932e9dbf0bdc0694edd8b6e16c4901464588524aaa27bc64509ee21c276dc70f0b9d39c62408e709daf05ac29f4ed586b60d0a767ce6f1bc24ecc6dc49eb8b6a27aa4e5c6b113953b3604a80029d9705dc4904ea589e6538a50ec4f914393a8e0218495083e54741198ad09ce7126c735c18b2869031623596fb23f9000e062961b0005249e2c68501121d000e0018fb482d300dc03d41658d1e18d2001c0c502ca000c213953f1cd610940a781691ce6016c01b943b1d461004a1289269d4711841fd92b1255e4adc8a690f10aea567446481609ce7109495a8ed5124d20de0b0883729c939c632086869cd7109c21280372a42014408781cd0ffe509ca9e89271d4137be34f97489aeb4e141bf48a78aea10eea8788cd02c1105e0bb92bc845b190ca0e416189e6130409f852c800703140b28161045a54fc035814f0006494492984170d3e496220bc46107f6277c45891332b3a4962001c14f082e54fc35c88a725e6457c240829509e6000a20bc14f00d610ec1fd84610d723b34a9f92fd006e4bb4765915d0c8213e413f84ad052a3aacacf94c7241622c444f88f5000a35cc17984a7291a04249b6854b082e4aba21dc06b2a7e4ba2116c16124ae01aca9f92eb25e215d423f8461045a129c35692f8845b11841fd88b11cda4be20b0c161087608b2473c2912e1510eea16807f006e54840c8843b00d635d445386b109e211fcb028291093611841fd8643296e21c442b88912e12543c6f790dd11ce54d422394272c8651f26f7ce731cea4384990920e9aeb39ac734932d1d525154027443baa7e00dc7388e6f265a3aa46b9804f24ca479c11c938a845b01aca9096e724c205dc89c882d2d06438a0b0c1611ae9000e13f86430d7211841fd959f10e2531c45988e91122000c25394530459058635c807f285a00dc035952103220584453843b1d9a3b2c75448a788fe11841fd88a69b97584c4ef443bac0a0a44035843b2dfe3b7a21dc06b2c0a0a44770807f285a4cb46b986b908c2469a0b0d5210322581414880372a7e01fca16816108fa10ecaf58ea51d463aa221dc6b908765ceca9f8037257650fc704936d05e65bfc90d4161a85a01fc01b953f00d65814148952103223b5c0bb96e708c20fec0b08ecf1d52509c6f7827f0ffe13cc09a88ae82c350b403f80372a7e01acb0282912a42064476b81772dce1ae423083fb287e459c41684f31b9610c4704936d265a013c1b196150ae607a40b091049b9754fc01b807f285a50ec0288dcb26593b5e76e8edb25f63aa6996947d009d35d603f942d093611841fd803700d65814a9096e7052205dc0c88d7524be3bb423f84f11d521b0435f8ed71dde35cc027947d2c86392431f827b1be93bbe99681d503a61c9439387f31df53b5e01b806b2dce54840bb8d75032254fc03f942d26123bbc8b483e3265a0d0c416804f00a244541ae843102c2035c06793852a0212cc1bf94a70ee20e62754d25f08c23bb42ba847f285a129c45988932e463b5c93195eb1d5243cca3e9534a4c71184776847f24be15d425388b311265c8c76b80372a7e01fca1692631c124db499682f3009e08e49088d6f25ed498e01b90f3086250ea76bc03700fe50b42088ed722120d0ca9a943b243b099c2184eed806e54fc03f942d1dda4cb41a18d73009e487411c826719ce4c0a92fc03700fe50b4772932d068635cc02792170472099c6b79300a477497c91d85d524c5515611c8e6b1cd2497cb8f938b23c9514e291960aa42b1cac393856a9dc35bfc77051a7adfe469c90a5167adfe459aa1fd6ff1dd14e2e01695b8a5f75bfc97d4ee3852a) (ReplayFast.packedGroup 6 0x1d6002803726ce01d4a8e8207045b095c99e4207800a4d9cb018027050a081c1fa8e9704ea190c8d389cb243d081e1428005006e01d403d818b02ee4d9cb01953f045a009c23682071ca235cc2068efd260a45ac44896c309f24caca9a8f93222d01d69b380050ea2001414893672c0608b458283f500ea09d61429367000a580c0138e9704e901d600282852c064d9c148802708da3a5c03a840d1132215c8a68668960b009c2368207081a226442b9207050a3a6c5824e519d9239446f78efea44305440f05207ae12488a768d50d2bd24dfc36987ae960b2c149104e9b8c8216c434d941c9d2f1904116802708da35cc1fa94a5081a507444c869b1086215ca5d4d738c82081c8af953928392c169af88f1909e4bfa334d709243d08b69b38005045a19a421288eda61222b601b955b2c061254704951d2ab2107c14e86e1265919a6142822d26ce0014b018751004e11b476e94b4845b1ad49b380050ca6221433482852c0608b421895670b9601d466d422d800a580c35a9367004e4af40c8910500ea08b2442c425085a21fe9598ed31da21254aac810f2b6d19a69b380050cd21d46ab38d73086204248824669a6ce190401382850a42272ca35451f86ae5a4a0bec767004e11b41fd86410d3a05f499488e911da21c444a851f2b0d179e2128e0b000913fe96284272561103e1f582e084eb469c90342378af6129a103c5b70b6248820c3c46d2852503ca56407790c6221203ac5b70b62487a002c07700ea001499d8425040e4ccca229349007208da03ac07700ea09d476e91fd259a061c35792c6830f0a14013846d09fe08e40c3933b09fe098400293090926109401e841f0bce1ca420e943b050a04d475690f51d3604f4961914f0a0e5afc985840f1d2e16349e144ffa6764c2421296d6881f3ab487a8343027a2c148a7427580ee001499d8425290e4d24084810f046f0994a488eaf1d5a0d0ca47936d046d045e0b5839880ef4cec21695012676001404495eb255d001603b92cb00ee001499d8117040f10949769308822f01dc03a92cd0d3a01d499d800500ee4b34968848f0c820a14013846d07f6081c2d4866511d223b4478936b115a21c444a8813081e019c255851f053209d442a948d0ea2045c27f887f2881081e002933b04b21094a33933280ef5374002c20725960fec236802700ea0a1410394af000a1904142807508da41e403b86650d3a4b3203bc66911d1001632090392412123c34e82990cca23a4478881526d622b443888132b2a09d442a8067000a0dc408b9201026a01dc89481772bf552be10385b723f9081ea7a933b085a0a14013846d040e0facab292bb11d223b49b58841011252baab2c65301125a12103d33b050a1094013846d2aca16dc95d88ed11e2210444a8813081e019c04481ed28da081c05c8ff8aacb022481d40c3912e208406155398d361a7497155018112422aa7ac089211d538e27c94ff2a65537699d808925a1532612c92aa884300f4210533b92ea4ceaa61d4dd2a1d5306aa684e30845526e085825728ca511a99dc07526ce526c142808907d6529499d802708da103444c8857108643c4904533b804e11b4a52840d113215bc142933b004e11b4206889910ae210c1f594bba1e2483aa5ac40d113215bc29092e126771abc99d54a58b6e16c4907549ba6ce194c03a802708da5a1420688990ade210c42b83eb296a526ca5254b5a67652bc35790f1208952be8789040a94b0a3481c549b80ea4d9ca4d802708da194cb42840d113215bc142933aa9371ac435a90a0a92f0c44a395481871204c2a39d30d2d7951b60859486a8ab16dc116545395f2523a9b3c26527cd4bce35a84a682fb1a740be48ef8dca133a290c69d2b5501d697e80750a420a34477842d084a4c248fe92ed807a4cca477c425256600f4999920e8a4301d497e92ed0caa10b42d883f5084a514c98491fd1d5a3abc01e943b21ea14849b381092b7a57a4985879f078e4b2c0f286410d3623ba290d0f5004e11b41fd858f0b224b1496192f3091a50a40a484c10a414d9e02b826104a200f41fa802708da07a4a6095e9026a515403392cb1022190434d856f26cd4ace98484272565195604492c68a431954290546b8b6e483aa2ac3c709261e7420e80f109ce1bb469e5453884a095c029803d01124c269638429254123be09a88eea5db4bf403a908b085a41e2968c42504ae014c01e92ae8fe71c9439387f2a4374b44a8290fa80eb4bf490d92ed050a009c23683fb01123b7420693090b1e1644961889910ae190c2908075091a5c249005309804e11b476e840d1136204c033813507ea07a40859309258650fea8290f4a613009c2368edd081a226c4098067026a4c22976c285004e11b4329921b25fa5a14206889b10260fd4033813525da36746d0943f0b2241eca8281411fee403408580a5160a5844a61543f826a07a40858ff72a0a4c2483d52ed804e11b432992fd2d0a103444c8857108645349769040a76b00f4218539f9ffe541484a53098f064c22990d32103d14e2e14f94aea6134c2429f536da9224ed2990c0e503c94c2682c87f4a5fb0fd497dc26505d54bcea4092c3098243d2978c3f511ce52ea334d36b2a61148644c8891113615bc43888130cd2148403352ed8c86537c1028291047252d295dc6410d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bfa3bbc7772dc1526e099812d07060baaa40c4251c15269e2c189a6a83b1614967540f8286051c87b53bda36a46dc73691bca73f1b6c9de5301806e4c02981d2cb25fe47f2980c07b19c70ba40728365022123b6476842d08520a048fb48ed9d62109cabb487f884a21fc2f9842d11d921fe212936710fd2dce98393031cda4c025b8c16306220e525b7cb7116de17f45b94be997ce338c66f860517d14e1e38a84c90dd2173290dd3910dd2133a84fd5b10261410626092ea9cc700c49c342558432549ca40424b84aa092c1a140e181c2398c84f9041243641047318ec11cc6410404483eb28963ac2820ce6320fe398c049902b07d6398c070909f273e512c820521b8112486a8a6d50f112e4d8c41084c1105a02840b081772d8e02f284fd14d1cc6427c76043bd877a59f28a6ce63213e4534815509f81c2445c84f53ed881a16a4338511782d60fac3c5839f2a5e4f349f3509f9cc605f4a4d909e9cc751140708e6326ce445c0448085203619548b891b50502541288bd3671cc60994a2293a3011202148b8828108ea009c4c3878b05ca18fc22b8933052244069b594dea037022404290bc9cc75114070901b26ce4fb48808e632a0a024c8135101a6ce1954880501ba88a0384013846d2a5e16a4206889b1026226442b93a304ca4d9c4c3863f27da4404033814305ca507480d5101a2020a0488b53ed9fee024c7f64da9abee08c41a1465584b2170caff96a0898b0cac26240e181c236a432a4ec1811202148dc4da981c2022404293672365369e338867329f60bac172864d03564c6431a4d89a7da06ac0f444c586520ad2070cec1288a131483f8093205651146c48ec1098a36a46d3810b02c60fac8af94b503c2095c17383c32616028c07081932a8213242c986e90b9a576a6c4cec1288a131483f8d89012640aa6c4c78b02e2575ca0744c5a6ce1314132846d004e0b9417583ed07b20f9460485a9081a226c44a8813116a019ca7a809329ba36246c391baa9eb408c0a3907aa9bb024c6c48d87204e40c44a094b1205d302664d86710f0e0e3c0d583910c6a08cca6e84c90dda3022a6ec0e101aa0bf41a144c584ca11d4a9781710f16261cae082e505d616f42e08dfd0a86575432783d9098a1bbca5dc33f056952d60b183eb03d1365e6cb8d990ddd52be337946b88ae150aa22d46b2889526e04492dea8d705f404492c8a88b05f4846541d8522537a582d6431609503e3c5952f130e570432687850b990536052814d019d41061409040a78314242b850f3850235f2724c2811c913b0687980851d814ed614092169d8343cc76080892372457c12b8eb0a7371e043f7515f8216015c9da804e9d8309940be80891d82457c9f39393850245c28ddc10729953b068dd8ebf1d82058c08583eb05c2013c0f0800f007600e41e18af906854dfe9b68581050245fa9b6c28122e9481e140917aa1e743cc8a6826502fa024c840915f050240e28afc5c329e543ce879902b05024104188949aa2770274b1a511f809e50dc17550f382fa43cc13293e722030a0480d50f384ca53ccb5e85c300222b54816451b8a3621c2878c78b08ea19da76fc28123fd3b7636f84c89d9b014caab80569cc73fdca82907a9623550c3a0870904292c161a1894105d22a261dd8696938f09949554941853e447a442c2fd1dbd05f63298005110a271c0be828504ae3b349824885804e11b40028285138e05f444289411dba103444d881300ce04d40a181bd1dba194c2e58c2d1622013495890f29283580c8dc8e9b23792216049913a82fb271cb01828508da009c0be8a891282487c58285a9081a226c40980670286221487f8521220122164a08265050a2212582c9c721e22506013846d050a05f4731840d1136204c03381430272250458250f3a6c2433a731c5b7160b47f4544c09302fb09944e39603050a0014236802707f62a24ab3956d085e488c90f864321e6469470791bd237e121c903817d0a4242f48da85a9160a398ca7b50f3800a271c5448643243e580c142802721e616a48af936d283943ce4e38a8921e3559cb01921f04ca084c10c81ef03e24f02544c9c72c060a14002846d004e44ec879840d1132210c42b9171237a148454490f0a277271cb018285000a009c89d935f0b6e22648af884310ae190c878941d07da4db635a91dca27700148b94ecd88da009c72894f3026a3b32544c3ed237d271e4e380851512271e89d8005138d44ee00290249283103444c885710865c2c32181ed040a44ec9ab96070dfe0d24183874b07562504a0d534b8db21d0299dc7290e4a18ea994c3ed05d54c16ab392ed886255b495e951d01ca0a8408896e506160f9473185a10b8e1b4c3878d3b25a30dfc1cb52b1a92a4d2a911c2f705f6084290fc3ed249d481eab682570622548c08696b90686469e15082e4a2d714dc265514d812641fa88fc2a30685445e042809320713bfe3c888d49dfb051c033488585ca0a44013846d11093b569a687410e16150a753d50522e93a5e17b8ed49ca30c44a7996bd003607c49c880d49ae716a47314b05a8ce549c03e8499236e457488f815f27252216b5e94f303d616a4ac495948cd30a4497f427580824e6a103c7e52a8501d61f682e6800b00141038075084a22b413a45e7acda10b42138ea684eb221498442078bce) (ReplayFast.packedGroup 6 0xa4443f846d004e580c99482eb012616641f28e3d192630242d4840d1132226c42b88131dfa578a649c46d004e503c033881110ae4c0a2d1c5a3154338ec12b8655244655b4150829d1846213e2188e09257a039426d83428b47308c6ec884f272638ec150829d184621fc02f80372c064ca464992b10b46126403e819f15424dfc87981750b36132c2ef8b76954300dc24c807d033e4ac4b01805b0f16140423a843108021174326864f0bd60dfc211855f09be14ec26786d90e3234f41f283968b474e4c7618df308da009c55085990b464db49bf85df0816225c44a806326c622d429684391be1168e95e849508ea0c340d4832d066a36bc9b985eb0b4643c2550d3931d8637cc8d78aa09be71a9435d91dc9927213c71d82a1053a0bac1f28c930932569c1408df91bf60d0a649c84f05d60f94b019393184610bc8d793291c760a8443f846d004e16646f9937f192630242d4840d112a22d46f882812a35324e26585df19de2fb4a8d806303f62ddc1c68c929be711b401383fb08ea261ca97830d0c7e16a42068891050245f48bb95792231213e611884f1bb30c647194d3f8896541c77b870f0b9a1b742d08e370685213e71d8c2310fe00dc42792231bb2385c32a8df31a7e10c424a84db11bd385e911956d05420a749589523021a170c64d83429bb3213c9118e3b05420a74611887f2c064e8c994843111b6382495e84db2ad5236e21885991c49213e71d829110fe11b401380372c06213c24c807d033e312c46d92b11c7220ac17648db806e126403e819f2b4e0a84148887f08da009cb0182eb07ca34fc60485a9081a226444d88571026474403388db02823764abd4d3f80be132c41581750bbe2cea625c037093201f40cf8e3b05420a74611887f08da580c02d84750a021e2c732855f189610c420084231a7e1172625c78b08ea21fc2368027085e369c17589870b5217041f2864f081a0dfc44d881300ce04d41ce8543062e0334a38484f9c760a8414e8c2310fe580c62592b126520a442368431238a16647128e171c72213c26c4e25a57a125423684750f160c3473281a908ae0cb419a90f126e636ba625ce3b05420a741488c2310fe11b401383fb006e580c02d842f11ba38fca919471021a4e7c3d782eb07da166471e8c090b52188420688991122225442b93bd116a47446f891d71412314c62594250cfa38941a14e3f9c760a4443f846d004e580c17583ed0b3238f471c8853112a102c2efc5df217d38e670b91d12a0a38e271ec46d08ea1e2cae08e64954311b49c98ec3050245fc8be916f154245da6e6c87f1b9938eea8e8c2305ca38ce13284309c2f3a9c85a4df1894e475c6f84df39b66541470b4df1a39608dc8e94dcd82fa37340be91c69bbb0fb41744ddb8d4a18726e6c0932591308e43f817d006e580cab38e0b184654fcaad88ad1b9a37c413082512702376c16f8ddd1be638cc71e8e3b00fa07840f392111dee14e43c085929c7738eca044e3d85023732719d54f2bca1a941408cdf0baa38ca6f9c0372876016c084939f1be64cb4a12954f2bca1a9454b4df38da21b7418b85cd1be601f4a838e489be7062c0e6837f0729377643f8e0b184637346f88251006e556cab38ddd00a1376e43f8e0b184637346f880372876559c0be937500f6110422781770316376cb6182811c75376e36c86eb0b9a0a047238ddb0cee1e2c71e882d1b6937c645680372ab6559cb0180571b9e0a742f78df31bbb391499682811c85373e01b807b03a60b826e6ce0b184622b443f9603289e4e046188c2f1b9a17f42fa8c3311f230b26e6cdcd05be098401b943b2ab6559c43f817d08da009c1fd805b1b9e377403e81e1026a019c4068895081a16a4a838eee9bbb064471f4dcf93fe0424a128ed326153736b018239006e50eca9f956710fe11b401383fb00f6062c6e68dcf1be25b0a6e7c18b08da009c1fd94ef1b6e393c6ee94f51c81373601b807b031654fcb018dcd1b9e5b0a71fd53f006e580c0c580791b9a373c47e4df3a18e4cb436c86eb26ee55026e7ceeb1be63bd4a7a8dce9be353bc6da8e4d1c7e53d46ed4dcd9be2373477994f51dd139161408e449847308cab38eb11d6b024c75a50c78da21b7439295409d63308cab395569847382cab3887f08da580c6118eb1047230c404991d90d4a4712758cc232a72382c049956710fe580c8e291730b6a2f146169373185e18046184e39a5fe431a611d5390522382cab3887f08da009c01b960300b63ac411c82df299a27fc61181bb03822e9c0338811284a5bcc42b8e3925fe3b12758d60308da21fcab38e0b2a720a4401392b11d6255948fe846d004e136444d881300ce050c87a5565a37a45c4478c8f109b155062e695d8aa73559ca9c95410126555e1409172aa83559c75a953899c700dc671807aaa7355040498e0b2ace21fca9c823908da4714a779172aa83382cab3887f2a7208e48fe846d29de4b1aa9cc03700f6382c671d2b119c6015aa66d1712bda5332186c78b0619540617581ab1ded53d6323915c90ff21fc212956708da009cb0194f50be610b4a808291261247f475a91b32596525497f90f502860bb2a80d4f5085a17cca8e9308a9eb21fc212956708da009cb01948125665474a4a82911d62024c8e24eb1a1f646e490192e11d62050ca6ec0672662)) (q (ReplayFast.packedGroup 6 0x357e2ea861d0d4a1a8c7e04d3fa71a3ad247ec8fd08c234fa62acd611abe395a47ed38d0b463ed419084332b4e4e342d180372c060bac62a8d811afe0f9447e4c558b460c84a2882a108f610cc01b807d033e10d49c684811bd238e47ae88951f9a22d42c384a6886b07dc99482df1aed10ce23d8321271a168c01b960318aa10cc21a843708c237346f88c5508c2369a6f8cc5508c210dc21a843308f600dc190938d0b46580c9948dcd9eb63efc7dd8fb91f8215fc3518efe9b4f0c84a2882df04c211ec0fb82a1271a168c01b8d651ac6369a62acc551a7f4e342d18fb499c755e47e24c5588f607dc190945105420a449c685a3006e580c671826106320b7c7538c551a7e36046bf8da791be35da69fd6030b464e341909451052211ec67183191d4e315416f82a11a7d35deaed8781279a1b8c9684d3f9d4e38e476888950ae622d47738fc699c711ec190945105224e342d1960326524df462acdf318aa3f846f889a309b131566f48ce288f700dc190807d02ee4e342d1960304ca0bac23d8433086a11847ad8f2b1f7e35946b1932907ca3f0446f8e571e8a3ee450287910afe30c641788d30ab111ee13282eb06424e342d183fb006e580c23d8f5b1e563efc6b28d630c8e0f9446f8e571e8a3ee4245965a88f700b423d8c310b46580ca408265271a3d747e68fcb0b0e120462a86a92086393262ac48108ea369c2d4840d112a22d49948fcd0b0e5722618c42f1c1511ee132932886430c8423d92b104ae30c253dc5b514f530c6958825104c200dc02d844b284a34fc15090a700f511ee19082651d860b92190cc5504ae0c8423d8e3c864330c424a960318aa4e0424c938d0b46118472296511f7e3e9c2ea8fb91f7e3bdc3bf8fc127e60c8223dc02d18aa08e42d1938d092a30c475884992c0611ec7df8fbb1f4e37ec2da85d50c3a1a8c77b877f1f8111ee01685a3271a12546188eb1093211ecb0195071dee35dc2d48e431fc210343bf8895116a37c26bbc02d0b464e3424a8c311d62126423d95071dee16a42068891112a22d46bb877f1b9a37a63528e3a9aef0fec6bb4c5598aa36be2d1938d109e3dca62ac5a3271a39042d1938d1f6a168c9c6849518623ac424c847b2c0631547d88fe125a6225445a93291be1338e6e688b3116e224c46b84d91fb258847f14c558b46125424c8c3118aa580c14e85ef19c535de7278e6d1b5d338e9c68eb10862113ca808be9130e3ccc7128fd898ab30c424a843119c530c624a960304ca541c17285bd263230c413284252a0218ea618c499271a168c6188de91c8930c677b844f271a3ed43b18f5d130e59cc79685331f8519a601b8d771af223f224fc66918aa5144150803700fa4e3477494950b4643cc958843104ae03bc77e8c311eb207b424f8e32a1e751441508291271a3ba42d182652a46385c77e8f5908c2431c77985a9193635a4abd50c7a8a20a84b018d811afe55ea7acd451054235946b1957a9dfb51441508d551aa655ea779c02d2b124bfa775c05b284a02940ce80210dba07d262ad38d0cd23ba47618c549dd352542d184251c163ac2761c03700b6112ca12938d0b460a741508ec31ada236a761c44b284a095c13082651a7d315662a826505c93156334938d2562095c2d18e411ee608e42d181ed18a919a63348425271a168c7058eb5a6fa3ed2758d6391d4f109c2168fae9ccb4c2421692b28cd3213c3344e4f805a3d847e78fad1fb2160c87e4e25805a36bc5f585751ec643f47ac4daf805a3d7c7d58daf1fa137ee7ad8f2b1f722fac7db46698b464e346fd96030cd251441488f731c4a3936796950f1f85390e7b38f371faa2fac7ed46698b464e346fd8e45093219a47214e4588c211a47db4e439ea63c8c7ba8beb1eed19a6b0185a3271a3f2c6fd8e431c72226442b86690b464e346fd84991f6a390c71c8895116a580c7e5847b1f8e01d43528dcc9c87580c2d1938d09323f2c226847b006e0994721807b052239147a38e49a9360bac05483e51c8f04440274e4587f607b432394c709e613e47e74e4384ca01e603c82e49bf737ec427c6552ace10c4a8e829d0542213a6fdd38d0b4637ec720c4611f6937ee9c685a31bf63dca71fc5a31ee538f62d1938d1ee537ee6f48dfa9c771aa47f14e3989b23f1a71bc6a92b9938ce11c89eb1aee35e49854835906a537a712c89910ae4bfc7e54dfba8a20a4401689872a5e18fc2d495ac9be7120423f8fda9be337346ecc6bb1fd137362538dcd2c1e161c7ee4dcd9ed208dc7b04daf8afa43f262ac9eb1f8d2f2e62a8bcb0c0a31626bec6750ce219342e64d3b828e35f2649c39f1a7605d2625d12b105a482a611ce332a69302635d82368dc3062c91045a38b46308c60484311c121254b0180372a7e4af40c886e12b6e0fc418c82ea8dc31bb4370967e98134d9c2d14aa187ea16440f445a38b46373246dd5232af921fe8bd92ff23b5168e71d82a1053a308c2d1884f8caa095c911884f2ad9168e43f8eb50b4521fe550887f1812168c71d82911846580c2188319292a312c649487f9812168c71d82a1053a0a44611887f2c0610c418c94952652236c6494c098b4638ec150829110fe11b4013960304ca36bc62582eb07ca324c60485a9081a226444d88571026019c04981472bc5324e0498c929b5f09942d18e3b0542) (q (ReplayFast.packedGroup 6 0x1e2137c09f24ed067e0918f2700523db2091c02500464332054c1231cae09948d3809f2c0602a42338f9d1eae15f49948fa50f5a166471b4123a57a10bca7b95588153027c7cc80798126191c72b803704ca027c8cd90b922da464c14083fd22ba447446f844d00f2392204fc09f0152559ca4a8431013e5a0c2d18d691ada02a404f825729e6027c054956d021a041c12b9567006e18848d39499068502a604f96830151047e14182048153027c77485a32c06047c6bf8d8101523f947be809f006e239c03d81232c06168c08f80371efa02a47f288e726ea12647ed8fbf26be225445a846b1ece583c35886b51fc23fa41328ddc8247545ca4e411f8b463ed42d18f73013e3ba41378484813f13ecab6809f00d201b42208373039a50ca04fd6030246047c04f819e89f7580c091811f013e484a08fc4252ace513c18c8265023e480c21491f6823f109c21691fa813f027cb0d811e89ef094413080372ab60cd41a096c51b45047e04f811f2ada04248828257006e556c2d1933d09ea35a46b68ea889eb095cab6829d1b9d047e0918e3e813f048c04f811f23fa0dce05d8372823f027c09180bb09ea0dcc08f90d086e702a4982411f806e0dcc3208481023d13d604f80bb024602a498280a924210dce24c8833286605dcb168c4a823f11841fd920d22e62facb2d920b02ba44aa05dc265006e013c034806d088250cc072931d05d5027e2d18fb50b463cb42d181230152528c2428521013e02ec24c95a71ee655b412b811106ca0baa05dc02b0d3e3f147ae8fc72df2583a04fc02b0522048c2d183fb006e0994955804f01ee027c2a384992b4e20cc03e81111ee605dc6b38d6b1eba3ea47a380bb1ae6103205dc0a1026e1a7c24088991122225c44a88d72656535441088b5291a39c408f84fd09f602ec05e84a70bae0dcc38285871101027e2f9802b0d3e12041fd82b71f8a359c6b58f5d1f52583c45988b7116222e427b88932b3e235c04f963b081a13d4a468e710e0216bc2a887930bb2201c46388470ff2090c1a294f7174914863a8803704ca19a224fc461114d048e091961b006e580c24f8521084a014c18c82650c8a109c21692c0954308e417245218a42127c054960325f1127e01b849f084a014c13283191cc9287650e92df08524aa250ec427085a4afa24fc49f0a431484b62812290ff1264ad3449f8152127c23092c8893f048c01b849f0ea223f4a0a84310632013ca7b835f052202a49648123006e013c07b81f70152172c1fd96030902442450e958302ba132cb9190411132224444a885716e622d42da86a5094e32545f7967303f621fa50ed10903da191c240802d07f601b423b972320822b948b148fd806e5b1403e48ad8ea20a8401b9415035210c40728319009d1d4601b951d00f610c4a0a449f84ca127c47380370cd34c04027449f893e0a840918037015219a424c8833286605dc8849163105a58b49754669824600dc132804f00da1104a1980e52dfa06a224fd74f0247048c24f452191ce514224fd603033f168c7e541238152528c0cf8123090a168c016826f1f760a0c74d41238246168c24292f10b6e00b414183210a423f02242c0a90b463f22219c5d50b6a376a190c02d1bdd09be0168adc824702a42d1819f024609bc0cfc5a31f6a02a42d18037084e3ea424a951d0522067a137c5a31f6a02a42d196031be63d747e28fc90afa1a7c70e419f884a109c7d48fc9083e1a7cb8485d310b239c2091c49928a20a44b858fc881df16a4a8340a9833e02a4077938d0b461d447b940a9806e03bc0549495184650ea054c1f7006e03bcaad953f271a168c1fd9603086608e413082510632099475880a906423cdc7df8d811afe3f6c7f08f4f01421184b61932d2812136427c82df112207b40f0932b1d5627ac09a826f02450c8607781f7086602a49c685a31c821212054c26504a2098401b955b031601f419095071dee0bf4054870f06861b742e644858866099418c85a3271a03bca9f8eb11c7222441fd84850c8e3d1c7558fc4886703bc2199435031605dca28829d006e556ca9f938d0b46580c0cf8669093e3cdc7df8d811afe3f6c7f08f4f014220b42308df3265a13e426c8fd51122225499588b50242302409a8aa11fd1127e0cf866901de10cca1a818b2a7e4e342d18e41093d19a6077938d0b4610944568eb0893f38e444883fb1e8e191c6714321889a0c82242ceb107f63e9c7dd8fb91e8a191c242889109b111ee6a68d4b068510ce24a8037033e4cf2190c18b15c1067e9b380ef81de067ca4a832128a20a449c685a307f600dcb01843304ae09841328f7d1aaa354c7b78f711ef2237c72b86470baa11843528f3d143a3dda219c0ef033e0c84a28938d0b46548c70b8efc81df067ca4a8321271a10cc11c826104ca10c40774435880a110c22a867504f219ca077cee9005a07dca4a9451053a00dc03e85a307f603bc7ac90c70cd2191c23084810b6a1364352861d11222a5c2ea88711dd63d0c62a84f91f5910ce9c6819f0642127c2d195231eb24ca46b682eb2a46431ca2882a1053a00dc02d957b1d2e360ca1286a913ce07ec528419f9b5e00dc190807d28a20a849c685a32c0600b423d84332b4e067c21a8d3f11fa098418c866918aa16d46bb82391abe11846b28d63261535de6c08d7f2615) (ReplayFast.packedGroup 6 0x52a269fc7812ba9343e01b8e2299c708bc2d285ec998309ec7714c9580f20382646c3670e121fac3a049ab83be0d944d54c55860a57141224309869602dc1844c4b9dee1a5a618c6d11db9308e5cd8b970f7a2e1260acc15184632ec3e18d1e98471f043ec8cca982b1f543e987bb197d2fbe188821681cf0394073807c96e72dcc977857525992f569218f87179302248264ba5974a2f2415e8bd4974b0b0c1668c1496e715dc2bd92c28c9b4bd4962858125d1169e32685a6910b4dd41e1807c9103084c1ae971f291e5d12076c4b701da02ba427c70b0e81179e2988e8284df2e940448da500f209bc01b83330662448c156844b26e909be03c8ba5012a14c401b826f1bc254fc73784f91cee2dcc013846105ee126ca1a817717de213c03186eb110259942f38e690aea20b4b0b8db9097a22125f7c2f705fa3b3c0858bcb82c6033a5d2cd692c3614c25b9c5311d262dcc72980952c3e356a5b9d38d00f2356c572c0891b292b7644e8544954309642e1821891ff1e2c76b48fd847a339a47bc64b08ea5742473c10b099d2216085888485f70bec17b85c32b25231e03c800291730be417b88b891430be417b88a091730fac1ca488185f20bdc3c5816b073909be17c82fd04dd213e13e82811c551fee02480208dd7170ca3c45318dd614c404b80951a9d1bae29882b7012e023c7018d87271a000a298c8c70dd6023470188c70dd602343fd80891a9e4e347108465115a381c4278df909062984213889726c658b4b418e1500d236c42608881026a22e421e8530918f01e43fd48b987f658b40ad8e152986375a375c7fb0dd61b9c36c86ed1b0e024c6a1938d109e22b46d58d8b1b2e36542138a611132210c14185b7005a5c2c1028291154122b602c8832914f109ca22484182e22102450c781072d220617c82f70ec61d9c71483ed072d213e12b922290831e2c6fe483588ea551a419c40105f60bf4a6c47fb9bfe1fec0498d568ff7394c9c680031b2202346ff47f988e211b493c45c18b8245e21bec0a506fa5c6a3c9c2830b5d1d4696b857925b91a1e0a28f9a8c8b11ac32246698b82598230cc139228517be22685428bb311b4722452f88c658c445989de8a430e3c17144fd893256a2186c475061913de23194b089eb02843fd44af82f6281427c8c30890b0294b8d4373a9fe539207fc46f01fd067e1ab8240817739b4464852e80f30dcc03c409f8c82121c34388f511ee214445095192b2901e605d809f1d0e01e4ab680372ab613d499640bb833e027c05d8485271a4a2a242c079013e213c7d040bb813e01e412b819f2446121405d94952ad25b147ca40bb80f2067c32995670c3202ec9764485833e01e42429569088201b430c4485890a067c04f80bb1f311216208957500f111ce2f9843080f301e41b9c09f1d110c6614094dc85db13e4a8f8f9281df13e49d98f93086e20d203cc0792c06027c9464079813e00dc02d807901de598c73f40ef813e016c01b80ef284a509c225945105da01b46ad42ed852238b4012828125fe215c40882f705fa3a0cb408067012604d49ac8e0281df027c01b8e2d1b7a03bcb948d5a81df027c74180372d0203bc74581970126380a077c3fd05f20bf404f803701de37940498e0304df062c03e844d026503be01486470502457203cc0792d0603ba0aec46508c64a4a077c07904de03bca4a80372ab654d4a4e930b2a2e12ba077c4992b4e395c194957a80f300dc0ae955b00f203bc27e804e81df00dcaad84f7261501e603c809f21cd01e629085ef02ba03bc03c84670c3101e62f78619006e0574a9f809f00f2547403d8177031649c489e827385024eca03cc15d00f209cc95e84310cd109ce148953f013e05dc0c582810052121417640ef813e3e5c32380ef2a3a49aa077c0372a7e00a40f6828106e609cc239955b05220a74a6f932d10a62104a8a804f065a08e418c8da3040a03bc954427380ce204442b82730522547403d92a502ee062c2ec4373813e04f41b9913e8bdf17bc290464588e611947cb45ef80f2104421886452c82027c01b8f990bde1d4403d45ef8baa1044b01829d0bde0a046174751806e0574aad81912616015c99681d3053a0b82334c0372ab62bb2322c079013e19147cf809f00f249f423391f302ba54fc1b990eb252a49cc8a392bd050205dc9d94645882200dc0ae955b00f210c4576415d82ba148604f91ee82bb0574137938d013e4a2a0aec07904de19a42d9869b271a00dcb01805b0b9619143a88401257a0c6414e804f29ee03941b6815d10661e4c14185208f2717ac2e886e929ad057601b8319009e4af4a7b836d06ca1d44150938d0b96027cb0188ad02ba16546878cc11a4e54343c987d723451e4e68781cb198119a604f92888c8b00dc21887512de623f230cc09f1f3117669d9914a8b5f191c47f92fe8b47182c30c82048aa30a0c1428f6c8a4316cc5e544fb93ee07fc5064079806e099403c804f09f6556c27ed32d053a534227dc26500f200dc027806d088250cc64694f689d703a42754485a7664502176d14525fe04f4176437387d600dcaad818b2c1a1b82137c09f1f32067e137809f0126465a054c5991a3501e69b38265191a01e404f80a880f301e4233826e80f30994646809f00f202a67cb819f015101e61328c8d013e067c13782652556)))) (q (q (ReplayFast.packedGroup 6 0x2f54048808720453ba60498095011240725c7c09324892dd65f68b750a5230dc16680631f0d15b66fb8ecf2b7e15b25c1c38f0ce12de6048808b1e25265604a927891db23b4758498d971e2de42918b8292ff1124221822486ef0eb41bb497d8be60d7c1348049009a083c104897d001a183c4cb8995004100364c6800d004125f64be897f00413b8e5bb86f7170d3b7634095f49daf2ddc3e48b7a92732d245a1868115fa196c49c86c49c6f2d1c59d8b49166e2cd45a28b1d0dfa1ecc71b891113153b4e31591c29c831bdc37e8b9c9c070d5cb454d138c2e262a679d025209a025c83c4cd999b233cc045808f237133ce83f8097205533b62bc8575230933668c69053011a492247dc8fb19b117be22085ee977b380c8e04bb5976a14942938cf2976b33b42948d12836b06d40e18bb50a522ef2684d189236a023c8134cf19c823eda5bacd13177a34846788d1d1a1218445ba4bed97da14a45fe4ecf888211142b64cdf8556524c1564b7383a60ee40d44231876e08c474b464d96e61932471c1d319bd011e023849311c53b0e94d8c951fc53b0664d8ed28bb723942ed4ebf80f2337a722cea71d82391275ac0791e2e3aae64a90649d4f40ac7608f629d4b3f748899505252d3a6e78d808d1ecd3a2e025955c9cff110c229853c9cfb031c0884e778ae21662738c21d0a3d303659d8b450dee3032611c44728d530365a28b3527de2c72082c55302092db66af8f9e964b2c945b681fd1671301e9858ecc97d31d040d587eb0a7d2f9e39287270fd92dd61ab80df0aa623025b5cc2316d61f343da8b8a96d72e743e98b8896d32da45ba852316d526be6068be917ce180c30d8c068bd726bc2f54b2f965e2e4459585fd16592e4630b8b90965f2cbc5cb8601172539be33a95c12b8d337e1dc8cde96b308d401e85ec96ab2d543018b589c9f150c2cd4e4d89761d843774d298e4e0eec74b4ce1876e1ca41198e96981b2fa45f38d290c0e303266fc12b034923ee47d8e4f19c2182466f4c038b5239346014e6d86be0442734ce57203e024c82e4e57810a501a693d6c9233d34967ab8f97011a3c2a691cfbd011a3c6266cccd91a4e348c30a8d249a4f180c2ff8d2699b3337466c85fd19b5393e305860f1a5104ae84f812a9c9308bc7244e4d8c2218244f34c0393d22bec3068ae69803300498b8d2718063492724c235143139160468fba9c8759647924e419f12023c7894d919b223fea71fce3f2cce0254b254e3f9f02489c04490469c7b38f4919869f244d38f635c86a1250108a659e8b470a462cea112c229044938ee3a583af2bc224d413f95809c6f1d3c49882952be938ce232965c9c5313c42ba8e289c1756744748e0a8a1f042c2874e2b8ca21172714c14908ce008c21384c12c2d389624d803700fe0144029888501ce5bb2112c2250041388e37a86090e611d663ac87a69c430fec2348e6c8567089c1594daf80b6126c9ad4b09827e36ba52eca5d22422c248074e17a74e0f1c0d381ad28ae03ac0984e1586ce3b52706c5b70b664a425e1c5a103e92ebe5e08baf0d022f0a36ac6e90daa1322602c0e50ac206a2601c601180930066008e0d180617dc6034e0d8c22181469149f193e21cc2600c6170bfa18246004d7f8c4e4f22623cc471aa719ec98c4cc78d02311e3ca86c71273240c49c4c45845e16940fa484582da552208fc11f108a59da5d6ce7b2a6a4874a9e42ed83060bb25d4c0a1005604f49ce96a681ff00c407f4a3788d639f2508c8e5120127c6b2486c693cb1d2c3b496472835274e10e82c3048d273e304867887af0bdc1ae834287a70ee40eb81ac86370f5c18d83d28a9f0f3c9f1958a8a9b4ea48f442c5858a15344e982bf13c9153616782b9146d0b1650889cf058a27c22a5c54b188a2eac2a98c528a9715345d4854b175915362a6854f188d330e6628cc31afe331a41bc469106d33163c78cc484eb11d46a9424f849e09d20b0c46902c1382e23292ba887711a421d4e078d725c124efc46313bd380e0d896729bff160c8eb43d187460f426fdc3fd2a5537e62348ea49be309ecb7141f18b7e07c245cc16711710c26382830891430fb4450415d88c205726f7c5092ac5048e01381228ff3119c3fc49278332249a6f4c0392e2122261ab88889bc311a4a564ddd8a6238326edc26f1d7d235624588d483f300a40fc437585e20dd2342c48b0d09375eb9a96a880030004aaf4dcf88525112525c0370316292ca924dcd8ba613543ce94e7092e53126dcc03d282d363e1fe8d8e9b63097c955482f83da1fda2e0c82f29c916f60bc8b168b4f16f42e041f183e217942d34ce7847a11a46734daf805645325bfcc4300c62dfa6d5c2f706ba50220f0c10b02c607826d3cda725324a7c35e92309b4f369c91786af2469369e35b86b325353696aa180ce9b2f1114220964d2c6e58926cac00f00a5364604390de9b170a1c14592169b0f22141564d83a94a3bba69ccd7f198633266bf8d38998b33246618d7f198933263dd87c30f6a332269cc7cf1a7135fe3ea87bf1afd33163dd87b3198935fe3e58d369aef48a492884c121b935ce6138c630f7231926b5cf9500623c2a6afcd5f2ca5359e146828b23bd357e2d885b51ef5355e23491aa8a23076c028437d8a220df26a9c77f2a75353eae085409a97063cb134d438b1e) (ReplayFast.packedGroup 6 0x8a611482c312723142161c5290a4e30da03dcb2507b6074c0ef82b7062a05641c68381071e0134025961b0a9644e466f8d2900f60b0c15e82cd16f22e8c1d68bd08a972c94b0d810b009a0f6c0e981df062a05645c1838d07020e3c1af83170da21b5c2a58761059a24be4978b8f0a4e148c593492f97ee2ff42928b308a97042c025804d056e10944cc892f045202bc09795fb261e515c2a58ea516ea2f6449c4999856e26647cd800319e1266615b8087012a41ec0019278858726645d28bd717b22f3c1618c1897b31f243db8c6697af42640438fd6964b0adc18a8159071a0e041c7835f07ee013402583a107720eec1db806900f62de459247619b161d825bcc2bd059a2f745e98ba3163e2f6c5eb8bd117b21c043d986611eb12c962ad859b133308a45928ba48ab72de47af8087204d0c560ac8b8306be0fbc08880c7009a012c2ad83148ec33f4c1448f74862b0e34034831506220f741f683ef07020e3c17b85dd0ec22fa489e8229125e26640a3814103e6446c242837d28ed2fa67c3892f17d209fc7bd4be9925e0a247e44b8f97da2ca2497c229133224bc592c52712731494620492f974a2824afb476180d218e4374cf891ebe025c7db4639971e462404a91b48bbb3f747088091012639822adc38d06be0fbc08880690622031c1ee83ed0f6205645c18381071e1f8c2ee81a518020b1431c844d08a6156c70f95f68ab7483c9ba812b1dde3de42ad8f8c8c730e3c162835f0222177418881a518020e340348315018e05645c1838105ee12147778639003e387c895855b0a9a2cd45a38939167d156e9078e3704fa156a31cc55f0ec200847608a0a858b24bc22882c4834b0c540638381071e0bdc3948ce11d2e08bc0d2855f0ec2282c31c45dd862a031c1c0838f05ee18d464d8ce11d2e177411781a50abe3934a0086399c921696162892e8abf116cadd41a588b2114c0104159871a0e041c7835f05ee44240ef90fd184644740ac81a508a6140c2828501261e4e3c2af80c7062a2fa431c83dd0c6601340258635193600842d291188c6718f499186328c7344240ef91410349157e88481df1cd9069688481df07020d7c0d28485022106961c7910903be43f41c68543088644742f7835f1bde162c08880c706220694a1886390abe012402682250ff634a473b81f5188a1ba4ad94639806e44ac041455f8abe0e3c1c6910903be43f42f78def06be162c0d294310222550c2a1844302b2447431c8b2507b23a5c7248634981b03847344b25aa860e342f9962d03be0d7c1fb83b7181a2c94687cf091f0a02347aa4b259dd244c409c91848c73550c1c7838d0a86110c88e85ef03be0d7c15b83f7066e0eec9558e7709d21ba40fa804b0c79157e1af910903be37bc2c581a502220c44b168b830c720adc1fb83b71a1e2c920d2c3b90abe069231cc35f2212077c6f781110622162caa1838f21fa0e342a1844302b217ccb16911d0bde2e0ca188e750c721094025807d1cfa1532895c3b72bed39f673e886b1a460a0c892cf71011a3c1a73ec0e1050a4a2a73ac3111c923a5c1ec854c90d721ac7a94def871e44240ef90fd071a056488e85ef18460d7c08885990fc60f743f584eb0e52326c026863289d70c540638381071e0d7c17b81f31b7213ac7264b25acae26ae13f854c82b344240ef835f1cfa05622afc07907ed05661af838f071a44240ef90fd223a39d4395940113560c4489291c302b2157c2758599007a0f74afb80211d2e54741178c0119b1157e0ef858b0abe0fdc1db8d0f19b24514600841b0861156e1448fde82b30d7c1c7838d2212077c87e911d1cea1caca0089ab062244941c08159062a470cafc962d18462e0c17b83ed07b201e42cc8e9703e6156c72487610dde37bc6008431164a483a73ac38f071a44240ef90fd0bde0e04895872722ca111473a80792286238c2b84e7586be44240ef962d0e4a0cfc3948e74a2cb0d7c1c7910903be43f41c6962d22561c9419f87290a8614048a18e7582220c441348c011c3f39d470f80911af1450e0ef83ed0b3144ae88481df22860eec1c6835f0fc60fdc17b930b1a520e3c87e911d0bde4592592d12b164a39949444b25964a03848ce8139228d45961af82f7291e04447668431080239242115143a212077c1af9143062a04428b1ceb11f3d43ae8ce814321d545161fb833704d22f928a1c38f071a44240ef90fd223a17bc611838106be0bdc88c81f307720f7473b91418a02166289ec27d0a9944ae7ef8f9f1d624d820f9c40505ee3a5ca4781f3004144961128e9707b209a288ec44908b2150a88cd47f1c9944261c6838f0a7e4f1c8849113849a44e2884c38d071e14fc06682f722120f6caee932ca2130e341c790fd0a7d07d618881f514313bbe8b28eef1e96051c89250fd86be033408850f386220442868c17b106d43360c18836a18f1234a7150a7a14e021c048902a9ddf3bbc8b24f799ef2429e8c6808520a5427ea338052a083097ca33932e9fbb35446ac80971ac9186630c91989f273d7c7db808d1e253de61438e369ddf04ec0a08f62808301047774f59822a27927a7cbd521ea02547964f39812a2f5279bcf2f21ee025486f4eff9dfe050409f8f389dff3f5c09e91109ddf0cdc19f8eee9dfb3cb4b7a8fc2971f02445c74eef80b657dc9ba4eeb9dd2)) (q (ReplayFast.packedGroup 6 0x19f459a8ce1168123ee5a28d1311f62c7211ac23505ee0d7c1c78381071a18e40ef90fd0f620f743f188d9122e2e745be8ba11c82248c488892d166223ee991804d11f5248e3a783af126209ac3ca8b530cfa33845ca49178e96197c3b48e410de62dea11ac2f706be0e3c1c0838d0c72077c87e87b107ba1f8c46c89291256245448182350472245c496888904d62d446708b2f124524b611c87e307ba0fb43d881df21fa18e41c6838f173a1d845be4923859e222432f8b93173e19f43624917968a22245a34235924624c417b835f071e0e041c6863903be43f43d883dd0fc6236448b823516922c741d795e1264619f45a0491796622e8499183af0e9e1e5433e8b94846b248c49882f706be0e3c1c0838d0c72077c87e87b107ba1f8c46c8917166608d41d795e119c219f45954917924624c417b835f071e0e041c6863903be43f43d883dd0fc62364991804d122e2e4c5cf83af0cfa578248bc929122a1bcc47dc72f0c2a2dba46ccb3716b62d7c5b08b5716ba197c3a48e410ed224a448a888916424c8c0268b550e5d08d61358b1e834b3a5c11a81a5022120ae167861706ae1d8448c884b120620ac6358ce1195a087c123482b8c2e0b3c340821d0d8a0a0c0cf476b871e0ebc3a7837728824fc43ca81130a8e2dcc5d78bc119c219f45df4761871e0d7c37b8d131316186c3028ce51a5604443adc04b0349184e3a7887712620ddca2093f11772044c2a38b7289d7077c1af84eb0221162e5a28b3b168e2cdc5a18b1d0dee184c68944eb871a01a43ad83110fc60f740ef90fd00f61c5c1c6838f1846162c4c384eb0dba173a275c38f071a44742f78c230622031c03d871706be0bdc0f9947f09d617222c4d4010b111d6e1f6925103be3f0c04891c08c7301ec76986388dd31ba47ba827b1f111ba613e828123c91b7e42285ce8d0f0a0469d46198c323e6a319c3bb0f5516f61db82312bed162620284431cde173a2a5c3bb0fc20fda061c02b1bc2130406144cd8c96312a18ac5891eae1a1c793428d905618cc7a48f2f026e3d7a0acc75b26a503367a08f9b027e3c9a03dc07b278e444c066871902b20c541468e96862b01ec066835f07b60442146c6df099909b609d85bc80f701ec1368311051a2e0c1c682f700d21ba418a854b0ec2231c69185b722491d867cb80971f020f6460346e98ec209b41c6806906220a345c186e906291d86085826c8dd33d947ab85b71ea5152e6bd8d550b6e357218ac38f071a1ba42a581df04da01a403d8311018e0a340ac838106be0bdc31c831511c626e47ae8f4702762c640bc8f108dd309b4146815917060e340348f9b02161ba2020c9b9090a238c0ce844d08a60102374c8c71f2519e67e98f9b0b6e3dd2136c35f04da0442319c6331e763c82319c14502763c7a136c26d051a01ec5c1838d071e077c1f586332c3619e236bc13f1e7d19e6114854b135609fc7c085b120823e32319c28d02b2586c7e1426d851a05645c1838d071e39b40ef826d0452586c7e9426d87b60fac1c6838f2c3635ec7e98fa11e6a3e3c74b84c1059a0af4497822704da2d2a2c4c58921d2050c8cc4589828e052485c428d851a077c1af85890221183e1dc83b702d1162614681df0dae01ec0ac835f05ee031c18883150b360fb41ee8633214e2f9499188fa862b016c03c803700a6166c1ee8633268a09a49ba844b04490a361c6838f051a08a436b807b07020c546168c5b1872307c62c8c49167e1f2437e81c30942267c2c488d912590c561c6838f051a08a436b807b07020d7c17b831518562ce460d8c29186a30cc3a587010f921dac4948923122a21dc3978e0306ee17dc5e28ba7185e0ee49914315871a0e3c14682290dae05641c0835f05ee0c5433c84070c1e0fac8cc809324f1183e0ac860e8cf308a461b8c41183a30fc3e486fb0cf2184e48a8929133d183e4ca922a862b17e43078613168a30fc6278c5d179a101c0e1932307b64662146c6d700f62e0c1c68381071e0a342a5806316d20c5420380630a964a2c330865d17310c565be8b5716f63b5c3078965122e19e2161c09524fd0a3603d815917060b0c0fb828c8587017c0ac8b8305ee1ba43b082c301220c5414591cf213e0f6cb8f47618ec24792374c15907d601e43749175010a40f2374c257213d1b5e03d86398e1a1c941af82f723861d041f783dd02223a5c1298ecc80f705645c1838d071e0d7c03d87250e1a1d048e183ef07da0f743f586310222031c188804b00d21b5c89e82290c711b5e0348be90dd115360fe920e862b3b941458d7084db09b4640852518f509b6294852718e906d68c6924901263e3203dc1b5062a05641c6838f00f609b4114407b80f60564928842500f615340ac8b8307d601e4a228e5720c115361c6806902b22e0c1af8f891fa60fac08883111eea4d847cd428d851a4ed2161c28524c106d618a807b058606d40ac8b83071a01a42a69261050a3e222a6c38d02b20c5403d82c3036a0fac03c80691f262e0c0ac831500f60b0c0da8079084a511494242c382b209b60ef859a836b10945c1838d07020e3c1af82c30222031c188804d00d224bc2a6807911c6152c0fe826d124a3d4c7bd87670b0a06d45c4426d80f2511413680852069152e5da898c8587586c1f58b83009a15341ed83eb22723a5c73c82851ab1) (q (ReplayFast.packedGroup 6 0x3bb411783dd07da1ec431c87170b520e341c0838f05fe0bdc3f6872728fa44ac020933f084a173c77b9375046a08a449782cd1dd6343a128c08d1e1108d6374858b0ab618648f285d926ad08be1c6806880930d7c879804883e7100c221854109a104ae03c860f07ed012e0258f2120363fb2025c04b1e020234795404ba036024c7fb404986be01ec9dc80c7278e012431c8717071e0bdc12883d9055a012c31d933b1d2e1624a47822f0042157c22486750469012e15685f307020bdc1af838f071a01ec38b863900e601249dc93c7018e09441ec80790256238c212804b00d20b94136855f03e6173c0fa867508920082136c53f002e007c2de92150c9a30346b88d4d1aa209b46a242ad86be01ec9dc80c705ee0e3c38b863900924f1c12887170b9a07ce1ec86dd01fa07ca128c3f706760cdc1dd83b70b12169412882ad009600dc01e9397135e3362156c3370841094619b833b04a2012c19f42518c76167c2e784cd255651ea024c07b0e2e0e3c1af82f7041e4f340248251278e031c15682bf04ca0fdc1c793c700f61c5c17b80fd08410afe6be85ca855b094402484490886008421085a107ee09942e6407380f61c5c1c6838f06be0bdc0ef90fd00e60ab410793cd009a031c15f82c50092094472784490842110c01083f70b424d242e444218676162419fcbc30041094619b825107ed0b1615f807b055a4f34063820f0e2e116422985cf0b421fea15fc38f071a077c87e8073057d0ab60ef835f022201cc0ef90fd00f61c5c1c6838f06220ab402582bf0b3644742e784050b42286215fd5c11c9e11d42cd42ad871e0e3403d87170c72077c87e8311055a01cc2cd42ad9846261c11acee10b950896343886b02763cf41418f4c83eb110c33a85ce834b308c4c34181a10a3c740499030822701c4812407383be43f431c83810f620fb43f184eb0302044c0d2852903ea08943948235178e310c61f8c1d187622241d7867d00e6244211ac52907020e3c32f82ad1c0239e415f81452b82378c2428dba844b07d42758181034a14a408987e307ba0fb43d881df21fa18e41c08e970436089432f82ad057e08d45ef8ca511120d5c30b93ea846b0b143798d03046a510467b887919c224d457e8c78858b1d2c3b489e512520ebc48a8d0311122fe215fc13b028204fc7aa918f108a42da156c2cf057e2fd45fc8bdf17a61bcc6708e3b0cfa2fc2112cbc7188630fc60e888906ae185c3a486f3075e244448c89131262212c4628795048e1a843b441f580f64f34063835f07ba0bdc99184eb03020694294811307da077c87e838d00d207d45548aab1876089416a80631ab23a5a0fac38d00d201ec9e680c706be013410783dd05ee4c8c2758181034a14a408985150fc61ec40ef90fd0c721c5c1c0838f03ea3a5ca3e85890082089477785fd155d07d603485290e5610840fa82ad046a32841628c9c855b33ac5bf8cd308263ea211ac3af0cfa5104a5995e083eb04ec0a08d50834b0f740ef90fd00f60e3c0d28ab3156a08d45fb93cd018e089474b86dd009207d211ac38f03be43f43d88181034a0e0465387e31a0a184c42386391a02310408983dd059e0d5c30b82470436087c74b872919f1069608987e307ba0fb43d881df0c720e041c781a5184232c4659823510562f8211ac38f070206945358a6907ba01ec1af82f726464f340268cad018e327c1128e970e5610841628ca8834b044c3f183dd07da077c1c781a518d208d474b872b0e52342c69882ad009a33a421082c588263a82156cc11059e399a11ac35f02220cfc1c78b0d161e31a41af80c70b7a09ac64541a58226060427587e307ba0fb43d881df00f60e341d7874f046a24441568795126a21e4a20813b028204fc0d286df1d2e0b149e68227018e1a4c4bf87ff1ecd1b7e38b86dd1b66354418886de858b0e3c3f183dd07da0b140ef835f067e044418880c70fc60f740ef90fd00f61c5c1c7835f05ee07cc2c486df0b7a1a4c7b341a58fc60f741f681df06be0bdc394932303490ab631c838f0d0219f415682390ec232246708d2e855b0e341c7835f055a320c60582271d2e317c16a806300d23562156c2f719c24c8c5ed423590ee24c43b54113830213ac3f187b103be43f431c8381071e0ab411a891110ee24c408985291a6e1dac657411399fe328c3a7944127e20ddc089854716e62eda156cd330a5233ea11ac18109d61ec40ef90fd07020e3c11a82ad0eb6338447d852917e633d402688d919a123ee11a87b1181e34ac0268ce511b3180c397475b8eb614a46318c8504d632ba3adcc3d18ee09ac65142ad871e077c87e8235030213ac3f183dd07da1ec41af82390222262c30d8605055a14a4668875b19e90ab611c87e307ba0fb43d881df21fa0e3c3b08cfc846b1bdc3798cfc83031f8c1ee87b103be43f431c838d07020e3c1af82f711b208d45a1818104d62d3a0c0c38d0f620fb41ee82f706be0e3c1c0863903be43f43f188d9046a2e5c5a18b9b17321d2c0c089110de601ec67082ad165a4f3411380c712fa1cba156cb91131506061d7871d05e221dc498826b28824fc43ca8b4f0226151c33d8b73055a2c6c10d822703022cb41ab886c846b0bdc1af838f07020e3431c81df21fa1ec41ee87e311b208d45a28b4716921bcc3a583af11f62444498879515fa) (ReplayFast.packedGroup 6 0x10d65b4925b086601e48358089250510ceb0d840108662d5c7f192cd08c22d845b4925b00264cf412b8f7f09b22dcc4cc8fe688672d5c9668b6116d2496c0098401004e10d499e80791d8608e412b808908c2429483b8433208910d65ab92cd16c22da42c5925b00264f84a22844b08aa590c21a4b7396d2496c5b980791e392dce448889d08023ecc6c28b571fc64b345b4858b24b612147f48435a6f610d25abd2cd16c22da42c5925b0be62dcc0708b57271a361447dc455088623ea5abcb5f16ad2dd61ab8b248e331c642674b5796e62da492d92cd16c22d5a5b9cb6916df01e492d4b6996d22d7c7e64b69812a4b325b0c401251e109c95c4b5f888658725aec6f70e5d2d6e00996ea8933126402d850b1c552d5e94794451f99246e06e835912361cca5aacfb71ebe3e4c04b80791f112d4e7a28f2b027e3eda5a8c6b50d5249a25a7c58d24c52d2e188816328e52d262e18fc6846f11fc11b4b4788fe30225a2d1110af6442a5a1c6bb24b524b649690ab21d114ce2348532968326e49cb8690967f1f9c3b44b3b8a125ad259ac50b2d692cce5998b3518a61eec6274b39a4660a4c8344b379d56414a59ac7c10fa6319a599cc6118ca1ef46264b3184fa061a597c3370bda2b622dcc3ed0b35121e243948a86d30da42dc46d7925a1b5c7c44b2d87620b246634b2b816e2aa2508c3531c464f8c5084b278e2a486a1afc25b00ae4cfc1af8210964b4f5c1244b23a4ae01e48464b218c425b2a58fc365076e1d6c1a180e90ae12c769e2831a86ab036c1d3886c848b0d5412295c506112c6e1db82df07ed0ae637f81fb060a571415c4907869602cc37f89068dbf0c1436f9310963354b42ac431f81ba0c7a586c1c106352bf62408e3295cb0b1c1d283d494230e941e748cf86a60f549f18e2290b719fc4828a110d8d20e66d6867085730ae442d414b919e052c41c887c956742c44b28f4892533bf44b28928955f4f7439a4aa9869620ea552c529216129ee05c80b5129929a6957905e94334ff44b28f57026e3d024f2c6f927f108ce39482330685272e9e3890909663a2a4dcc69104661a5a4d5cce30bda1014010499fa52638348f84999805a190c14189ca932b00b4102498d805a232a485c9ab227a242c7bd498b8f020c44b5d45b9844e1d6a0d2c78b130e16e40d2497f9a2e34643e58cb8926b24d413a497d8e165b7a4b2c965027a453a4b2c13d1272022403c900e92770fbc6a14939827a025489949358cd2534a497c191154924b60a4813d22a2025489a80790112404247ac8f510a924ae11e8a7a9253440c0a090ae860f02e4183466b8cd619b422e492386520cb40e881270351245e2c0843a91f7236433a46658c860a0c33248e38026014a3bcc71109911db63b68779141523663ba87871415232e2da82048ac7158cb51486b8dea5a42429c3b9035921461bf83988a33190428c483f89820fec29688c9119621c444a863f29fa3782413c4630aea13c4a5f47858fc21ea23a5c74b06ed1d36a0c901c8d9f209c43545d7896e108a2dcc4570f0a55ba21bc437220220fa2a4c23d085a35ba04fc5d5052a027a28bc42708c21204356802d07f60a546f886470b5e3304779885310ae21442eb85b9112a22dc47a960b094e1a2425585170a921d3436740e381c60442061c5a9042203dc17f80c28a33120434f851929a92316325898691735bcc03e488980063ba243cc027028213ccb0b482b8eea1bba413c285240d209632585950b36125ca214081a6ea00fc172808104951fee3fd82db05ae2d923fdcb2d05ba2c8a3cbc2ef074e4ce4386476b904e50323b4c3670e7d1d861b387eb109d1d6e1e197148e1b1bfc18245538e162aea1d9c309104e0c7a082c553076604143cb88c312750c5e3868361062d03ce079965e8dbf2344433410181ba12a405b84dd104a040234cc75927e619d2343c1730f16353a129c1732a9100ee129803b00722eca129c05100a6094c99646398906120478d461387ea350a307c26f1d05172629a84c88b7b1734a8345a588da167e14094ee8b17157c156858b1ad2167c00285a184de3ab22cfc2ad00f22b94741458b91720ab22c4cd63115a3a722afc5311d5909b613684f11d6d0ab672f85312c360ab22adccc51a72333229fc1d700f913ae1428d5a899b09bc74e448580621a62210c21f18a90f76426891d13150cfe3d987b718fd0bf62ea8a94855b59ac72f826f0ca60ab211ad669046a025415f42c588522c2215fc8c71d0503fe1fe848901fd0ab60018e5284db0be417e84ef09e65a6c6f54235918e356a114c565078e03c43d586e509d9047608e960680f716042c2919480e71a543d4404180e601ec1c6838f06be0bdc02083db02164ee4114853f046a5774a4742358a7e1c5c26784030a0612cc2a084492ab908a6020810b09960104085807b07d6586c11a82290b5203dc17f925121ba3e1c0a480c3245108d61c68041021601ec03983eb2c364f341c7892f045e4942114c0412c3601cc1c6838f059a08a4117cfc3012a4b0a020c35f21e601020a1d18b19da4622063d0ed1f42050c8cf404984fe0a147c04041809201cc31c807b0e2e0e3c06380fd008200ec69487ec818f101422a81f480830d7c03d93b9018e008402085a10e2e1732020c07b06be4ee406380210b4207ac9e380730092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c2008bcd07ee0cdc1db83bb07721a5c0418b390be228e451f8a350cfa48cc35b929c979b01cc1248433003e0cbc193836706ca0d6cb6e8bcd01f2313a5e6c44307221ffc4858bcc989f242c624ca1b181b285c3e38a12981728244ee8a2f14920ae456b41b3822a06cc8904bcd880a100c00e83910eee25b406783149743004c0298425181a349246fc04925150df607c8e3e80e703e4124843308a61014201801d179a01cc1c2839102620df4509899300c6356c7d08f410eee01247cd83eb02763d5a1bec073072203e412484330026369c1f58c4f25323e7c1be828512d901ce12484331816115446f838d10be03e41248433080a004c225840115fe2bec6248ba10f66171c5be807d16061b4c9e493f7077601ca627c6af0d463e848cf929d010a4f848334ba191be0e34219885f176603e4124840515fe2bec62487b30b8e2c0c3698ba091bf10cc42f8bb3179a03e4229801d1bfa2ebc6278131025a075c1be88df15fe2bec3d98b0318a315849d348df81f2092421980130896369c1f288df0d5e349c7d04c4f8866217c5d78bb301f20924202801d189e31441c080d52722302c624cc4914253146219885f175e03e4124839d0622314450980630aa23e82628c249181610ca1bec37d1f3d313e07c8a1907d6312e29f8e3e98932bfc5718c43803e085c3308c419f420a048fa42c385863e82605cc0b0d5e1ad493e4c0ba5321aec93f4c038d5e284c5eccae30cc22bfa5e7ce351f4247d427d828113a12d866018b6096fb101400f85cb0b8e0c4c108492d880a100419583630bda2f3a066c92d01990df68ce8e8f1d2243ac09c8147228e4a441be8b7d098e282a124c24917b12e862b08632958b2b145d08adb0f662b5a5d0c7bd0f922c3a562cb0716161edc569453f8026112c29f490786ca0152124c24917890d0606d890684932e8411c8249158a0e3c1a08ba105b6284c52881fb1c5a302a61fc7bb15cd30f638884d09877294452987bb14ad30de5588aad0f762ada60cc62b15760152562c34118322e8418ec2cd13f9092600f8ac48487092418e824289f713ec0fd81fd149930d65458433080610045c98a830c3e1f343da8a7f14f22a3c20984e514e90d061a09228986729bc3158b92985f2e4c3158a9698330d0460c9228983f0f049f24bf797ee2c1c3eb8ad698330b5c5d04c0793ba1f644f34ba1980e2e84392934d064e23625d0c45508862e843394c098b922ab25d0cc19181210cc5d08c0717b2194c20187270ea6183c9fd4c19980e30245ec834108661154221840313b230644fe8c290e4e1d4c33985c327f638b413d8e528b931c442e44c0798122f642198c07183e2e4a616cb0b0f722c1a603cc09180e10ca614cb95150530863df8b02983f1154221862d0cdd2ce659c8299052a411a60eca2705ba28e2604cc091789306e22a844308961a54311866e981330245ec8341086630643298455088619cc2e18c1b0c1e236260dc7271caa38c413d8b9e98331154221862d0ce5302e71888d89813302c4f78c09086630464f387bb181f06ac4f44c0b98120d0439388d91ca6488c716827b13a1302621989ed08aa110c4f3866f0f8e1f344f48c8d13b92fc65fe8bf113d9301e4f389d90f9e27b25fec9e706c62a0a5fcc7c914f12fde3e587d115a52f665ec8e8f1d2223ea5fac09723392fce03e8e3e97e31f1c4f44bed880a100453f93c913b12fa6202840115be4f244f044e58aba13925f2caf30c122b7a597c455080a112c2008b2e97b310cc2f98bcd178a3a1c46c4bcd88aa112cb218bd896f72dec5e68afa8bf717d42fd89e697830dac5e04be18e4e2f7e3a98a0a8e1b0d1c3864bdd9f0239549138e3f012654f48c04bdb8e1217325ecc401080a17a47408e911d3217543518af097af007c9d08bd39b5a08425e8caf30f762bda5e7cafb15e22f3630289e6978f28e451d87c714792f1622a84430ce91d562218405080638d42e687549783115422193d30e7e1c243374bbf864e1b6439f4bb988622a5a1a0cbb9086611542258bbf1d220d04b218e988683100474087270e4a0d043948453089600742ea8af315ee1ecc3df879115ea29fc74683eb070a0e4475f9430977f0adc5df4bb9856e10cc22a844329da2ee45dfc58b11f52ee622a84430cea1c943938e31173e2ee45ca8b0315f61efc5414bb988860e443ff82811ab92ede996804e976b1d4c5ca407b80f649e42c3919897272e4c57f8afb0f962a0a5d9cba715a62b5c3e38ace975f266c4c987c7132d2e9e5d38aff0fa62c1a5d3c7cd0f922bea5d2ca9115361f3454b4ba38ea62e865ca8b030f7e2bea5cfca1f14261eec50b4b95972a1f0c3ea8b0a973b1eec51f4b9997321f0c3e78b0e97332c0c3dc8afe972b2a3c3dd8a8697272e4c54587c7150d2e4e3ea87cf160d2e463ea8ad2971f5a1c03e4b7f96fe1f1c3e7899703ba2a1a5bfc99b160e07743ea8a8a96370d8c58d4b7d88861014201877722ad28060b08a01037253925bdc5fd0c0227a25b7cfb3236202140488b6f20ed2da611585f0886703e42198b7316d12de6389821496e72dcc0c0807924b6025c04a8f6896e702240468f6896d303e42198fc1237e0244042925b00f20602065c5370196132a5b0cae313c2185c5734b57811e409221ac94912da02cc4fb44338866110c21a806d1f49) (ReplayFast.packedGroup 6 0x154410882170e1e36b43c68bb51505154600682490aa227f24cfc00d049210cc5eb8ba30b9629f44cf876725152e8e219824917ae318c62e800d17462de453e862718cf27640fe89fc8c4f189c3188a8314fe29bc3e687b5082629e454784e514e92f5e2198763001a2e4c219824918ba1d8c0068a830f9a1ed453c8a8f09ca29d4aa1800d003e31645eb821698b310cc00f8c59186629bc318821498b3007c61a8413042a189c53f45b9941631642dc4c63a3ea1d9c8f84c5f92de189c54b841315e1317620092750ece49ba272c4030802139262cc4330f9e092462c8c5d0cc32de45098ae30cc24a2a62ec4330f96092450b928b0ece0a0c8f84c59886609243e78763001a007c0098c5904262df4a5e8c2e98b310cc12487cf003e2e8c6d68217274209645098ae32756237c33083cb02ce467a5d1c4330ec630622dcca0b001a0924219801f0b7231641c98c5d042e1c3c5d1878c98bb092421980f91882285c3ea8a1298b316e46214a199432286a627c40503f607f452a8aeb0e2e173a625c28323bd310e2198c19801a2e4a5f9c0e50ac206b2486c013009d1a76470869d12192e8638584c896f310145d045e78492101400985e71b5a1c2460c85c68bcf007c00e8aeb2a86295410a836b109e2ad45bc896101a6179a5bcc96f15361c0c1a381f70866100c200937904b2189c2748aff15ea2b0c36f84130d6e48922dcc5b90492007c50d8b7917e62bac10b82132742096457f82d30cba48c25f9c01f1b5a550c1084ba18e12173a5bcc5b9143609242a845b99416092421985b90f860e4c00f87071622085c2a88a12943301b462045b9941609241c9801f0e0e2c4410b878d0ea6287c52b8a1915de19742dc4b11880a171c2e7862d1c69286638382490f1a1d4c5814a0b801a0924219897b141628644cb8b110fa21f144cd899d0e0e1d4c3c64b119432265c588954312e52c464c48a19132e282c0068249003a0bfc5888943019e2de44cd87070f1a1d5c1ca4b7985fe28644cb8a0b001a25ec1248433080a100c3b187b9133a0e6494593ad0ece1c2c87480b713052c4650c8997001a25ec219940313361f3c4c94a19801a25ec50c8432822706ec0894a0b801a25ec2198a0b132e28663ea8992941700344bd8433141626243ec8992941700344bd82252806250c29a8983003a0344aa189730bcf02dc87342258866114c2218403003a266c2a187cb132e154caa1870b018f033c267408395f62c0c3d98afe80e71ef457d40498f9a2622006c00d07d6004c22580f9010601cc006801d26b201cc00680f900920fac124843308a6110c2028403003a08941c2813111be25b406685e70a7a031c2a98725086a18666de87768bcf03e46254225801a03e402483eb049210cc46f8a1b0f9a312c5044073801a03e41f58249071e237c21995431891012600683eb0492114c00e80f914260894024838f070204c4620831100e50896009844b0107073c5f9404987d603e4041801d019e0122041c0130896074c5f940499326284c07c83eb08a61014201801d01060e140988049019a3a4c74a87768107284c07c83eb08a60074039812d03160124b2b40739326114c22180cd18961502006c0730492020c0068a13044a09642a8422594260894627455181f23102112ca1308a6007c00e8381071a04c45e6899318825af450c4139803e0d9c588407b803e1c3c5bc400d801a020c03985f3049210cc22a844b0bce310cb21807b0e0e282c1c88753179a1a5c16f82a5174101ee00684330492310c1c7844b08aa590c2f3808300e6114c2028403003a0e141c88777179e2f34098807b0b36031c4c482250c31031e50487d3142d0036124843308a6110c00e800d07020e343ff813118b231245d780c706221544367914902723e8262cc00d08660924621838d08861ffc04180730be6004c9f08c5905be2e8262cc45508960b943138694989f03e45e78c418aa231025e7c2591c690036219824918862f3c006808300e617cc2218c49070631641358bc705be0a946274c5b88aa112c544c3b71511316653387c714d52f3e5e784330492310c039808318b2004c0284c598be6115422186310c4a5abc627c06d1741310e62186b50d3a4a02621d27f0d524a725e7c00d179e0e0c04180730be60924219807b0b362b5c52f8a090cbe49fc354826b253a28bc16f82a501f22e825e7c00d010601cc1248433003e2aec3848265042205cc5e786b50aa247b427d89d08b7308048fa44c78cb62832006c01d188616e4263800d0aa60352263c4550886112c2dc8453289200746ef808300e609242198405003e2ecc06380d504ca166c10884c70b9e326c50545b9988610cc2028403003a313c06a85530b72131c62d87c70f6a31645854c5b886610142018b070f762c3c62cd3ad073916e604184331886007462780d50aa616e45d94c4f979a10cc2298443018e28642a9899b0a861f342cd898898872f34124843308a6110c00e80cf018e003450c899b12e6250c3e689890ec2150c4c180b721d21d9c876400d8e4a2f34124845508a6110c00f8013089600746ef944914161c2470a8315133625b4621800c818f2f34124843308a6110c2028403003a2ebc50c8315018e04c42a18c490cba197c5758b070e2a1eec9d68b0e979b110c3ff4083849210cc22a84050026)) (q (ReplayFast.packedGroup 6 0x2cc4a9413d955a02e4528400d88660c5413b8b9902e604d409e82770aa214e4142800d049210cc5458a4325161d9c87480b3017225442a98a728b73108454787c1150509de13b813d0e4a05cc09a8453088610142018ed5064e1dda13bc13d0e0e15440b9813504921154221844b0f1a512413b4551850a04f40b98135003a03542a980ce862b0c5409e8173026a092422984430e0e1d4c5f0878d064e3b5229cc4530886100c2a1870b099d0c560b98285026a00341cf43078c4e1f3c3e88ace850b550c09ec00d08662e4c1838173062a0a14533813d003a04d422981310866201499389c5022a37945f087030e2614e2142c307027a310c2dc828505ee1c4c5f04307801a10cc5c9800d150e04f42a88249086622fc5f0870f0e2629f418386110bee2fb22dcc13d02e604d400e85e701aa1c447438be0827b00740b9813508a60c54098800d08661f145438a8f0f662a2c4cf813d0b72186406645b9801a1f1409e8a43150e10cc54787b3151614340b98135003a14d406a85b8827b10cc00687c5133e2a1c54787b31516179c09e499f933e05ca3e2c433001a2e5461087c494174f840d347c5886600345ca8afa8a73100c3bc85388e0705cc09a84050806007438185350eee294c06a8ab1017236fa18ac173026a00341248433003a0c545ca850d0f8a1ef43ab83892d1203541428afa8f8b10cc0068315185114363e29474862b0034219840508064eb49d38a0b062a2fdc5438bf915150c560b9813508a6110c00e83890e22035429e87ff019a143418a4a0b82e604d43e58c1e8aa310cc2a88c188f97114c00e813118a204b23decc2d0f961efc58747198e32150a2a8c5f30aa20c1c2f387bc933f04d45e647bd82e604d422187ff027b00740b9813508a60e24098813d0199179e1248173026a003421984430622179c3ff8c410f7e27f22f3c2f70e262f8422183110ffe310450f430782e604d40068433003a0c1c06a87110c3214d42f38a790f7a3a1c7448bdf151d18660b98135003a0354388840309910c1e0b9800d08060a14521834d0df216e4a34891310c60c1c61e8a728b7310cc124800d02e622fc2dc8a8f0f7a29e429a8a730172186245fce93150622f635b858a8b731c9c2dc42858866100c3df87d5050a1c44267428582e604d422188bf050a22f44cf87ff0629267e0b9813508a600744cf81310a1a4e9a142c173026a110c13b824921da05cc09a84530886007409883790ffe0c54793850d050a574c50f499f826a110c13b48bf82e6114c22181350a7a1014201801d0f12186445e8727264e4eb43bb812d1bca270c08a8a64917b2adc05c8a568c33101420186188aa305cc09a800d08661014201801d150e20142a8853515621c0c52980d5017218666df86188e0705cc09a824908a600741c481310e0604f617b81350886101420187770ffe379c6df813d1ab91c0e09a84430e05154620187790aa11c0e18887ff17451546124843302e600345438805026a114c221801d15f62e54af393270e2604b406a82768a7304d400e80d5026a114c221801d026209de3ff80cc82e700342198a0b0aa209dc0b98b930a721c0c402c99f15a51c0e219800d1416154413b8173172614e42f3c7d70faa2b3a261cb930865108645f87d90f862b6a0b9c277086620140b984c3173105ce13b8433100a05ccaa185e70f9e07dc1248405003e100410987090c3e171c55d85f312ba29444f38af106a21bfc21044c39b5a09dc2198a0b100a05ccaa185e70fa21f3c0fb85510a2a29445678ae30e061c3429b84e510d22ab455f88bd0952130a2d5c01f17a6085a0b9c551141616ac0b98171062d05ce2d5827714160924219844302e61f2c1c98a1882e71544505824902e62e8e6208a168b57003421985ab172616ac13b8551141610cc29c8b91933e2e44567499f8fb21f5c57d47c58f8a2b6c3df8ad28f8b1f5c3e28b0a8b5720142d548bf96061f1456748058e4a154420284030eee0c9c9a645b9880a100c3bb45ab8b7216ac52a870304ee154428a8a0b0866267c29b8ab51732139456184a9098622fc4028d151435267e219862795ae1f6457f45ab8b7209dc2a88a0b049210cc2d5862691bf08e447145ab8df61f443e78b9914a22b3c27282ef03fe14dc55f91f51c5e1c3455684a90eca05ac4308867100e45b442585ab0796090a313c5b90df609dc21987d10f9e154428a8a0b08022e645288acf13ce139429b8abf155a12a426188bf100a577c4ae937918be49b22dcc2770aa2282c00682490866189c5c98b790b71189e20285390c4e3b6c56387d715cd189e5bc8ac70fb22b8a2dccaeb0f9e2b8a275c013297909de00682490866101413b84eb0b9e2de43878b9289d7003453e82770aa2282c00682490866100454184eb15162e4c32d927523ea319c00684330c4e4e22275c405080614e453c87c1151e1c9c3bb81731d2613ac4fe42779416007c2dc82770726085a13bc00d0b7229f45458249086610045418b930f9a1ed432d8a79151e49d42728a7504ee550c62c4277803e09da2dcca0b0aa2057c00682490866101420089fd0b722a2c46f83130b8e30cc5418c350cbe49d228fc21f0a3d237e5458433003e0e5c1088dad150e1ecc60f8a8e8b7305cc202968d07262f3c46f4551941600341248433003e16e44cf8a8b0726) (q (ReplayFast.packedGroup 6 0x152c39282b70b1623ec2298443003a14ec06980b51546255456780b701921d9c11485ab16f243541008ac68193443c32d86af158e18ac88640b585fe007406987cd155a02d44ae40b9844a10cc05c84c3044a03ec52186ff08662a0c0808a6f16b625bc31585f30c4a276453e8a7f069207fc10f865b0b3a212435580c8820308941228a8f09ca29d40638a73001a101c53e8dad0e1230d44ec8abb069204044a840fbaa86130a041c225086603ec04180b994f21f3454140b58a4602dc8814083848a089407d8a8f0106139453a80b5018e29cc0ed89510dfa06c4aa18a4306961dac18f40b581f6089404180c714e6003422984430026112c00e897b0a8614a405a954315764de40ea8a4301aa1c242f9807d0ffe02e453e8ffb1e5e101c04380e121bd02d64bd8a73003a254406880b5220503ee0418453088600741b380fb018e07740ef853f0a8603441f5832526960922192c4430ffe031c2298543048a550c55b899d14ae14a405c835484930fac1ed81dd003a031c0ef845303ae04b429f83670e4a004c27280f50686086c9f283252a860922192c1b12a8626b44a78a41068225da124c01d01a2114c0968249135225344b98a45022a02d4552424985e2007406884430ffe0c940b983550a52254c4db8a9f0696036c55483ad04910d566c88f2e864b0bc44c18967128626141d6834b01b62cac124c723267103ee1f5808301f210cc1148455088619d407d890a845328243e68a12830b2c0c3e68ada81f7550c2d5408381060fac261408388662e4c2198083176610cc0ee8bae810710cc07d87c908a6007409a8083070208a45628a49030a04b4124422988661f1c0ef8135003a0e04067853f08861ffc2198c0d14a2257403180b31c85076609a801d08a604b41da84430ffe0dfc3ae8a1f139a28fc03881d8810710cc07d87c7010629920ecc063057a3c220c2c34d036210040e9822912aa2ae406e89e4829704540388f0312ca3faa041c2f1086603ec3e4871d0362091400980831412287c0eb81df077626844a483ad022a1d2c1ac80db10f621f4411883d0436061466f807113e5020e09a843301f61f1c122814b0776020c1ce414b84d6004c5628a3f03be14fc9fb804e81070d6c17b826b1766020c51c81df0a7e1c9c9fb94ca81f7089422a8443150e03ec0a58a1701f20e344cb806315f619d432f82d51f1d052e11283eb150d03ee1128a8707d608945438a53064a1bfc07d814b12be0d2c554940d060a02c40598ab103ee265c22a8443080603e40b58a1709a2242c38a867682972b4c1128a87048a2c2c0d88453088600740e981d9138a04b44cb85410ffe149c1248a67075a045455980b1029509261dd93e481f70894543824516160eec229801d10c221dc07d895f03a607644e2812d132e1d2c9f28a6681f70914585840101f6036c06e89c504522b0207dc8691006294c1a581b101f602c405b80b31562265c0b584ca848b10cc3c782450492020a192c1b103ae077c0ee89c512be0d044cb4315942e0c1e1358a6685b3100c48442c19096274a124c7bb0f6a2c1a122c00d0866007c12482c1018e0b64aa1830714aa1c1442f8c8d0be62bac203824515350c1e21982c1018e0b6437e87b50492003400f885f191a17cc13b8a97048b25bc312821504890b6655a87b5155909163c7844b08aa1a44219824515d62bfc52a89ed15ea07fc33e9212848b1c7c3da874914a22b8c4f38af105de0d240ff859d043e0914a008abf0952201c4308304848b2944122895c85830b043da87b7159d0b0657f87c115ad0926112843315161ed45414225886608943c78b98844b0f242198b93044a2c3c2198405080610041248dad0e12187c4f693ad15ea0c1c57f834f05b2087c53587210c02139455d82f107462b0c4b080dd2aa50926112800d08662bac1838aff018e2ad4380840715362d6c4b785f30c4a27b4aa18af5069e0b6410f8a550b3a07fc12088490d3a211a063c403003a154c385884f0aa20d84063422588660c1c1608249062a089419284330f9e0034202840117322ab4571827709ca4c6c37e8a97157e2bc44b78723095217ec2ce89e72a86294417781ff0e1a2184433880711a21d942dd432588661f3c1e48405080610046d687090c3e2aec5cc8aad13ce257457884e5275a1bf41a78721043e2afc53284a901ba0bc41d1886d064a2184461940d09ba29442098c2f27410b06124831508660b041aa8225173210cc3e7800d08aa112c20096870c32179c30f86948c33112c5ad862513e9179e13b8a9689932a745778407156d0d561838432858310cc183824905810896201870b0aa2089426442c1862a10cc3e784050806264c5cc8a391386154427283a5155a2afc39180df0bce2b8c6d6870913ce2aec9d6834f043a0b044ae8a65036e0bc41aa93b68bcf10cc3e7800d080e2a5c4b789e72a860d3c10e8a5103fe1e5a2a8c4030a6e2e82124c433079209245c98135003a15442a9954301a9154609a801d1b4914e61e381d518090926124831588660f245c94285880e2b1a13bcae3080e2ab2124c249026a14e426584330f9e09dc2948aac84ef04d429c910284930924aa181350866110c5fb87bd0f9609dc3ff892884ef04d4229844308061c62124c13508660f2412485391725092621987cf099604f20b9ca7b148a) (ReplayFast.packedGroup 6 0x1943d8832506ae0adc22a8443080a286c33a82c1033e07d43788b24833f01944f6844308aa19d450d82c115fe185c3d88357056e38d40cf8ab50dee2c920cfc01305b2511a032c32513da0d5c39682b7080a100c009840108660894122858b15162c3c393806526362ecc57f8bc514362bd430b821f0582067c423884d10ee24741a08e350e2e0e3437793ad13361f2c3a38a6b06ee27240eb856114165a1a1a0c455080a07d43788734858307dc6274065947a091458780652b0a29ac1d582f1044a2a2c1dd87ad13da087421983570e3a1cb45d98aff2d0e157430b89c91586037c160886e864b27b415b8aeb064a28f410e886a864b27b457586110e5a0adc2028401064a1ec44c8891912060d0410d821f15ea17c433d8aff0d8a197450d434195d627b43968611064a1ec44c8891910960d5c15b8246864b2bac4f68405003e10041228b0f263618d450d82130a99032619a80c8863f15cc2dc42b98d822d42158c42d133108d611a858a82b31c9c0ac42a788f219da142c7c31991093e1b3854a84930a9c12742298e0e2cfa10ac4b50ac5080e1dd82b080931d8c02441f385ee22020d9c13f2299061623494c28273008c8ae41378a063502080c027126503ee234961681930cb4a6040b588d6533a056c4570159019622a84430cea019402480b5147a08945458245161e003406480f900264f8427594451e1e01c44e481d70ac21662064c049016a28f400993e100ca0894545800d15fe10cc35a84a3288a03e478c8d2300e23d9405cc1d7139102d600993e1009201941128a8b048a2c3c00682b70b162bfc393843308860a4403680b50d6a128ca228d231eca077c88f40b5888601b40248245161e0894545800d003e238c21294451f7a5c2c7b88e3507d65af41c68f5b1e56266c3e581371e890196024822515162bfc219845508862b5c5d3806505be19d425280b50e12238c3158768816b286c4f6801f15d6084c32e81fd24090196219804915ae2e9c22a844b0d2a02cc22184010c3e19bc0328afe816710142008d7e80cb012425284010c3e2bac00989ed0c1a0194312805280cb003400f93a125be0854a524049886601240328bb2810707fc5774065809202e404182450866004c05a81010f8e03240598a5107020e345328baf0f962f34032895d0366270cb43856127c2385a032c45308860b6429c85431386260403240b3886604043e38245009202d4059895d01f6003404180c902721c9c15b858b11f606141a6842508a6112c00e94691226218c41d80b1022253dc07389c3192a013407c949b1e223d740bc8f46830b17cc0268b7d16c102ce080834d01f610cc1228049016a1f1c0648727056e162c47d80f70166218c48994690be610940068433002601e407c9445288e3f242e58c02816720ec59580b101662ab48b58bae8273040406483e50171032621987c70172091402480b50776020c11283f706b62ff452880c90be624b2080c0b90866091402480b50776020c09c8bc7030a0fdc19583630202101420085f316f617b45794185856e162c2198049048a02d439388fb01f203ec212800d002604e42259375288a01242198bc715f6091405a80b908aa101420081850be61abc3518f191fca01c434a89c50bda158419e83d2830b03ec212800d002604e4225937500922bec2198083030a197c624413980922bec2198245016a03ec21280b90106003422184050026112c200931b15e604e416f8bc516f63034036865f030a4f845c7418581c2080a09cc049017210cc12280b50776020c1fb835b14a61bfc200840526362bcc112836317e2087c5bd834518aa07ec62440fb809202e404182450866004c05a83bb01f60fdc1b189068203012405c8433048a02d41dd808307ee0d6c529822506c62fc41a282b9189103ee02480fb15f62a64006843308aa110c20088df13d2303433a865f04ca287207dc01300a610cc02487c7152e03ec006840101f2303412b826511d903ee21987c70172091402480b50776020c11283f706b62ff4528861b01934f5462440b596161f1c581404981720d9c0418245001a11542218049084a2d6c4b786250c56550c3a081390cde1bc436980b50776152c3c296af288a03e47b984fb13c2275c10089d0816b2c0c4f78af715de295c32d834903fe1b7a024c049018e02e4122800d016a323426440b5810602e41b3854b11c6004c028826526f1012605c83670106091421981850a960124385876904ca02e4024870b0ed217cc2a980b501060d9c2198245030a152c39282b70b1623ec202840101f603241148b110c6e4c6c08087cd12ba279c51c834b057104064aa834b181503ee20184050e164eb4221845308020e342a081f3179a08a418886cf16f218dc98d80fb14be09ac51740fb8f9a16142c38ae31dbe19e2024c433016a2e9404180b906ce09140c2854b0e4a0adc2c588fb08a6110c00f853b01f62de46d696bd0b561c242298405080600749d6838d02622f341468049132503ee006843304ee1f341428aa2816b020c05c8367086609140c2854b056e162c1dd872508aa114c201844b080202d442f84e90e82189436986330f5215a434a80e5128102d605c8367109e10cc00f801d016a03249d0838d0c6218ac0688213062d032652487cd14a102d617f808301720d9c2198245030a)))) (q (q (ReplayFast.packedGroup 6 0x1243d880e50fc61f840ec867b0d2a1e6411585ed0be618a43118c1b06a20a4c1b082c9147628cc32d89cf2c921b0a1b0c0490f62101420182ad0d8e492c37789010cb61bc448a872f15cd0a4e1158405080217b431483510c46112c009937514722b8c1b0822b080a10042f6862906a20a4c9214361a0ba42042db825f20710d461a88acf09422a5a1a8c4a3094a2a4214bca39094628a20ecc0b3009203943f181d9052e28e42528a2e83b30124225801326ea01941a881d920950d46024844b00264dd407c83ef28be0bf604580871eb5076603281d885e33e140429184852f044c024844b00264dd403281c9037a0a5c178808f011a022407c83ef1ea90bc6567806515e20a5c2508a970896004c9ba84550886100414a9049208e1754829862f0cde2b8c82a85b704be40ca14bc44b00264dd40eec299052a412a0dec44303ba4934841808b010e01c48de8fbf037a270a0eec1dd20ae025c1f7902483bb110c047808d00e202248c889c3037a3e420e4c44b00264dd40328443059206b4564867f249a415c044808d00e23e448c889bb037b073c3ff41ad8592129492682992095044e202840116d10396059844b00264dd403282b903ba0bf4089918700ca0ab4024840101ca14a41b08a6f024f1c9c009801d080210c41d2947d009a15842ae80f481cb413402487b100e226c427681ad034e29d406c80e50e4607244a887df037a0d44543897b0de613ec093891114b20bc41d5829682270bf415c81dd0896004c9ba80650226112c0099375080215342a583f306c30d8404692428a9715340e382ad0e4e112c009937508aa1544825854b0d2a0a649264551855a112c009937508aa02342a5869520ae15440268a970cfe2a522a8c95d0cfe256a2a5c405002610042a5454d855a1c9c225801326ea11542028401204a460c8c09185084e0a648c886950a9708ac2f686292de226d229fc22b0a7318a42f64529a3060fce824808d246d0bf651382b903ba019417e91870376072c4d28561145d0e9620087f50c6210c217ec44b00264dd48c381c70376252c9d789a48573307416382c915050776225801326ea01945af8bd481bb100491b92270e724924732843105f902ce225801326ea019457f8a3d059202cc1128a8b074a03740ee8a3d15fe0b2492141dd83621ec420084a3094a2a6c56b87df08622c1c2f9862f07e5037654583a5044a1ec457f82c900ca100408989c903ba461425184a515362b5c27287df0ac201345618b07035a258406e88cf067a14a4575963f15e907760e381cb12c22fcc56b40b3947a2bfc164844b00264dd403280b30fc62b5c252904b03b30fbc8c280f9010a3e12059c363147a2bfc164844b00264dd40328455088610cc1fb81d9160e02cc6d6869515ea19bc15c867f249907662198a3d15fe0b243c7872d176607740eb8b7f0f9627240ec807114d604548034529838e0d643908221058e2b9499b88870d9a245427d40b7816e246a291c2272d49088e1a6968f044513b6201840101e213b227dc3590e650d461ac8351150d06be009844b273e06bc113937489d322e49ba44dd8d0657d20e4c4dd038e072453c44dd92a2072c4aa44c79b0e0aba254d375110a516a22bd2270b6e492a1f9c35307aa221c48a87310de61bd45754361a08e109c825435b88061004a2c42459b0e4dd2112c22500922a2a0cfc049048a2c3a032c06508aa110c202840106c217cc9e4835b033e095c1f984c717c90fce2f98455088617f42fa84c715cd067e032825708aa110c03283610be60b04337835b033e100420293c90472004c22584a900da104c1f982df26ea1a54a228fe51abe3c6414c8a3287e701941b085f30582067c1ad8455088619bc209806d080210149e482390952115c026888d056e007403c94451abe2bac4ac8a7d0986071c18b83f31ec9130e02487b112b22a9c53e8a4d0dfa071c1a884e886b7067c200840500ca0d842f993c908aa110c578835b15f60b043378ae30bf216c42da825700f251140368f7a8583115422184050e120b021adc401080a01941b085f327922bc422a84430bee0d6c571419f8802101403283610be64f2422a844304ae130c578819f15f617dc2638ae2833f01941b085f30986095c0cf84dc89d302dc58e44dd88aa110c337866115fd131e33a85ca898701941b08401080a17cc9e48257047212a40d08456895317cc2ff86150c162bcc0cf8be888af17cc54a85fd0bea2a640cf8a9286c30194132836087a74f2c1e7436186c21154221866f00da0f4c209c4131436131c509441397b2197c32e8aea87a73f7c03c8401257e4a6445392de86ef0d4c2a743679c8a3a9c83f80931e2d0d86032836108aa110c1adc67506b50d86132806486b7095c2e5435583922aba1a5c4050de21bec37985cf15cd0d160728852868319fc57b432583ee194c2e7406580ca0baa16ccf5d011a3c42032c06507da01220fec65b25c9067e2028bda80cb27b40cf8aeb05b207f4032920f0c1a2bfa032c1fd033e2bac0328b0713da07fc8e18a5483fb17cc16c819f15d627b422a8443143601b433b81fd11c6109457f865d23ea32547bd42d9803e084c0cfc065160e115422184050e12067c160c6750b8d067e0cf8065160e004c315932e833f01945838709080a004c2e6862b00a501964f68aff0c2e) (ReplayFast.packedGroup 6 0x6840284167882606b205bc1ad016e03742094127810e358a05bc1bd035a194c05b82f90732157c0b38234816f02e402487f5037a06b4059822700ca004c05b812708260e7c134862f0a2102de05b8127865a02cc05c80490fde0f140e481ad0ca6104ca3e85ca816f02cc05c80490fde0f140d68653069607240de822700ca09a41a1839f055602e402487f5039206f40d687b10166004c225807d1172039c1ad862f024e14dc05b865b033d06f60d68455080a104c107871703e9049e05c804901661fbc3fa83c5024e16520d6c455088619d40ec8443037a0d74036839f017201240ec81bd06d61fbc3fa835d00ca004c2258397035a158449141bd8166089c03281bc83b302cc113806506c62f140dec0f9037a595a0e4c7250e4e1fba0dec0031d2a376c009844b00fa000ca0492312db649fa0d6c07d2cad068611384550026112c66f945b2c860da20cfca7d05ba130a05bcafb157e257452880b71559036606c8afb01cb036457885f715c503665f285f50bfa2b9a05ccaff08021014059819f26362bd403280b903420b7454581ad037a2c1c2fe84550886036407c82350ca619bc137862f1d790366583804d12c20d6457f8401080a4c6c57a85fd076e0d8c22584552c86089c201834301ca03643cc87e30dde2b5c3788354837b0d8c22584552c861f84318824f178210cc5df953d01f207220d6c0b315fe068416e8a8b076e112c22a80b92c86089c0328a9b094606b40de41c98d6e595a0d6c0130896014407c81c92cd6358c03e80910359072600980510802389499682fd255d06f622584552c8607220cfc0b315fe068416e8a8b076e112c22a80b92c86089c0328443080a100434885ed033e188c54d866f094606f40e4ce831c4a0df20dec22700060aaa0d0c0b915fe02cc113806508aa110c2028013089610040d086910bda067c3118a9b0cde2bac2518457265e47820d0c06515fe068454d84a324850686200840501664c6c57a8065055a112c22a80b92c8619ec57f8443034218bc318866f15d62c1c07287b1037a2a2c3f18ad7094a104c92541bd86a6388c48888e12be60c8c46781c7037625841b489c881cb0f142198bb309ca03920cfc405080214e2072c227002600741128b1b06c6077c0eb93b081732bfc059806508aa110c202840126322bd405c867d161e0f1415980e50cde067c0018e3d2461067e57f80650d5a1a84001927e81cb2bfc072819e835b074c6ee419f8896004c03280b3080a100498c8af515fe02e433e8b0f078a0acc03e872701ba2c1c2fe819f153618bc218419f855a004c20084252de2501205cc0b3080a100498c8af515fe019405c80dd160e17f40cf92670c5e2a6c251924c833f2bfc072c2d5143502e657f80b3044e019405c82dd2d4a2a2a05cc0b3080a100498c8af515fe2bac2fa8455088619bc032923324d2499c2db825f23d502ce0328455089602cc34b8113033e1ec405c80dd01ca2bfc51e8af515d62c3c16486810bea216c93384a30c622a6a072c455088602e406e866f089602cc34b811300ca039415c81ad16062bdc51f829715dd06b6059844b08aa1a5c08980b901ba039415c84430cde067c3d880650e9206b40de8af115c6088434184dd0b3a48cc93489370b62176a0dec065089611540598697022602e406e84430cde039415c81ad0d0249a432d924d0946381c3188a92835b28e451a8a330cfa0a4a072c455088619bc0cf844b0d2e004c9ba80650fd603940d68a39145e28d4519867d094a07f20d6c44b00264dd403281c915e21a0c0de40e58896115434b8b0315b606b451f40b98166067c22584550d2e044c009937500ca110c3f787ed01ca19bc05c81d916062bdc51f8aef05920a5e33f829283b31ec4225801326ea076451c8a3514660fbc33e865b214649a404591da83b31d240ec8af115be0b2434082938cb649a20ecc2210d06137449b88e503b22becaf98ae283b3137449b88e50d060b24482905715ce01c42fe89bf165a075c04691908173067c3d8844b08aa1a5c57f8a3d15ea2bac58782c90cfa17d442d9057011a01c405c919081cb112c22a80b30d2e044c009937500ca1fb40ec8aff147a2bd40728b0683b302cc3f680650f62112c22a86970226004c9ba81d9147228fc51a867d07de03e409982d513e5076622584550d2e044c009937503b22bc457d8b0304421d2434183b109ba207449b829303be075c4ae964513850a4e225801326ea03e409982bd142504ce82b81332321076608982c9052619fc072905700e207644e2429385922bdc340905700e227040ecc1d7232203e4099c0851f210396164867f0bfa499c82b862f00e24934251808d136a075c8c840dd8c5a0b02059c0b30776089406e87df0ae61e843cf87b10782007422983c702660e84225801326ea019415c80e503b2289c51c8a3d14760a5c4d28a250376233c1e88a330c5e381a0ecc4011152044c00e845302660fe459c846103b201c482890572092401c323842702f613e4a5f867f0d3e2bd453f8af307a2298a0ecc113044a1ec44d889c31382271425185fd0cfe26d450892670c5e26fa072c2b90896004c9ba9131249a412c923818303ba269206ec72701660cc42028403077608943cd86ef0f3e044c03287f5074a0ae41a880dd249902ce393806508aa101422584010166)) (q (ReplayFast.packedGroup 6 0xd5c3dd8113071e1fa452b83bb2ba64c9cafe854702c9044e02480dd00760b6c00c85f30b16247c041c7e908660e3c0de80830e1e2f8461d81fb173d006601d82db009203743f4858b086608e411480b900320e3c089870f0106294c0ff8ae681070e3c3f4843306ae1eec04183bb2ba64c9cafe854702ca07fc4df967b157905964d4967b148d020e0418c3a822707dc2028be10b9a30ec0ff8c3f15dd0066024803b04720b6c06e87e90b1608a405c84330226006205cc405080602e45b0872902661c3c9dd401980921fa427582290b1610cc221920f00f62f84585801902662f4433e926700da3f840248be100323bd43f4800d02fa4c1c1c7875482270b6c11c86170dee483c03d8be10266147c5e840dd80760b6c024858b052e037430b83570dee044c0b28b25009200ec16d858b052e037408981970266059437b840503ee0e3c13c82db03fa2b7c0ff8a4e832f00ec06e86f700920b6c2c582970226059468989191206185c2028197094a1b2432981af03ee3b6c14b80490076037430b82db0b16044c0b286f7032e129411c835713e219ec20284010c6a17c410d93d8835f0b6c30b86f716e9065e01d80dd0dee012416d858b052e044c0b28d131232240c425891112620d5c30b8239080a2b6c0cb81af039e0764564821f0cfa090419286c483b3101420184010e522c8498c86ef06a228bc3a38b2c839f1154225867b0d221b1c3108350835f10142018401193618d437787470eae3b7452f8a2f075e251c98c41978076037437b804905b6162c14b811302ca0d5c30b870f0e262b1c52481ff164905963dd87d315b5044e37b861704721f741018be108661c3c389807b0fa62b1c52481ff241e05940ec40dd852e00ec16d858b0472012456984a501ba080c5f0870f0e2601ec5b08ae714a607fc90791e102ca0b9206ec29715a6129401d82db0b1608e4024840508062c2c3e0843301ba1ca409985f3022603e49ae863c8267101420080190bd1044e01d82db0b160a5c5698b0b0f8210cc0248239094a03743948405080617cc3108ae701f21bbc389807b14a607fc8fe40f9880a10043a38757165a299c51d83af188d0376585858b00921154221844b0d2202e4579867d249a3b1497092810eda18ec972842502fa01b47df403b88aa1014225840101ba1ec40fa80f900760b7c34a8265279100ee62d8363001a012422a84530886004c225801d07ee0e441c281310076089c9fb8cdf032e06440d786330006006434886230ce500ee62d836307ee112c22a9643080a004c20093750d2a4f24314803a81f31ec40248203022609a4160852305660c543d88269058203e4225801305224dd4396804904062e7c15e90571f2204cc1c2807100c609ac4d681cf12ed0b06396804904060b7c5cf8385056609ac53287bb14d90ace5ce8a3884d3012425e844305660b7c0368269070a0b04392830714750b0616f82b70b160b0218ac31506822c0a18ac6810d062bc2134c00d142e4efc318862d04d10b062298405080600741c783eb07221ddc06a8131051a25c44bb826b12d90ace2918049070a0a5c18a8a3a852f06ac0244269941a101c4ff41f581ba07d44ee804913ce1f4c60741f5809207d44f783bb01ba1ec439384050806004c02781df033e166c15b82258b161dda0fac0dd1822012206ec04908661fa4112826913ba17cc4f384a50fba27bc22a844b01ba1a444f1867d2595037621987e913ba1f9c4f48b5d1232240c4f384a50fba27bc202840101ba0adc363867b0d024c644ea40dd8866279c3f489dd094a1f744f78405080207d498c89d501ba1a0492641f588661fa44ee87e713d22d7448c890313ce129433d81f50d8d09a60248433080a100c13487290f0203e4149c2350ee100ee01d80f92cd509a621983ef009210cc3ee844b08aa1a4413282690092110c202840300da1774b35877084d3004c22584a8844b10cc1f6843307de0892127d6791b2635640448e60844b100420280490fba00642f487e7044a0364123c70f0f02171a112c04919b208943c08002844b48bc5fa927c83fb0d5c10f860507ba091a032d249246e17549264049809201940fe8bc524ad07f6329804900ca48a400180650092110c0368bd483b32b4c7388a2e809301240ec89e703eb0b544e841d9859a0b6c50941bd94a607ec50b41ad863607044cb419f83be4d0a073c0031f010396013957281bb0b6c16489d481732dec4f18af10c2e2bca00cc4550032004c225801d080226e44d58690816f02dc4f382d7150502de16d82dd13b102ce9e480e4809302cc0cf83b7016e07dc0de81ad0ca602e402487b1044e019422a84050896100420980dd03b207d45288afb137a06fc2f988630b8e4e445a089130da21b64556971f2732255c073895c83eb01243d884550896100432f81f50be61acc358869b168249320ecc41303ee1014200931b00921ec40ec81f50cbe29444de8afa83eb27dc4de8a1683b3194c02487b1080a17cc9c881d90cbe283c2fe8a1683b3294457d8aad069a06fc9e8968a833f02dc0fb81bd035a02e402487b101661014200841301ba1fbc98d819f0cbe294457d8af1137a06862f986031771067e02487b113ee283c5098a170bfa26f20b3c0130896131a05bc1ad0ca603e411a80b70166089c032836304d20edc00981670c5e) (q (ReplayFast.packedGroup 6 0x4ce0e0838b13250456069807307520d4c03087b10bfa153a065c07301a60d4c030801d00921f6c3d88a51148217f406581970d961cc448e93cb07aa07041c5897281970d4c49b893d122a4f2c39883d50dee07040e38a4512e6032c4a640f980e60ea406980610ba6007402487e50f621d3c08a8a5101f2059208ac353080a23cc2a788870be60364432870f0b9a07dc0df40f986a60f4c49e40d380e6007402487e501a61f6c585806115f619f416e8a53068e0ea43d884550886101450b83cf110e220c43289311a2a1e5457386cb0e1e0c140fb93f50b9d034e00e80490fb61f94585806115f619f403982dd0f62034c1c48a6681a70ea43a78795127a4f2c1c981ac80c301cc00e80490fb61f943d884050802034c57d8b0b15e60b741d481330be604543a3875701f2299c2518a990c5227a41a78061079d045600e80490fca034c5798729080a100c08a8a5305ee1c4c3774115803a01243f280d315e61ca40398afb05ba1f6c58587b1080a100c08a8a6705f21dc208ac3a9080a1004479874f00c3220c49880610f2a354c51d40d380e6007402487db0f621014200811515e22c0c09983a90be6052c528958b122224c406982f9066629942f8874f128d034e024872901a5052e024801d0fb604cc2f9807316060ea439483530f620064202840308020bdc38986ef0e8e1dbc0a58911123a24c49e58795079e19ec98c82b882971cc437b93851559045608a814b0e52012420284030b161dc20a5c2dd00e5045608a807306a6007402487db0f622bdc16e83a906ee293c0a583d5110e245439886f702262aaa0a5c1c10726263a08ac049080a17cc3048617048e2fa2039c049003a1f6c00c87b115062a3c3f28a8700e6034c17b82f9148629641a686f9022a24dc48a8d130e6217cc2fe8bec822b1d3c1d7840508023b743ca8115144d01ce00c801d00921f6c5478a830e5229fc33e844b08aa590c76c401d809205cc0a584330ede1dec0398019003a29e4202840315061fcc25286ef1d06162c15b8235000601ac6ce808b1bb9052e039801d00322a0c0a588bd1bb501ce0b9878b009100760d58019003a05cc0248405080601cc1e5822480e701cc0d58019003a05cc024840508061ddc0b9816b1bb901ce0d587b1003201240cf81af1bba362403941af829606ae0b980490f0610ca0cfc1c1039626220b9c44300da05ca0cbc19714a1059e113816682e705cc15b801900921014201858b029610cc3f98770832f295c0b2c40508023b743ca8a210cf619f498c8a4e82970064024814b02ca01ca0b9c01902e610cc3f98049080a100c3c0829282fb0ea41d18a6c82e700640b98073972201cc53c41738f620064024845508861c1c0b98dad02961d4c339878c82e7065c0b9817c832f01243838019055a2f840a5417d80320c744ec417385ae301a0a5c31f084229e2098c2d105ba284a08ac67b0cfa4c6453f40d3880a100c3b84073950e1f4c541401d8e4a1c9c2864019803a0ee41da801308962214198833b00e6110c0cb87ff003201242028403071e1ddc08a401d80e6110c0cb87ff0092114c2028403003a0e14098814b02e60fdc1978327035e034c3bb828d12d905ce0a580730886065c3ff8049080a100c3c085dd0ee259ac29882be829701241c2838f00e6110c0cb87ff0032100c009844b07de067c0b981d300fa05f408ac779003a114c0988983136e035452d8a03029604540318a2b1e7e4fdc16689da82fb05cc024819708a6110c201878911ce14f20b9c3ef001a01241c780730886065c3ff8019080a100c00e80cf02e61c44268878b0356242c2e78435141a05f42db8dd31ba21dda0d5c0490032065c22187ff00e60e3c00f81730e220074067840309a21e2c2028013042e53ac2e34173803a033c4c18a0302e6018c6a48f251a8e09fc46c8f34833f00742298131033e075c0d580cf130626dc52d8a0302e64ffa0d7c01d290506ae3888403003a067c29a80cf09a1034e1c7832f06c6236471a890a80e70fb4069843303560a5c03987c10f762b4a039c073159d06ae06982b70b1601240d7871117c210cc56d8b030fa606ac58541af81a60adc2c58433003201245518aad0f821f4c55b8ab102cb1c1c5f040d3856e162c22181970ffe0064024840508060074069813d156e260c39387cb071e03541f581ae827b0124089c4030b91034e3c782b70b1610cc22181970ffe00640248453080a100c00e8113071e0e141f5813102ca1ddc09e87612806260c069828c827b100c09e41658f761e3c22187ff08aa112c39487252c862f444cb8b9f0cfa018c6c0413d8ef230da089c019009200ee2018c08803301241c784bd003a065c06a81131cfe110c3ff8019007601240098993027a2b3c0e1852502ca3cbc87b8f372182371c6e48089168a0fc427e8ffa832f0e4402441658f621f9c5288afb0e0a0374111411380920e44024838f097a007406a84430ffe012400c803b0472114c00f83850262084406e811303be0594146813d02fb10142018db51b6e1dda0b2c0191325044e11c890c81bb29440fd8a12803301240d580188107065c18440198076012406e80190be60b6c2c58083022605940be8a52835f1ddc146417d86920b6c0be819790ce212c121417d8e0a0c120b2c38f0091044e024803b01ba1fa400c85f30866) (ReplayFast.packedGroup 6 0x3432c41df801a36a2079c00d01e5038e00680e283b300346d741d3801a4d420e7c00d03e5072e00688f6838f00342d341c3801a55720e0c00d224506fe0069178837b0034a1241af801a4c7a0d6c00d08b90086006802083571e742ca419f856a0cf402096b8813f027c0cf808900f240920d0cdff23a5067e07f809e832f00dc12f86eb29d6236c18594f6830b02acb5a417d912a22d411b41738532191c243416784ae01e42e1924f05ca444c99a409f813e3d720b2c4d913d622443008adc81ff02548c340dd9eae02548c040d99dd23d540478f04813f03649c691ad08ca027c241919307f658b4b418069235242ec0ad912109e6190c0c2843f09424d8c0b040d9813e0364034815b22424e34b1680dd2d0603fc8e3919704ae0ff42418427238213cc0b983fd0c86059499490c882cb120c35a8581297d04f6074859b0ad103fe0188165027a46648b680ff217104f601883fd0906109c0b3813d02e7190c0c2413d827a42d205cc02d0171059e8609175050600a405c416587fa467c8e790c522f6109ca87802b014253a209ec02d050602e204fc09f2049036606c809f2306023c81040d9813e036409e962d01b2023c8c0842708fa0ff46849683216e190c0c2814badfa448209ec08f271a463a06cd62d203e4e348168d09084e11f41fe86432d0603640344133884e10ea08ec4c10a59027e03c962d013e5814148952102ee14c49c6800301ba467c8c991811c0a466435c827f0c860ff423e8e25084a209c8cd8125224213cc4578871297e23a42938666813f04743298003235e464c8c08e3d2342027c8ce962d0265027e13f842b013d04ce8cc827f006e19041fe813d224204cc092916d23364cbc2128826827b003414a827f0c82119402c8e0b09e616a466094c722da07aca75825f2d06386c071411da71a0472099cdf110ae191c1fe9121024a04f42138132827b4664a5b919a826737c442b88b70d5a0a542d7872108c2145c2538e130aea3862098c02d12550476463919e822b12e4b5a40d982b603647f6411395425a8412c82a50a4103e628095c281bb118c23291ce81b3061489040d38456188c9cb40cb80f2417a063c4b5096e551c2f540b988d6190c0f6935f1132224442b8871023a1fda05bd22d00064142059c08f1e21020e26b83fe80f701ec0418095010e46540019022810701ec8c28889230101ee04280930122412c463922680ef3d6c7ab8f55011e231c782407380462594033407181124122030c3ef0fe9012630b8b74807705b47ff401f82b6552200ec4271f5100662788cc080270aec03b8d14801b006400e8a8300920034009801d15f6007c01d84330f7e2c0c5f081310b15007e2f9840508021b6438780b301710076009800d0be600ec21980190092101420086bd172a162c5f080b90e1e4f2406c4013801a17cc01d801d0092004ca018b5b00a10036030803b001a007400c804901a6007c5218a7d00e2031ca018a7312a2101c537896f016e020c4ec40718032018400f8a4305de034c53e807300760034219801d009211542258b95150e1d4c993871d069a032c4d88a73080e29bc2728a7501be23042a3946927e61eac48883a1078a2cbc56c886d144e18a410e89d8803f034c039806100760034219801d00921f5416e858b01ba4c9c5f080cb0e0e2ac45298ae7138a101c1778347074e2a642728ac10e46037c038807b15e6044c51d801f01f2080450b401f803e085a07cc049007600342c58be10e0e2b9c203844b00260074993807d23c6038407c4113844219fc14d40f995ce01243a9803b08860f143d4806d142e53ec32e8f7a80f71014200853e80e301cc01d84330faa012400e806101a6037499382dd0b162f8438389c515ce294c225801300fa0064202840100f627a40ff920f0c6a4c6c51d82e900e240ca06ec2dd007610cc3e1800d003a00640248b9515de295c0639403156e13244b1896f010627ba069c073007610cc00e80190092004c38780d30b162f845ca94031b5a013a069c01905ba0b544fe407380322a0c024801d007610cc0398afb0f7e2c0c99389c3074e06ec3a9806114a20d1c0658aad09ca2afc06f88c128d2151c48e87ab27960f1415c83cc819704f400e407380c2294401d800d003a006402480c728062ab44ae807315c609dc54b896f016e279c041c1ff010501ce024801d2806257401d80c7155a018452880191b5a02dc4f380dd0105018601d8433003a006402482f70e262f840308a8316061efc1038afa80c3012438982f717c200ec219801d0032081c5ca403b809200743f2806101961c4c08a811300e6034c1a987b101f20ea401d83ce822b174c20285f316f6036410785cc8077220c4988887122a01cc1d480d306a60184024801d0f621cc436586f70f2a19f401d4113826201ca07cc0cb00e6034c1a9801d00921f6c3d88b0305ba03e4089891d27960f540e083931339044e0698061003a01243ed8b030bfa01cc1a987b10e621bdc0898ab681f301240658073003a1f6c1c4817c8197034c0308073003a01243ed87b101962c0c52b85fd05ba562c48e93cb11e629b41c58b0d1339032e024801d0196006405b82b7089611543ed80610ba61a440b382b8819701cc1d480f9019601cc1d480d306a6018402487b108020454532813307aa221c48a81a12b15))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3c82e907f06ba40e2005c355056e162c00f938d0c96261c1f5962b27ce0a44151829f047209840058151006a1b4436e85bd2c8500d614f82c08017007c00580cd0bb2087c044842706d200d401c8f3d027e3dd210fcb5312ca0d82005c031003e0b1404482db05ae0da401a800b1e7a3db45848f7480170b6c018848907fa00e47a08f9b0142002c40b88b31f3a0bec19a8fa4807300a401883fd0406224444d8815113a5934b12817709aa087c23d803902120cbc07a421f80520ff4050821e806b483c7cf8f4b1fa200a401a436980620ff47918f331a923c9c01684d903da523c4488815113a1fdcb269625013a05dc26a82ac858b0ff41b0836906fa1fe41bb912923da0b148ff437d9e8a3e5c7db84290bb22c221bbc3fd0ff20ddc27a913e86ef10a42cf43699f76483cb2884f522a90d8687d90cf21ca3cac1aec4290b490d6e21483598b6a0d5e23680e486ab587c180435387de164a19ac78112750c06b7b8f39069a3c4217ed25b05f7160435d84a6843f07b440041b391fa3c220cbc28101c904660438bd4806b118c21381b2803f007c32a801f04be170c64d82fb271a0bf420880350396126c03f803700fa22140cb4035803e097c17e82fb0b86326c77d938d05be41e404a904c803f00d417e801f0822046410f809e85674e34788421f80f24e340cdc0931e2104669b3801e806b007c03c938d05fa0c0200fc035003e00d402e84110c96046424d8e73024a01fc01b964300fa22140cd8267043e0acc04f809701263e047c48f251f16109c5f542b3806a017408c807f0c96126cb218037110a01f40cd821f04ce049473982b3230a47849138f85248a436c923828128524d946ab421f806e087a159c035023239cc8718fb484cf11d428381d882330bf408c81a984da413208cc2fd20f100d69c6803505fa10442ee81a90396126c01b807d02ee099c08c809f012e024c79f8f811f123c94213882c8233126c01b807d02ee177415991e12262489c7c2924521b61764140811885670acc8ca832781223e5a133c49b006e221403e807f00b6192c0de84e911b618a4133862f0d2255ac696867085670c9c146817505650c9e89080911e890ace2ec849b006e01f40bb888500fe0acc43f8327066a358cab5947d0ff60d9402b4335812209f48da811921790c9e212832701223ed2193d1b5105a42f2159c5d905662d547ad83271f7215e441b42b3812209f48db93b32179072e3a6834928bd06a601a82b300b6126c1008037066a0cc403e81cb03510ace17e84110e9a0acc1a4c097013d0acea2e8348806b00d4329826f0c960acc24d942d00fe00dca1a964303223aa21a7c6e921be3e2436b80668567587c5ea82fd006a587c136c0951e2104ce0998095200e413c1218ff08267109c2308cf11e023c0c01581b302660fbc159403585fa192c01a834f20f100d69c682fd118a00d482e8f97244e43948f69279227e126ca9f94350ff20a1c72e8eca806b0bf49c688c50c96176401a849b2c863ed4136827d05024782136c49b286a06440bb807f285a54fc136932d28fa015c212943f06a343dc8a893b3259d09b6759826d1bd624846e140358bb2412c7878d9b20723fdc83d828700e6061c404880d101e207c9b18034869f016c24d8037286a590c0de892f2a690d266b182011e1d0bf61a482fd082202349b3809e86930bf4208808d013e587c1a482fc869b023c7c3424388c2109c121434980de023c5ea42fda71a0d2417e8fb486934d9c1a4434b810e3dc21a4d61f06750d0672b8f9685fb02148d942f185fa0bc219dd2430667021c7da43018be61044180432f813a20ba196d32d290d0c06787905d255e038210fc1bd043d081e26a8de883f31f4c5b34103805a08f424d803726ea0a4413d88cb086e23f206dcdc51b861bba060c31500362fba05ec199121d00d6260932b0046052423883fd1b3e403427980a112420584a1081f9018202f406d83ad006a0c0408141ad835a081a193d38d1e55029605380a50a250c9602e80a500410c8e34a8ad905550c7618e9456863f3c947938ce71e4500360ec800d16750c7619b939715b105660ac856a8637095c207431586222f2a184c42708564a22183c0791d6a109c8324245806e0912182c16317de0c44085930c85ef109c7cc42ef8f1605c4188839d073e0ed41bf40f9924e0fd43f980f9111e5cb40c9873b128234f42f0932485bf35a47888d6d1df50b5e20882d685b711842318f9a85af10ac8b142cd8c8e50e20e6c5912a26090422781cd28690b061518343265a198a15fc079210d0aee03c908e857357a4ade42b5945a3f0a159c5811e3908961128fc8855b4cb49d8429b80f240fa14bc07920790a4e1f58b4e84ff23e43fa42798b2250aa0b4c19502d109de3d28696846308c420441738baa05ca134c0ab2e3d09662c1809e801700a4005424780f24252121c133161216041f7925a84831dfc5f38934846323ac321851d2b3d08aea9e82672a6906b624b81ac8453004401c8231042106b628586510359089635a8fcc8403126c23a864b03b2590c3348200844701e481d4221a06a01e48ef421fa8fa236a10ed06700f248c210dc7210e461052103c4972c864d4c0d64203885a5442100c78b0cdd05ce018817283ff1dd4aea400d801a12620fec00d0cd507d600689ca83e7) (ReplayFast.packedGroup 6 0x236c6228bc3033a16541b58d0d1a2108b60e9822d006908ee0e9803500f2025c0498f80845b000410fc09700f2024c7c141d3806a099c739807901ba03fe04f95eb00f2087c21680ff03a5087e7b180950369074e7af8ce71ea900d69c6803503a629c40e98fb484370bc4a2f874c840f0d0482e40eb88d203aa01ac0352366074e9c6820703a600d4812420781263c440e9c08d03a507f67bb84d91fb1074e01a80891eb9072e5dd8bab05a62ec20d9c28104f63e0a0cbc00100e10536b1e8e6524e504fe046809e806b587c01a40fb885a4952075cde1119a0472060d07b030e3fda01ac8c50069020e043907e806b053483c814d067603040a6819701f61764af58493007a192c15b83eb2c564f9c2c5964301060a7c11c826126164cb401a813f0b2603ac0f3894526de10948fe859f258d03eeaf584930c96590c19d88a101f5065e0a6927681f74f9c07d808326150536462865304de05340cb81b31e7104860a4812083670304249864b2c564f9cb218083053e4cb4985813f07d60304af5803d01f6164ca5a932103ce04d4078936f084a417c8439091279e04847fc4197811205320c0c0470685059635f8b42829b053406095eb1c7e05949be82db069a06cc78b41659e0e023c7b5414d8ca609bc06084930c96590cb1593e701060a7c130930b265a00d409f808327ce58ac06095eb01f603aa09fc4930c96590c064819309c6179434780450ae2005422295c10f0e06b2075d5eb271209841f58493007a164c0f3894501d6108c622868f1f9a00842698a8c8267184c78e40fb81064f9caed82c1270e12b49e6401f803e3a7a060c00125423ea4044906e806b0fac01a409da72e1a4a038c07120da48da038c0711e1a023c7c14071812a01c2040c47f090641ca00fcd6101123662005d643010100069c680010936002c00f841100f2070401b85dd086213a2000c00b003e1044000938d013a030412b82e505d601d47078d65010a368203ac25700e90276000800b271a007c208809f011a024c0e58d4504ae0b941758075845208b2000c8c50016007c9c6836700ea03ec000907b20463c3c238814720ba10a42da81968003002c9c6807501f6007c1b383410bb20274000938d1f690276005938d00ea03ec1a0802d07fa007c1b384290bb213644488031113a15142e981ed0fee226c409889726c62054325804b014202740428b551e8a355c7dc849703a61a5434882910f3a166c6cb409da36a04cc7ad400188521364448889d0a8a226442185b5005a00c41fe81ed0502167c0b287f706b24d5c302809d026a0bfc630800120b2033a099c281285101d69c6800b0822027c03a808d039501d60058411013e024c046865304de11f400f864b271a0d9c16d82d71e162d547838d4509b2160c4488895115622d417d81812bb61e0499480751dee0984069869112821e3c3ce8f1517d613c42ac8555009605dc10340fb814a3dc2060c2f10395029681c808522e1020e15183df05cd002e005938d010603ec02d849b285a01e4739953f038250d477d81770db63a1475c8ded1aca39841bf846d04fa4ecc6e2810b0622058c18a82ef01820e7405281fc81f7020c07d9078824315dc08cc4f1006503ee005938d12ea04649c68fb50107002c041849b0ca609bc77d864b2c85020e462808281df268c5a340838106007c04a808900160c2459b8467271a25d48278e3f01de0c444c581630216053406b925b200e12f42c0887881df0254044904f08ce11f47f881332a1e38a444a9051116a1df417e408380164e344ba8f87011e0b7a019c4c1005603ea005c00b2c3e0b1424d801f082239cca9f8037286a4dd40bb8291065e00cc04191e11ee2433c8f69129240209f423693b28107126ca1a81772a7e39cc2088083043e0a1c077846d222a08f41b0896506b503be89f927b01de4392041d2271f0a44c492390db08da09ca019c411003e002c162832f093650d40bb953f1ce6587c037808300660484091c0951ee50486b0f8f6b0442432c89391e708ce048c49c8243014213e409091e510621e2c44a93ec8107109c21582d7012a48ba019c01f00660254041846111fa587c7e34083ac3e02547cc40338822007c005832f0ca609bc005849b006e4dd4148943502ee54fc739961f058a01fca16801f0822192c1aa8461027e03941218033130e1ba2019c46100663e349d9926480670284016846103da11f41fe85b5040627ac9ab88991122225c44d823b047e0c0c42b889d0fee204ca6f8271043600cc039843d0c920dd47c584bf0105039623091371e7e16d4140893901c904fe7928dbb21c2167c996813e86ab3e0486b912d245a119c139421f9f2e3eec7b8821f02050cbe2188e7a860f118447e42c580f2002a160c3eb2bb61e043718dc12b95087e7588f968017002c1aa801f0822192c4c3962b02c60a8c08582b70b1610c4a708aed01a330c4068413f84725822066c1f3068500e6a4780ab0041002e1aa82b70b16007c9c6864b0016261c1f5962b27ce08e4130803908fa0c1c21580cd1a8a3c047858f1305b62c2401a8f02819b4f9c130962b07d6192c4c382b708ce048c06682211fde363414b8b09006a4012066c46727ce08e432589870b3e033201ac151006903362338ff320c20a04a1488111016210c459820505f616a4aed906a8073)) (q (ReplayFast.packedGroup 6 0x9340d78397073e04a49d381750d2e028cab8893e85bb0b2401a85c5065e1d0c33687f50c9a0b0401e94270892124c138864b05d6496c5fd834105ba0c4408396b9072e0d0c9d3873685bb496c0fb80e3041a0b7418f4341807a013a164c0350b8a0cbc3a1866d0fea19341608449007a124c325897524b60cec0d793c3083a108c02682c903cd0cee5fd82d505ba3092197c03d006a0cbc1798594865f00d433685c5065e04543fa432f806a0cbc336830b072e096c1948479092600f4138864b274e4dc411f836f04a2043464992bc865f136c01a431f9976323c5f18cb90c2e26f218ac64b2c8619c43c3882a861f08ac3d28570801b382400643098a122cd2183c3631c350336185820d01990c0e22284930c9626e4767869729f2502a092c1250ea246fa178c57f0aee46d20dbc5871bfe15ec8e540df9a0e32e46778c9717762c4c06f81b7076507e60fc82f085ff36b417541f983f22e5c3eb8b6483f31f640fc42fda4f215dc93d42f1970e2e143ea8b62859f081492d82ef16522e141678b3c84f709ec94142ef9dfe3d444b290b283031e643cf96b52a9a008405584b703010b9e32682c08287050c2be925c85bf346c68c87b919710b6e0ba8383256d046608c8f4e822b4ddc01e88f9009d03ce249803d04e220cc01081152a8d0156249803d04e201549b7820b01e65c7a0d5c7f503561fba07fc493007a09c402e883301fd08be3d98d1a81ff017407f4119a79e2f5408c822e859308ac9c142c78b0215ec7e7808921250b16249822b26290b064bf82c11a3a1f5465e42c18f9e1f343e38cba850b1ed43e68cbe84f309e4966427b8bb2456c96b88791f8109e692d808f012a3c720b7c50b02dd09ce95e821a84e31cac9f44267910a086a041d24901063eea130c26105aa0b4415e8c6c84c3098460b82c7184d098616e82c918250946b328efa8437086c06cc0d91dd2025c12842439a7a25142b289b8847f26e41558696838b08240e280208477114434b422d892608ac3d281d284570f1c1e18696843f3aec09640f5ab2203d210ac46705b5081660a8d351a2e1efc65c41d389261a4420d8570837f003c00d80a3049608441878343128252820dac3431df237a20d9ccc50ab6330c14287c719950676151819c83435a54b5b943c833b56bc1dd82e2824b269c0d04123a4b6245c89b4103a84615d45de40ff9d76551a072c095247d037626a8554806b4e3407f80e50122037408b803481ff03747da40e581fe57ac06e803500f2040c09180e522e246147ad827d237211b40ce40e581fe00d402d883301c9048e08180ff006a03748ca8e8301c9040e06e91fd01fe57ac06e8035022e048c2ec8103050e04948dc819d847a07b44f584252d390496af5849b1ce650d40bb92c72a7e0a1c0928351045623f2092c23d024a39ec212859e824b0a1c2da8187215a05040f68ef08207126c7dd8f5b1f6e040c2da8e73286a10947a281771cf637e4795412381ba49da08bc079248503fe06e803500f2000491b8fa71d3a03fc100811701ba00048fb803503da11d40ec84ef04ce452c9538079246e0a1c24d943502ee49ac23693551242109473d90ee81ff037400091f7006a01e491b8fa7050e009495180ff022f02448d240ff88e23a7c74e849b1ce654fca1a953d229639740bb81411242019c877880902c64cac89d8af881bb4e3406e40e580b6099c7048037093603fa06ec0dd006a048c07240ffa85a50d408b953c81cb01e48f140dda71a03fc04980ff012a037407f8035033a049403c91871c1257ac329826f006e01e424d805b285a50d4a9e811724aa01e407d802508ce16d426c80e51132226c4218813036606d208bc8350a0a08541bf8116836b01e4374834f132a08e4a9a41b3804a119c0a0954481cb119c26c8899108616d401280790502081407282392a6a42a206ec03500f206cca9f80dc836703fc04a81b5006a067470481250ca609bc01b80790936016c03e888523022f749158191036506d607f819d024a00d404a865304de00942338e09006e01e424d807f00fa22148c0912d265a05dc0a0828106aa019ca9a88091b56058c995913b019d03fe01a807901fe025c7c340ff806a03fca9f8f5c81ff0674af58125006a01e47cc80ff036a3d8c2a48f54836b3824af5865304de00dc03c849b00b650b4a1a953d00fe064408781b50a9206cc7e841b588c2194c1378f8d1f163e2421684d9112a22d45a3925b07c609e207fc51501fe3824af5865304de126ca1a953d02ee06d49be83071f8d06d623080791f1a3cfc7c585b5085a1364279847f0aea37e444888951e4a22ac45a95350ab2277c1b583630f1e4e6c0b241b3906a1414281837f09ce045e41a850308ea192ca5381bf0ee619bc38b83e7022d06760008035033a087c04f419d824a194c137803500f200040d9819d08c206d404a81d28457109473d41d3893650d40bb953f00f248f48978e5b27662eb486c41b5800200d4092819d08c254fc329826f00f235847d68f831e8606d4100822b1f563ca400e849e836b3ebc75888fc833b01e47ca80952449049601a81250476074c01a82670ca609bc116819d012e57ac73980790369067601684610b6a080c44b9363012e01e40ce80931f1106760498583085a3824739803700f2126c7c58d57063e0c9403f807d110a) (q (ReplayFast.packedGroup 6 0xd40068013002e01340f483930ce1005e01e864b26de03b40e240138092005401a8493007a09c412889752c3606c400695f122260154026932d26de0e8426a8205078a004c71f826101f6005a02ac035001a085c00d801504b6124c01e827104a257c40f881e7099619c43c387750dde192c45d822b048612ea024c015001a576c9c4404798de1edc638401399ae324465a8c73068e004c6154017a096491c7c2913121b612341764015806a124c01e8271001a57c4889801507b62eda00ac035001a576c2c982190926192c00a8017072608ac0f24017801a19c200ac00d007a00d42498271222657c45db400d892600f41388035008e005400b810704ae00d4249803d04e2192c02a800d0612031ca4f4017802a00d40238d3f002e012412b825b07ee0ee498a938d0435012600a801700920ce419483d907724c5406d803d1c8d028e09281b705e250748db4049808e34fc00b8015007a0124a3783f6809300d40238d3f244619342e280170ed200542cb81f101fe124c01e827103ee192c15b938d00f20f940ff95d5034e18cc1c889b9036a132c1468b29170a3b8c5c58b870f76012200bc035008e005400b8257041e082c05180bd01e6016c063c059043502f63ba837b072d028e01a8257041634fc2cb84930c96193405187751a5a08ec07940a3806a34fc6d6820b041e095c1cb93a701ea2a3453b8a0705a2496a02ac8ad038259aa00bc035008e34fc00a859703e2171407f8493007a09c40fb864b24464dc4326801700aa0ce40ce80a30eea5ad411582c515b202f4540954701e6031c258820d019a044406dc8450435033609480de817b07c42e280ff24b629740e540a3808e575202ac03503e2171407f80172446124c01e82710c9657543ba8d2d2d6a26e434b834301560dfc03682eb047e11440ec81c309620e54b5b8174802f0ca4185836f019a04343ba837f072a4e340ba4015806a17140238d3f0ca6015439f80a3002e0f6c05e85a1092600f4138864b05ba0c24b8f949f0326005402240bd87b6041200bc03512ea586c0f885c501fe16a4249803d04e2000432980bd002e045417c86ed0dce09bc2c585890c1e3acc5b88b3101b504561268493007a09c4128864b0612527c00a95d50eea5ad426f830f055a158411f40179a7e192c9118309293e005400b82112d7a132cab096b50eea05bc3d18387151a496c177896912d60b2c4bc40bd806a124c01e8271020e082c126825112ea34fc32586750eea03cc22c8a81017a496c1558260820f192c9118309293e005c07e82108147011c0518035092625d401e827104a20f6c32586751a5a08fa082c493007a09c491182dd009d028e0238d3f0b2600d4249803d04e209444ba80471a7e192c33a80a30eea0cc43d5823e81eb551c3af80f2819b08441cb801706fe1d7caa340a3806a011c69f864d0b8a124c02a873f12ea00f4138864b0cea1dd4b5a80a3041603cc5658a0714ee2a04169925a8147011c32580350cea1dd469f864d0b8a124c02a873f007a09c412889752c36028c54082052a8e03cc9d384b5041a2dc41ca841d026a109408c40a38676496a02ad371014d011e01a85c5092600f4138864b08921114336942701ea028c02388250b361e744dc80cd0e8606ac54483ed163e01540e9956b2815033607a80a3006a1124222866d007a509c023859b0b8a0fa408a81aa808f1714249803d04e207c4325804715120b740eb8051009e074c0d7971f0f460612023c493007a09c4023820f035e0e5c1cf81db03a201440e9822d04d24eb2023c493007a09c4029804f045a075499681d30aba011a053c25b06160f9c087836e814703d433680350b8a124c32580cd020e1d0c0518a89014e507c1fb40a78c9603d401a80cd020e00f4a13844504ae055a051c035007a509c3368479088a11242e2849304e207c43258157041e06bc1cb8105014e028cb5a837b2e3d055e249803d04e2014c027822d025a0444ada8342825b138cb4b4107806a03d4066803d284e19b423c85c5092609c40f8832b0652096cb72830b28de041a094c1290d7a1b049634129a4861aec92a4107872e0e7c08281a102ae35d2082c39f072e132c64981751d9e5a7c9d640cd807a509c2228449092609c419a8975017a0c0c9b887a32d6a137c0238569265a03340c9971f06860f9c1b740f5825203d41a9859481eb00d42e282c90e86192c2498129151200f4a13866d088a1124138831f01ea0fdc3f681810f32006c0f7820b2d6a0d0c27084bb2376132a07ac31f0592192c2498129151200d401e94270b8a09c403c8257020a0c440df96bd2d720d0c0d0810701ea03140d34105806a0b2409483ed0c9a01e418f85c50e8600f4a13866d08f21114224849304e207c4265832f068a038c088801b041a03a416d839d025a4e9c1468b6b17022e2c5bb8b17020a2e22197d46300690c7e01a864b092604a4544803d284e11e4224827112ea09441f7864d05ba013c02a820b035e5c7c21280a303e6078c09a8119823238fa16ec10900825ae499642c9825200d401e825b28dd08be68b822f1a3104a601a803d284e19b422284490b8a124c138832f0e8604a42c985950fde262c0c087990f3e132c00d81ef2d6a55441a14129806a17141978743007a509c33684790892124c138864b0fea0b2416e8257041e) (ReplayFast.packedGroup 6 0x75c570954d06fe070c1ce401783660036130925a801719c42e285bf1dee0004005845b2a6e005c1f383db2a9a003401ac2dd2995005e4ba800100161d6433885c52a6e116c2df8ef70e7a19342c981b324b600f419d800da626175c0d7400b8ce216fc77b80010cea112400583e707b6553416e804f262606bc50a971e801725d433a84490ce217142df8ef700021cf432685930582496c01e833b262649040d740018c96002c00b801301a600343298001099a126cb218035049221fc03a40d389360aa413b40758b860d0ca428e1a8027002c01a85c32bb6002c00b8013006a00343298001099a044c2e180748027002c01a85c32bb603d40058017001a194c00084cd0c96126cb218201006a044c06280a30b2e03cc12f96ab0b86034ca7980130dd611141c98255059d03d601a96a10015005e00580352d560004006801700e103c6234811c81d3118c17d40e580f20912022c8410089036e3e7828481a7170ca7d40cd88c2080a064c03729d5031e24880c8818b070477d408188fa020205ec469107d02765f3944c80ab00ac500404582e2069200fc69f15f9005e00b803500165a841c78aa0802f002c01a96ab0002003407280708027170cb509543269a097410c400b8ca6000400684cd008a1e049c680130ca6000400684cd008a00d400b805b0016015400f80da80ab00d43298001001a13340228013002e002c02a80758936192c54496431df6033202ac66d01d1002e24d864b054a002a00bc001001a005c038401f8c9616fc2e2866d0359005e00f84970026194c000800d099a011401a864b2c86095c00b838f0d2a338c108401f8002003403880130ca6000400684cd008a00d412b801f009b0e3c10c401f806a095c0098653000200342668045013a574c1c7821119c61a4c00f801680274e3402680bd0ca6000400684cd008a00d400980552a7e00dc02881a3018e01d443f85dd2e3d01d66008ce304250156000800d002601c2028d3d3277e386a009c0bd0002003401a807904ae046c10c8ce3274230040288012809b4e340268001001a194c266878b00890136069849b0ca6000400684cd006a192c02680750b2d013606980550ca6000400684cd008a031402693bf0936194c000800d099a00d432596431df6028c079820481a700040068071018b015412b803480ab02f43298001001a133402280350c96031402a80d301e103ceae983c7078a4da2078c0c521e253cc45d821916de165c1c98255051a07e2069c0350ca6000400684cd008a4e849e9955506da013a062c4790ce501563298001001a133401a864b00aa126c03a405585d6015205ec653000200342668045006a192c2df85c50cda02f424b81ad00b603140698695044e095c19140c58c96194c000800d099a011433680350b7e171405e81ad00b60314175807081db00e4b5a40bd801a194c00084cd008a039433680bd01d3192c24d81d9063a2d02072d44b0069037eaaa82f281b700dca9f81a3019b0c1c1fb40c7a54e03947d740c58c96016423c81ac817b4e34038409d866e0eec1db809c8157523c99e403984b6082c01c971e80a7014c1af948e808b4e340224075ac863bea022c045001a000403a80ab1ac2396c04a8e9e815710c47124075808a0156006819680830cf4195824d2d720104a654051829a3994935404da55a3ecc04a925a808b003401a864b1dee19c4b2185bf04ae0bac00b869519c617b45ac8211067a10c40208050802f00d40068074802b1da417f40139f5e0384939400dabd6231401a84930c9600f4138800d2bb6004c00a8017060e011412b8a8907ed0116325821929e6549c1c783810996392c0b795611bad005e01a95db0b3657c4249803d04e207c400b87a500aa011437784df0acd01161898787072e0efc2b64017a71a00d4aed859b002e096c12b95f12226124c01e8271068621fc10d4017806a57c4249803d03e2386c10c94f30626013c08894f709c605640964015802600d400695db0c96005418380450256005c12b821a808b55241c882a6802f2e0c10c4015806a004c249803d002a005c12b938d04cd005e00a83290672004c006803d006a53cc7234015802a00d400695db0026028c2cb95f1092600f413881f1002e095cb8f938d008a1074212804d0ce21e1c3ba8d2d0dde02ac45d84bb097a132c10280c516e609ea022c0f104e5005e01a800d2be2444c249803d04e2386ca7995270686132c02780e90ce21dd46eb84bb088a53ea00ac035001a576c00a4013806a0034af891132bb6124c01e827103e20c1400984cb002a029c00b80bd265a0d0c0c9804501560c5205ec4930f4a066402a86ef09be4f0202ac64b0eea0dec0b74015a7424e2410c4013806a0034af891132bb6124c01e827103e2005400983db265a5c7c2c980bd042e015400d815103125afc10f87871c9502f6104838d01fa07cc0f140558026005401a8493007a09c4128800d27ee0c1426595db0c9a164c4ba961b0ce20e444948b4d167a2ddc024c2bd1aed004e00695db0b26004a00bc3130f0e1c6a009c03503e2124c01e8271001a005400b83052bb619340094017abe201740a880170626082475d81cf06f20634097401782a257c410b839f072a006c3c38379043e0624b8f4013806a0034aed961b002625d4249803d04e2094413c4013802a)))) (q (q (ReplayFast.packedGroup 6 0x42041c4750d0d0106017857b00121ec400085970086010403c918701060122054c6991a35020e3c8804d9a36013c3d683c703762eea020c57b0f6201043c880828087002401780010d52010c03c8049a71a3e42021c6a900834e3474d402f801200bc03c9168807311d43c5952f02be04dc0e3402f8012024c0449024802311d4000869901510026008802f0012037493d8049007211b400092db248e1aac1fd8eb91d6e11d43d8878b04fa033402188dd008248046f88cc126d613bc27f8100808335cc77b83db00820392021d24725b60a5495e8ea303224414212842f240223c496c403fac3e3f12004c02f0022002401f814f1f724b3c00092db03161ec4026924704fa39ac2269525015e43e41b89429266257ba01fc0110012053c0178001007e010c7e78fdb01da5ac45258f3081db062c0a78427257a3eb2026c15103160fac713403f829e3e7404a804c801300bc00880dd24f64b3c8a98e5d259e11a41fd961f1f72009c00092db2c3e3ee40a0803f248e09f432380671022202442b932b10e24d3c46e8009082e58d201fd61f1f72000496d8eb91d6e58ac01f82910632480206ec02f2c3e3f14021c0950085026614d91e6809b01e49164043805e0124929402f8f6200bc3c8804d01321aac02184752c3e03747da40df8d561e443d880dd800202f613e80d28087010c04c804d005e587c0328fb71f2e13c41fd80a6808700bc04c804d00221fe402183fb017a062c0a886ab0f221ec4000827d014e13bc097958518c902f61fd80dd014f1aac2458647052a02f2021c7f9009a49e417e804d002200bc04c84f1008649ac3558647052a37ec47a4043892a010c3558791014d037672e84f922a102f643a8854814f191c46a40998022045c026c0a701321184026802f0d521e440088001017a01ac04a801d046e22dc46b848b059902f615b86a90af6122c021849526ea0a4405e84a7084a3a8a05ec49500861aa42bd848b0f2222dc458868511ae22ac2e98855084610f406e4099814e013404a806b1f31013601780110f62000404c80bd014e0124066802d0d5215ec3c880011a3611d4230878b02d6037c07482371166224c206804d2c1503a6213923881bf1ec495e8ea315a2075c217832b0e8a06ca05ec0492451026605e802f0022000435486530f2201bc0d887b1006e02643d693f31dee221204ccc65051e026440d885c81a71a6463240cd8f5a20a40b440bd805e1aa43c887b1000202f423a816b0d32033205ec02f0d521e4400887b1000201e405e8163073603366328063173502f6354857b0f62164c6bb84cb19dd029e01786a90af61e443d880010b26020e0278d1b07924fccb0082c0805f00bc00092ca80eb0524a14936501e100be000802f2c3e02547e5403fac560a8414e83eb05d6016c26d824b1b4600fca838ef7035e1dd40c2404980f20042017c011000201e492c4011809200bc0088039ac3e3ee2008c049005e0044923808720f900beb0f8049002200e43c8848b00ea1aac04181dd0c8e00bc6f840838f62020c6ce800b2071020e1a58127001501d60248011248500e60248011000200e49264049ac3e0122028c0950165013e68d8b151971013625e85a9295d012600881a9011e00440448f86808f13c405e4011800200443d8878b130e05ac1f595cb0eb2550c0d9402f90b21a22010d3671fc1005621680ef019900463d882b70b1600041f5962b26ce20a403a8011277e4f9a008d61f001600040088015005e2c542c98001010608bc1578020805f164c17340158016004442f8001001a020c00a859305bd008616380a703ba321419f8c86802b020c15782c7014e077464287d1008d004600083eb0ce21b8c3d381b30e120052005d38d005e09e4005878b00220c142c98001005e002c0288011009e4fcc580824f02161dd45a583db01d90046005878b0016013c0178001055e4fcc024804d04be19342c98075070a0004599801118fa09ac655401180220b540109248809b013c00093f3009a01d2024c00b009e00bc00082af27e6170c041864d0b26132c63e8b33009233ba028c00b01a6013e027805104be4d34aa180de809f170c6d693d32742013a041c0110042020a017c001005e512a069c00127e601d2057c151025d02ae27880ea805f0f7c12b802f29760b92017c3df07e200ba053d2d50aee4b6a03ac64d0b260812005d6a1001501963fc85d9042a3e5a027d46505e500e67df8087210500be12b803480431a8c35e924c80231b040b286a924cd00363d687a706521b4c39f400b8016587c4ba824e8017002cb0f86710b8a00040068475130e05ac611869908b654dc4fd843100220f6c01c8052802319c421880012d960e7c0d9820f135e2d2497180892141003600683db00160f9ca4782dd2dd100364ba86710b8a00040089413041e09341cb958503664d040064011ac3e002c4ba800111ba19c42e285a900220ce419482af0e7e005c00681b3150a542c3d3869907360e5c372845f02a208340578021005e01c471f82611fe23994015840d1122225444e88b50832019491d80e90245005e0b1810b292d00460058011014e02aa008c6710b8a1cfcb7280112679002e0058ef7007a09c2005c6710b8a5704000800b08ea261c0b58c23008a1a6422d95370c9e150425989fb222e0abc00b83e707b6) (q (ReplayFast.packedGroup 6 0x7845ea80032a6a39ec0c881951caa51f42184063a4860096012806300ee0b0c93f806b2db501de012962d013a020c0318025012e025471f80771f4a35742c880c502d652243c183ef008a498c0f287f10e16065447787ae813b0094b1680a30106018c0128097012a08d403b8fa50b2205ac02680470f060fbca16807f26420272023c16b0b221e0c1f7804524c61fc418b80468147020c0318025014601ac04b808f203d028e0318e3e81070094b16806300220094941808320ba028c03d8f96814701ac3228f97051601ac7cb859102d60fbc93181e521ca05dc0c593b3227d020e03180a500de018c012806b1c7d018e041806301460094001809700d64092051c0630106000c1364083811e018e0318025000658b410d4063804a000c035802f81063ed2012c025251600bc00180250083023c846402fa59200960128063005e0104b0d80972331010601780630d7200442ba8041012e023c04f901f2d3a16542128acd00c100be0318003005e010404b8d08805f018c008802f011e1ae4278800307f6057423f80a31b624abc6e540a38d7213c400183fb02ba11fc051964e805f00bc0018063011e421a017c0630022000c278847f011e00bc81d406380c649da052c08b2329010e148804280c701040018cf3011646ca020d61b004900be2db802d08d60fec0204025804a1ae401786450022018c04a8f9b1f2a0ff4278847f05ee372a031c02500060142012cfb5004a000c0414025805e19140088f9724f24a0c935828b09e238fc03d806323da00944fc8809285226cc8728141227e0fbc0c581e080c749ac1458e85018a4a046c78809285243940858e7b019210c2017c011005e0254047806300063c42031c095012e01dc35c847f1c7e3e6c2ba91671eda0a24031842f0b9659c462b4063892a39ac7a092bd02ee13c42ab8e7b11a61704793402f8c8a004401e8063005e0294001821b014e3dc47878cf1005a16dc24684f1016a3efcaf58fbb0d6608f408f40a7810e40e483d85b7018250eca088425047228dc1ab81eb02820c9480640a5846a00f43228f9724f23a1471f91ed00f6125495e80251cd622140bb8191227e05049d989b321ca204440495351b72210c995823924fa58d42d994aa80c71914031800301063c3c678848d014a36c47dd40a589e20fec35980a38b625692041c08720f1018e7cb8e3f22ce01ea030c6430a5d013e2be8f5c809b16440b583ef008a25f4a444047aa160e6201cd3c300720352022c5910f060182021c6431be901063218e5910e500e69ca80ce805f0a241458f708023494c9628011011e4222008c003250d00369c68011001a002401791b71f720244923402f802200340178093012e3e2a017c009002200347b08095231500469c6800d005e00447dc808500f241f2008c00d005e0044049802f801200347b091b7011201e48144011811a01e478a400d801200bc00687b1010500360178009001a00e4186400d802200340178043008e0104245879108ea15fc4c3863f008a122c3c883fb0afe11b402680df226101060008040808f010c017800d002200243d88083064e489a021c02f001a0044004962d0f6200042bf80430f22166402340459aca3d1402284af1e55013627c817b1631011e23a87b10d321e2cae0952f008e14ec69087150f8e036c68f83e50e810106a30924c805f004400680090f62165c01780010082013c3c8857f009a1ec42cb804f0d56490a027c57f00024b5492683cb28c213c40008ec508f2211487f81451aae03ac46485a9265619c43398a050f0e45640ad80ad070a2d8a020c57f0f62489c94086ab07961e44027402f80121ec42cb800d0afe0044000802f008e1e44020938d1f7d01063c88040808f1ec40278d1b07924fcc41482c110720b8a017d38d005e0034008800100ca011c02186a300f215fc24583fb0c8e018c7db8f0f09e205fc58c406387f6009c031808520f640e4710814705025862031c08520f641fc0a396a10ec602ea021c0010085011e3c880439f7e01060428079210500be00487b10b2e00342bf801100024a0493c8791091600bc23c88450d3243940a284af1716056c89f402f80f2081a006c01100121ec400091bd232a1e44006802f230a1aac23a8001010602f47ad402f801200448ca800d000246f43c887b1005e11d41fd80011c1e37743c589872a5e020c02280d30c7e193c7ad8281217a11b48b896b5026e057c89090c700f2408a01cc7b10b3100be3d8800d000246f435191b907f6383c6ee8001237a1e2c4c380832d42011477b845b0c7e3d6c8b890bd007211b41408139224100361fd8001237a46d423484f1001a029c8c2400da36a1ec42cb80a3000246f43c8802f009e346c1e493f305820034b50804122e231341408f5a805f4e34017404188f200048de848b108a42f402381352a9100be00091bd0f2201e400091bd0d4646e43d8859701464bec7ad8001162a314c031816704ca2e2c0528bff071a07ec64c40118022025c0208791001200bc00886c10af61ec4000804304a6165a021c4790f6202a2020c00900024722017c0110012025c04a8f5c8023002401780410086004412980ae8107166404140af8f6200047c88f550f2202ba008c079271a010c020802f00120042057c5990af61ec402640118f6215ec0008e9b0f22) (ReplayFast.packedGroup 6 0xba41198c00808f05aca44878314464f1c42840298b16027ca9f80290d3e1ac435a84a3093a019c050961b1f363c4c7d58f751fae4d7c2c780468143125c35a869f2a7e0024035858d01ca028405e80f907fa3e9478e935f0062224444e962509aa588c49280b91ea10286035804d01b5019e033961b1fa9019e004806b1f463f847be92f11fd100a604f858b0052019c050961b2a7e3e6c7898fab05ee01fc53082b50ae6011e02388908143027cb0d8f7480cf125c004850100d61634493942f01420394033826507d65b04b6982e880cf11945b68f9f22c6019a050c58d00d600242f985cb01ca16cc1f596c1015a10c4b1e937919ae32dc66e87d705623e92014c09f01be00a4b0d80091f363f447d58f7500fe0994ade82b480530024149806b01ca02840748f2d00d654fc14180291f2a02bc00e832080530a0c00482651b2a352c035953f07fa0bdc01440e980d63f1a050c0e500d63cb4212806b2a7e0a0c0508f95064202ba050c283001210942c6806b2a7e0ff41f58019005300a4a2a8d6b1e163e8c0508f4081cb01ac7b940df813e54fc23280df01ca586c0748f7481cb0a4c00440df813e54fc004846501ca037cb0d80e99f363f547898e631f55037e8f89219052e47e406f90d281cb17cc2e5809f2a7e01ac072967108e658f466d40e59eda3df47838f6f1e46037e015966f29e21212007c3eb03c2058c08581992a52003ca2940dd87ea1e742c782b881b71ac435a8fe2815f41d40448fb08143028405740d79f8615d47e240d5912611841fd85b10d6208c2069cf2d09823f0a067c16b0f16572cb6093c711fd03362c392f28193190cb2d40378c8e0a6401b40c5890611fc05b40c19f8e0ac47b9406780ce4d7a05ec58d1f6203e47d940bb8996333a05ace211fb102ce0b58dd4815f07b414194b900521ff2056c7830c2501460498050801b00343528dd8801b00347f140a99faa1a947e840a78a8617bc138947e80231ad400840a5898a077a051c46309ee3b9c7f1409d959a5682043c7630ece04ca028d02d000240ba01cc0a1005613cc09d80eb1bc237e40dc939c806f21544458236805f015c6ca93a480174cc4a14400980a24e3401c8051271a002c0178051006e0022017c051271a002c02880092a7e00ba01cc051001600e4004408385ae3ea203ec48308fe3c52028d61b00fa48a403e8f87118e014403e8bc880ff119423e84272086298203ec07d1f32014446380b300fb02540284067913215bc3324051a486586c0284025804a4b0a028c33324ee231c83c400bac36002a023c89d0a8a3734b124039aa7e2f52009c42d2115002e005953f17aa004c0058037aa7e0142009d61b0025009687a84c124ed004e92180131f6900660c7815103c9004e00580872a7e41e2005c0112c3e002c7c380390016004401280130ca609bc0b58d6d126a3f32009c00b1f32002c7e280650016004400980251be6194c1378039003202cc01b801d1f863f2c79685752a1e1ab4821401987f637cc059810b01923f0c7e580191ee500e60058f8700163e64012800b0022004c0238039009a3f3201ccfc526fa3f347e38fc300721afc4ef805bac663cb2023c00b016600967da800b8022002c023807d004a496c914865304de019c929865304de00dc7339251247238a402d90dc806f00dc2178e0919a901f603e8025009a496a03ec04700160044009809524b600e49149253004e35dc031960b112a22d4233925524a249642ba8ee680cf16440b58240808f2f54012c0950017490c9ed800b004a004496680470382170c0e680c8808f004c0234025804a4b1202dc10b1cf651c4317892f00b5009693b800b27b6004496680650049016e01b807d0f0237da012c3fb006e004c96192cb09e2122c012914f00ce43d402d828723fa1e04b50405b89e20fec9d9813902ee18fc03e844100b5019e01b810b29d633048fe4025804a39aa02dc4c10292009c0338187101e16a49b1950280174b149ed805b00160134941400b802201fc24583fb08da009c041804d0016456c8b384f919824822041c2f50a0e054c24a82750015016e93b801127b601fc0098083013900e601b805b021639eca3881bd0862382424a951d257a2214113819107ae0f8c76896b301ae00e436a93130845027601b92c3229e4b1c0a086a7013a47f48b3933d0862399495093812e25027614385b506b2061c2128e7b21e9020e0c5850f257a132c2188e6525864b1c87a86a70982334203fc013259500963c08ef680173b1c7649283255a004c97392e308521a9c2ea81312412002c01b82f3267a08e4126861d281216a4a83807c80230094008925680ef023403ac003209900460128083004a0044921918700e302348264011ac360042031c0fb245101160749228802300940318011008a039c06c404580f600460318011004a496c7c383ef0b1601c43c1859102d6522402281c90fe21c2c0449263009a4c840f284cf0e760f1c37283430f5e01fc826407187de1194038807700ea000c95e91670316435c0bb8d67276644b203ac08908ca11fc71f904f1fe20fec27885750292130403a852d0cae55fa03bc03d0216058ca1d842f17aa000c8b386e1245648bc8ef85cb225a1ac42d98141171901c603b80710107000c9144071811238fc038904f1c523fc203bc3ef0b16))) (q (ReplayFast.packedGroup 6 0x44212842d256a4bdc01e9346803b004400e80891645007600891c72c363f2200bc011002e3e8404a8011002e3e84044821c802f004400b82b700125b6a00bc011043a586cb6a40118022024c008801d0052231c00b902480530014004401d803a0254008401f801201ea00ec0110126005c00e918100f2407a00ec0170196002200bc0890023005c00f8db100ce007c00b8db10096007401d80b70066005c00f825f0022010c001944f244a00a421283fd00c1010e32190472092413c1fd84270a5d007e01d8009002e012c00f8097013e5b44812401f8066012c00e803b0012005c0628143016e013c03a8465208e48acb6884f1244a0ff400f92332c0a312c021401fada248941fe84f1003e5b44022404f8442231c819404b807602340478086806758b4019403b8066005c00e846500f2271c040803b009e01b423b804b00c60fec035809f2dfa5a0c063901101923fea035d61b0065012e036847700f2271c83190732126109cb0d82590096404c21d96831ff9013e01d801d00f200cc00b89c70102013c031961b013e15f4b16968300d204d4035903720e23fd42db80aa80d75a0cb7e962d0afa099403c842700d6298403f80cd11221ad49959329140a400a035c079052e02e47f74063938e01e4232905b07fa586c04f86432dfa4024b2d96831fe5013e03c89c701020994831829b20e629842138895116a586c04f806b26524272025c155018d00ee0198017138e586c09f40339f32231c1808f99118e3c440468f5d26ce005e00e8063118e005c019803b012e01c201dc01d00c6005c03b8033918e586c019806900fa00ec036847700960234027407d809601b423b804f0afa5bf4046824721a24052027c04f2d06430a027d1cd205615d4866814a80974754046909a8067586c463804f00da11dc025807d2d0601b423b8033218202347fd407d88fe10b43588465005659bc0819042809701b423b96830066012a027d61b118e013c04c962d2d0611fc21686b100fa15d405d90b5011a3fba04cc42d0d621194015966f112a22d4b0789df2c5a470203ec47f085a1ac486990c10afa02ea027d61b056e0ac404c808d22ed012e849808d2395005e03188c7017a018c463858b0602018c463801700961ac41b3404b802e018c463801d00fa11949be804b01ae129c4598fc7003a018c9be88c700fa03545aa404b80c64df400b88c7003a01f423280c1009e129c459889306ce027412b8063118e59bc01580a10095030678a808d1ec1005e04e8257002e1a7c3588fe11af2524457680470861005e04e825722be018c9be88c7003a01f42328fc70b62005c06b80d32e0d005e060806326fa027412b88c7003a01f423285b1002e034425388b3112610340158f2c81a305ac12b801707d60c6c2b9857b2d8207946b68fcd021e1d6ca448b272271030600e8fc4817b0adc18040bb88ca387204ec0c100c5019e15b80090691018e03182b70175018e00e8f992c5a11940338009028600449168063018a48ac2ca84a709e202744584077800602ba014c0090052027a00ec01d017a000c057809700ed02f600e92290177025c0049196815f00245ab80878012461a014c09724550076014801d010e02bc05d80bd2c365a0c063c059084a36c412c809f00f25bf490f808d1ff214cc21d8767203102f605d961b2d0600ce02c842500d204d412b8079017a00cc0468ff88067160c03c84652a1e00cc299808d112a10e43b388b5094e1ac417583ed214102f602c8431007a511c07b842500d204d42ef90bf005602f4a8740bbac3602ea05ed6fd112e4484410954a80b3095c02c835f00ae4cfcb4180e2817301e421d808d2dfa4012057c01d018e271c0438079005202bc04f80b904b202f4068808d14d10346b41935f011a225c9b1807901a25bf406640d182c23fe2066d35f112a22d44e3826500f2402c23e806b2652406201cc4c10071031e2e58087294a007403c8029015e02ec03480c7019a034406c80b1011a00ea06cd1072dfa130401c916081a3160c03c842d011a5bf4b41900f08763fe2066c06902da132c2ef82831871031e8b980bd811a088a05dd1c10173023415f40afac360072043c01d00cf586c8cb808d019500760338079003a124404394c92bd610bc31c96cd0ba602bc2518fcb1e223dcc14c8792815f021c00e8491007a09c403c95eb0c7253247cc8029001e034c23280b925fa225415a88b5044a129a043c9751f324df4014801d092200f4138800f01a602bc1fd807908ca357c05c88991122225c44a856f26c622d428c8fcb01ba0ad406d84a70872120c043852a803b3e640149367003902e69af963b1e45007600e8431017625d46af85cb017102ee0858163001e538406840b981a602ea057c0291f85003e15b858b001d01ae23280cc805358b4014806b015e000c10d40af9eae036404b80e680d758b403540ad86720cf406385d12a12084a050c1711ca101ae014806780f20b62023c03d056e162c12b82f32716497a014c009005200f42488271056e162c2c68047085e5b342f1832d07be06640b581e4808f00244ba806b1f8e00a400482b70b16011a01ac257056e162ca258263006900a6004897500120adc0d885150051011e004803d092209c4149858d0be6172c1f596c102d60064084810f03ca0664985804726f2) (q (ReplayFast.packedGroup 6 0x1eb41803e80030014020806f0012001c2f980e1084a0004005803e800f003414c80270012000401f802d000e007400b8046801b002401680210062191c14c846d004e123c0378dcf085217549ef809b090e227c45188a50d46224c6fd88d710321034b53868d2c9a1c042d684ab0e3e5ab2005d46d008d002602f806f0601001e247953114620a0423688f10b462634303868a8003011c0008040800b007c01d40018012004405880050092445c000825700160072000c001003a001c005c00b0089001e000801d000a01242368007050254c442b881100e600bc186400788da10940098c948003012c0028049056e162c247846d0caa56f4019800108ea00342128431007a511c07b82990032006c0f7932d07be191c17083c32c4e01345d48007097a02cc0214019807a511c23a82b70b16046c10885c50b7e03f40fa878b02d6029a006c2b70b164ccc029943705c21e2c1de4001808a05240008057213e4cfc0614001808a02c4006865500960004011806f084a10c4090950f007a010c44b9447015a208407b80bf1752013402e804e8023000401d4003803201e4008800300810046008938d001d00460088009012200da00fc0410003007c0008048803f007c0148047003f003cb4180010082009400f802500aa0122012c02500b500ae279817906e5009600a802b001e012401f801d008a16dc012402b802a003c01f80390056003401a84312c36016201ac045009601a409a8257056e162c17282a3006a014c0288037084a563402140398082012401c8055003d00e601c80412bd600fc0078d832c5a0114012cde11122225c995882126c6586cb7e8037004a013201cc03900b70024008808b006d00e601c8049008201560028047810a00da01cc0552bd6011c01b8049005a00fc020800f0b6200e4b7e804c80ab00540224047892600f413882572922011a028c25f092e01b417582e5088a111c114829f29d62c7c1b2879d160a1d6c09e404f85ca0bac1db80a4800f060c8639533000e536a012c4c100a9002e140800b2a61004e2da8299002500360068024809b00348a7404b801a3aba024c00d2591011600692c2808700349624041801a49da01fc00d21e900ee00692ca806f00348d94033801a4b32016c00d258d008600692a0803b00348fe4019801a41e200bc03d15a90056b16800e80230034921400f9f6a003600a8093001e003403c80090021003600a8093015e003c0069367204900560228017002a025c03c8f86802f005403c8009001e004604f842f002200047514015801a0acc008400f801e005400b8079012600240088001012a464200bc00d001e004400a865300a20024006800f0022000415d4015801e005400b809700f200240088001271a3d9a00bc079002200040244015801e00340088001271a3c6a007c00f012a003c04b800f056e0024025400f801e024c008938d1f0e00449c68079001e00340cd400f801e021a009c2811de5003e0068079001e0054812800d00f2004c00b825722be56f48438ff92d62424200bc011271a003403c80131d6a11841fd84811e22088c84384d91122225445a8ee70502191c28d8358802b003403c902500224e34006807900263ad43528461002a095cade8f112122009c574878b211205f49f6401580224e34006807900263ad4230822309b2225445a8ee70ae6033a007c07920be00360448011271a0074046808900de00449c68301001e00449c6800d00763d74008938d0002059c9be82570a2a56f48af82b500b6028a006c06f00224e341808011271a005401d8fc300320044007938d007a005c6d88001001a4df42308fcd006e3f1200cc011271a00cc7ae4017801e511c008825700de000417282eb07c2067a00ac00f00224e34037809f12ea0c02007c08d0112003c0258009002a005c9b38011271a00047e5801926fa004400080a900ca1a9490780b5112238e200bc017002200549c68001009a003200cc01100023e8c3528f9e802b0044004938d00020054010801100124e3400086bb1fd20fd42c78040802b005400480330d4a00b49b386a90d4a0fec0088009271a0194241800101524df471c8fe30c8e22441fa858f10e213cc00c8f4a805b00249b3920e802b0044004938d00023e8c35293671f3d003e007804b00124d9c2418011271a005401d801d01ae01949be84a7116622c444981fd1c7238847ba4015802a005e9b38008802b00449c68001002e3e8c7be8fdb1fc211840168015009a3fa200bc03b08c200449c6848326fa005c0268fcd0f2208dc45b864705325b3a00bc03f0021003e00b800f0086012e7ae8045a71a0042021c491007a10bc20f85e304e20044329826f0012099419683df05d5003e00b8011001e4e347ae400f807a12441388483002200249c6803300ca00ec9be83eb001e034c7b9802d0816225445a84a70ae60ad4020d5db0f0209fc994403b80224e347cc403395d2004200bc09f00124d9c00b401d802200047e5401780224e34000801708c23dcc7d48fc71cc63f2a00bc011271a020c0008fa31f2a05cc7cf40118022005c4638041003a024c00e8017118e0044019808d20a900ce00e8017118e0044019808d1e325a0c80040338066005c46380110076160c21d808d1a465bf480b403b802e231c008808d1e3258b484b4033802e) (ReplayFast.packedGroup 1 0xc002804500020052002c001001e586c01b96fd000e0014247938d009211bc320800900560132004c3fb0081)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37549 : (runProg 6 (evenMask 217) (s37549,get4 s37549 0) p37549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h85 h86 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37549 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,Z7050,(R u1 Z5 1)⟩,⟨Z901,(R Z4334 u86 86),(R Z7541 u104 104),Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5403,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2654,Z6304,Z2654,Z2654⟩⟩,⟨⟨(R Z350 u72 72),Z3613,(R Z7149 u104 104),(R Z350 u72 72)⟩,⟨(R u21 Z1101 21),(R Z4538 u120 120),(R (R Z7746 u98 98) u104 104),(R u21 Z1101 21)⟩,⟨(R u37 Z1961 37),Z5570,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2815,(R Z6536 u98 98),Z2815,Z2815⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3828,(R Z7271 u104 104),(R (R Z589 u4 4) u44 44)⟩,⟨Z1321,(R Z4718 u120 120),Z7837,Z1321⟩,⟨(R u101 Z2304 101),Z5814,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2954 57),Z6884,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z737,Z4154,(R Z7424 u98 98),Z737⟩,⟨(R u94 Z1527 94),Z5165,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2449,Z6096,Z2449,Z2449⟩,⟨(R u94 Z3199 94),(R Z6972 u98 98),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3417,Z7073,(R (R u65 Z34 65) u66 66)⟩,⟨(R u27 Z954 27),Z4372,Z7563,(R u27 Z954 27)⟩,⟨Z1815,(R Z5452 u86 86),Z1815,Z1815⟩,⟨Z2676,Z6338,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z411 1),Z3645,Z7169,(R u1 Z411 1)⟩,⟨Z1182,Z4594,(R (R (R Z7769 u44 44) u104 104) u108 108),Z1182⟩,⟨(R u8 Z2029 8),Z5672,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2863,(R (R Z6576 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z640 u5 5),Z3868,(R (R Z7300 u44 44) u108 108),(R Z640 u5 5)⟩,⟨(R u27 Z1367 27),Z5076,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2339,Z5852,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6902,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z768,(R Z4196 u86 86),(R Z7451 u98 98),Z768⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u121 Z2523 121),(R Z6140 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3247,(R Z6998 u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z7091,(R u65 Z126 65)⟩,⟨Z1011,Z4424,Z7658,Z1011⟩,⟨(R u101 Z1889 101),(R Z5479 u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),Z6384,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z484,Z3716,Z7196,Z484⟩,⟨Z1206,Z4640,Z7792,Z1206⟩,⟨Z2135,(R Z5739 u120 120),Z2135,Z2135⟩,⟨Z2879,(R Z6620 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z680,Z3951,(R (R (R Z7355 u44 44) u98 98) u108 108),Z680⟩,⟨(R u91 Z1392 91),(R Z5097 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,Z5938,Z2379,Z2379⟩,⟨(R Z3101 u108 108),(R Z6922 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z791 8),Z4236,(R (R Z7468 u44 44) u108 108),(R u8 Z791 8)⟩,⟨(R u91 Z1592 91),(R Z5308 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2578,(R Z6201 u104 104),Z2578,Z2578⟩,⟨Z3272,(R Z7015 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3563,(R Z7131 u98 98),(R u8 Z259 8)⟩,⟨(R u68 Z1032 68),Z4490,Z7675,(R u68 Z1032 68)⟩,⟨(R u37 Z1906 37),(R (R Z5503 u86 86) u120 120),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2771,(R Z6464 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z534,Z3784,Z7234,Z534⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z4678 u120 120),(R Z7813 u104 104),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2211,Z5780,Z2211,Z2211⟩,⟨(R u121 Z2938 121),Z6660,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z708,Z4116,(R (R Z7379 u44 44) u108 108),Z708⟩,⟨(R u91 Z1424 91),Z5137,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z6068,Z2418,Z2418⟩,⟨Z3155,Z6941,Z3155,Z3155⟩⟩,⟨⟨(R Z824 u72 72),Z4292,(R Z7504 u104 104),(R Z824 u72 72)⟩,⟨Z1641,Z5361,Z1641,Z1641⟩,⟨Z2627,Z6246,Z2627,Z2627⟩,⟨Z3297,Z7032,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R Z7058 u98 98),(R u1 Z15 1)⟩,⟨Z911,(R Z4344 u86 86),(R Z7545 u104 104),Z911⟩,⟨Z1733,Z5409,Z1733,Z1733⟩,⟨Z2658,Z6316,Z2658,Z2658⟩⟩,⟨⟨(R u8 Z357 8),Z3617,(R (R Z7153 u44 44) u108 108),(R u8 Z357 8)⟩,⟨Z1108,Z4546,(R (R (R Z7750 u44 44) u98 98) u108 108),Z1108⟩,⟨(R u37 Z1971 37),Z5584,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2830,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u68 Z596 68),Z3835,(R (R Z7275 u44 44) u108 108),(R u68 Z596 68)⟩,⟨Z1331,Z4726,Z7850,Z1331⟩,⟨(R u101 Z2313 101),Z5821,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),Z6889,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z751,Z4164,Z7428,Z751⟩,⟨(R u94 Z1533 94),Z5176,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2461 u44 44),Z6112,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u94 Z3203 94),Z6976,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z7077,(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z4384,(R (R (R Z7645 u44 44) u98 98) u108 108),(R u91 Z970 91)⟩,⟨Z1821,(R Z5464 u86 86),Z1821,Z1821⟩,⟨Z2683,Z6346,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z443 65),Z3663,Z7176,(R u65 Z443 65)⟩,⟨Z1194,Z4602,(R Z7773 u104 104),Z1194⟩,⟨(R u57 Z2067 57),Z5685,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2867,Z6592,Z2867,Z2867⟩⟩,⟨⟨Z650,Z3876,(R Z7312 u104 104),Z650⟩,⟨(R u91 Z1379 91),Z5081,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,(R Z5863 u120 120),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6908,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z773,Z4204,Z7455,Z773⟩,⟨(R u27 Z1560 27),(R Z5214 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z6156,Z2541,Z2541⟩,⟨Z3259,(R (R Z7002 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3509,Z7109,(R u68 Z175 68)⟩,⟨(R Z1015 u4 4),Z4444,(R Z7663 u104 104),(R Z1015 u4 4)⟩,⟨(R u101 Z1893 101),(R Z5488 u86 86),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6392,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z497,Z3742,Z7201,Z497⟩,⟨(R u8 Z1211 8),Z4656,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u8 Z1211 8)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5750,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2885,(R Z6628 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z689,(R Z4064 u86 86),(R Z7359 u98 98),Z689⟩,⟨(R u27 Z1396 27),(R Z5101 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2385,Z6036,Z2385,Z2385⟩,⟨(R u57 Z3106 57),Z6926,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4248,(R (R Z7472 u44 44) u108 108),(R u8 Z795 8)⟩,⟨Z1606,(R Z5320 u86 86),Z1606,Z1606⟩,⟨Z2589,Z6212,Z2589,Z2589⟩,⟨Z3276,(R (R Z7019 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),Z3569,(R Z7135 u98 98),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨Z1037,Z4506,Z7685,Z1037⟩,⟨(R u37 Z1910 37),(R Z5508 u86 86),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2778,Z6470,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z548 91),Z3810,(R Z7251 u98 98),(R u91 Z548 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4686,(R (R Z7818 u44 44) u108 108),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2220 u108 108),Z5788,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z6674,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z712,Z4126,Z7392,Z712⟩,⟨(R u91 Z1428 91),Z5148,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,(R (R Z6074 u44 44) u108 108),Z2430,Z2430⟩,⟨(R Z3180 u30 30),Z6945,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z829 u72 72),Z4304,Z7509,(R Z829 u72 72)⟩,⟨(R u94 Z1645 94),(R Z5378 u120 120),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2641,(R Z6261 u104 104),Z2641,Z2641⟩,⟨Z3306,Z7036,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,Z7062,(R u65 Z26 65)⟩,⟨(R (R Z930 u66 66) u86 86),(R (R Z4354 u86 86) u120 120),(R (R Z7549 u44 44) u108 108),(R (R Z930 u66 66) u86 86)⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨Z2662,(R (R Z6324 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z367 8),Z3632,(R (R Z7157 u44 44) u108 108),(R u8 Z367 8)⟩,⟨Z1148,Z4564,(R Z7755 u98 98),Z1148⟩,⟨(R u101 Z1995 101),Z5610,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2853 u120 120),(R Z6556 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3858,Z7282,(R Z614 u108 108)⟩,⟨(R u94 Z1350 94),(R Z4960 u86 86),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u101 Z2322 101),Z5840,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z755,(R Z4174 u120 120),Z7432,Z755⟩,⟨(R u94 Z1542 94),(R Z5183 u120 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2477,Z6122,Z2477,Z2477⟩,⟨Z3219,Z6980,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3445,Z7081,(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z4398,(R Z7649 u98 98),(R u91 Z979 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5469 u86 86) u120 120),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2693,(R Z6364 u98 98),Z2693,Z2693⟩⟩,⟨⟨Z459,Z3689,Z7182,Z459⟩,⟨(R Z1198 u85 85),Z4612,(R (R Z7777 u44 44) u108 108),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),Z5705,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2871,(R Z6605 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z669,Z3880,(R Z7335 u104 104),Z669⟩,⟨(R u91 Z1383 91),Z5086,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2354,Z5868,Z2354,Z2354⟩,⟨Z3074,Z6912,Z3074,Z3074⟩⟩,⟨⟨Z777,Z4212,Z7460,Z777⟩,⟨(R u27 Z1571 27),Z5261,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2553,Z6174,Z2553,Z2553⟩,⟨Z3264,Z7007,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3519,Z7113,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u68 Z1021 68),(R Z4456 u120 120),(R (R Z7667 u44 44) u108 108),(R u68 Z1021 68)⟩,⟨(R u101 Z1897 101),(R Z5492 u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),Z6400,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z507 u66 66),Z3750,(R (R Z7208 u44 44) u108 108),(R Z507 u66 66)⟩,⟨(R u8 Z1215 8),Z4662,(R Z7804 u104 104),(R u8 Z1215 8)⟩,⟨(R Z2168 u98 98),(R Z5757 u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2930 121),(R (R Z6638 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4080,(R Z7371 u104 104),(R u94 Z700 94)⟩,⟨(R u27 Z1400 27),Z5112,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2398,Z6044,Z2398,Z2398⟩,⟨(R u57 Z3124 57),Z6931,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z807,(R Z4256 u86 86),Z7477,Z807⟩,⟨(R Z1629 u30 30),Z5328,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2593 u98 98),Z6222,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3280,Z7023,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3575,Z7139,(R u8 Z308 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4518,(R Z7736 u98 98),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1914 37),Z5541,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6476,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3817,(R (R Z7258 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4696 u120 120),(R (R Z7824 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z5800,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,Z6693,Z2946,Z2946⟩⟩,⟨⟨(R u94 Z716 94),Z4136,(R Z7403 u104 104),(R u94 Z716 94)⟩,⟨Z1447,(R Z5153 u120 120),Z1447,Z1447⟩,⟨Z2434,Z6080,Z2434,Z2434⟩,⟨(R u94 Z3188 94),(R Z6951 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4314 u86 86),(R Z7525 u98 98),(R u65 Z866 65)⟩,⟨Z1649,Z5385,Z1649,Z1649⟩,⟨Z2646,Z6278,Z2646,Z2646⟩,⟨(R Z3314 u120 120),Z7041,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3390,Z7067,(R u65 Z30 65)⟩,⟨(R (R Z935 u66 66) u86 86),(R Z4362 u86 86),Z7555,(R (R Z935 u66 66) u86 86)⟩,⟨Z1788,(R Z5429 u86 86),Z1788,Z1788⟩,⟨Z2666,Z6329,Z2666,Z2666⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3639,Z7162,(R u8 (R Z374 u4 4) 8)⟩,⟨(R u21 Z1164 21),Z4580,(R Z7763 u98 98),(R u21 Z1164 21)⟩,⟨(R u101 Z1999 101),Z5637,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2857 u120 120),(R Z6564 u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z630,Z3862,Z7293,Z630⟩,⟨(R u27 Z1362 27),Z5067,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2332,(R Z5848 u120 120),Z2332,Z2332⟩,⟨(R u121 Z2982 121),Z6898,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z760,Z4182,(R Z7447 u98 98),Z760⟩,⟨(R u94 Z1549 94),(R Z5188 u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6136,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3239,(R (R (R Z6994 u44 44) u98 98) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3456,(R Z7087 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z989,(R Z4408 u120 120),(R (R Z7653 u44 44) u108 108),Z989⟩,⟨(R u37 Z1879 37),(R Z5475 u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2697,(R Z6372 u104 104),Z2697,Z2697⟩⟩,⟨⟨Z478,Z3696,(R Z7192 u98 98),Z478⟩,⟨Z1202,Z4624,(R (R Z7781 u44 44) u108 108),Z1202⟩,⟨(R u121 Z2109 121),(R Z5734 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2875,(R Z6612 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z673,Z3884,Z7340,Z673⟩,⟨(R u91 Z1388 91),(R Z5092 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z5872,Z2371,Z2371⟩,⟨Z3089,Z6916,Z3089,Z3089⟩⟩,⟨⟨Z784,Z4226,(R Z7464 u104 104),Z784⟩,⟨(R u91 Z1585 91),Z5283,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2561,Z6186,Z2561,Z2561⟩,⟨Z3268,(R Z7011 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3525,Z7117,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1028,Z4472,(R (R Z7671 u44 44) u108 108),Z1028⟩,⟨(R u101 Z1902 101),(R Z5496 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2762,Z6458,Z2762,Z2762⟩⟩,⟨⟨Z512,Z3762,Z7229,Z512⟩,⟨Z1219,Z4670,(R Z7808 u104 104),Z1219⟩,⟨Z2188,Z5774,Z2188,Z2188⟩,⟨(R u121 Z2934 121),(R (R Z6648 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z704,Z4100,(R Z7375 u104 104),Z704⟩,⟨(R u27 Z1404 27),Z5133,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z6056,Z2406,Z2406⟩,⟨(R u121 Z3142 121),Z6937,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z815,Z4272,Z7484,Z815⟩,⟨(R u94 Z1634 94),Z5337,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3284,Z7027,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z346,Z3591,(R (R (R Z7145 u44 44) u104 104) u108 108),Z346⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4528,(R (R Z7742 u98 98) u104 104),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1941 101),Z5556,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6484,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z566,Z3822,(R Z7267 u104 104),Z566⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4710 u120 120),(R (R Z7830 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),Z5809,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z6701,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z726,Z4146,Z7407,Z726⟩,⟨(R u94 Z1476 94),Z5159,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2439,Z6088,Z2439,Z2439⟩,⟨Z3195,Z6955,Z3195,Z3195⟩⟩,⟨⟨Z892,(R Z4322 u86 86),Z7533,Z892⟩,⟨Z1659,Z5389,Z1659,Z1659⟩,⟨Z2650,Z6294,Z2650,Z2650⟩,⟨Z3319,(R (R Z7046 u44 44) u108 108),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,Z7052,(R u1 Z6 1)⟩,⟨Z904,(R Z4336 u86 86),(R Z7542 u104 104),Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5404 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2655,(R Z6310 u98 98),Z2655,Z2655⟩⟩,⟨⟨Z352,Z3614,(R Z7150 u104 104),Z352⟩,⟨(R u21 Z1102 21),(R Z4540 u120 120),(R (R Z7747 u98 98) u104 104),(R u21 Z1102 21)⟩,⟨(R u37 Z1962 37),Z5579,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,(R (R Z6538 u98 98) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3829,(R (R Z7272 u44 44) u108 108),(R (R Z590 u4 4) u44 44)⟩,⟨Z1327,(R Z4720 u120 120),Z7843,Z1327⟩,⟨(R u101 Z2307 101),Z5815,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z6885,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z739,Z4156,Z7425,Z739⟩,⟨(R u94 Z1529 94),Z5172,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2450,Z6098,Z2450,Z2450⟩,⟨(R u94 Z3200 94),Z6973,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,(R Z7074 u104 104),(R u1 Z40 1)⟩,⟨(R u27 Z956 27),Z4374,Z7566,(R u27 Z956 27)⟩,⟨Z1817,(R Z5454 u86 86),Z1817,Z1817⟩,⟨Z2677,Z6341,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3649,Z7170,(R u65 Z434 65)⟩,⟨Z1183,Z4596,(R Z7770 u104 104),Z1183⟩,⟨(R u8 Z2030 8),(R Z5676 u120 120),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2864,Z6582,Z2864,Z2864⟩⟩,⟨⟨(R Z643 u5 5),Z3873,Z7301,(R Z643 u5 5)⟩,⟨(R u27 Z1371 27),Z5077,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2341,(R Z5853 u120 120),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6903,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z770,Z4198,(R Z7452 u98 98),Z770⟩,⟨(R u27 Z1554 27),Z5194,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R (R Z6141 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3251,(R Z6999 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z7092,(R u65 Z127 65)⟩,⟨(R Z1012 u4 4),Z4428,(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z1012 u4 4)⟩,⟨(R u101 Z1890 101),(R Z5480 u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6386,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z485,Z3722,Z7198,Z485⟩,⟨(R u8 Z1207 8),Z4644,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u8 Z1207 8)⟩,⟨(R Z2138 u44 44),(R Z5747 u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2880,(R Z6621 u104 104),Z2880,Z2880⟩⟩,⟨⟨Z682,Z4052,(R Z7356 u98 98),Z682⟩,⟨(R u91 Z1393 91),(R (R Z5098 u86 86) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,Z6030,Z2380,Z2380⟩,⟨(R Z3102 u108 108),Z6923,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4240 u120 120),(R (R Z7469 u44 44) u108 108),(R u8 Z792 8)⟩,⟨(R u91 Z1596 91),Z5312,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2580,(R Z6202 u104 104),Z2580,Z2580⟩,⟨Z3273,(R (R Z7016 u44 44) u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3564,(R Z7132 u98 98),(R u8 Z261 8)⟩,⟨Z1033,Z4496,Z7676,Z1033⟩,⟨(R u37 Z1907 37),(R (R Z5504 u86 86) u120 120),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2774,(R (R Z6465 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u91 Z541 91),Z3786,Z7235,(R u91 Z541 91)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z4680 u120 120),(R Z7814 u104 104),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2214,(R Z5783 u120 120),Z2214,Z2214⟩,⟨(R u121 Z2939 121),Z6662,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 Z709 94),Z4120,(R (R Z7380 u44 44) u108 108),(R u94 Z709 94)⟩,⟨(R u91 Z1425 91),Z5141,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2421,(R Z6070 u104 104),Z2421,Z2421⟩,⟨Z3158,Z6942,Z3158,Z3158⟩⟩,⟨⟨(R Z825 u72 72),Z4296,(R (R Z7505 u44 44) u108 108),(R Z825 u72 72)⟩,⟨Z1642,Z5366,Z1642,Z1642⟩,⟨Z2630,Z6248,Z2630,Z2630⟩,⟨Z3300,Z7033,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,Z7059,(R (R u1 Z18 1) u5 5)⟩,⟨Z913,(R Z4346 u86 86),(R (R Z7546 u44 44) u108 108),Z913⟩,⟨Z1734,Z5410,Z1734,Z1734⟩,⟨Z2659,(R Z6317 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z361 8),Z3618,(R (R Z7154 u44 44) u108 108),(R u8 Z361 8)⟩,⟨Z1111,Z4548,(R (R (R Z7751 u44 44) u98 98) u108 108),Z1111⟩,⟨(R u37 Z1972 37),Z5586,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2831,(R Z6550 u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u68 Z602 68),Z3837,Z7278,(R u68 Z602 68)⟩,⟨(R u94 Z1344 94),Z4728,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2316 101),Z5837,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),(R Z6891 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z752,Z4166,Z7429,Z752⟩,⟨(R u94 Z1536 94),Z5177,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2464,Z6114,Z2464,Z2464⟩,⟨(R u94 Z3204 94),Z6977,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z7078,(R u1 Z44 1)⟩,⟨(R u91 Z971 91),Z4388,(R Z7646 u98 98),(R u91 Z971 91)⟩,⟨Z1824,(R Z5466 u86 86),Z1824,Z1824⟩,⟨Z2687,Z6354,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z447 65),Z3666,(R Z7178 u98 98),(R u65 Z447 65)⟩,⟨(R Z1195 u85 85),Z4604,(R Z7774 u104 104),(R Z1195 u85 85)⟩,⟨(R u57 Z2070 57),(R Z5689 u120 120),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2868,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2868,Z2868⟩⟩,⟨⟨Z665,Z3877,(R (R Z7313 u44 44) u108 108),Z665⟩,⟨(R u91 Z1380 91),Z5083,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2350,(R Z5864 u120 120),Z2350,Z2350⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6909 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z774,Z4206,Z7457,Z774⟩,⟨(R u27 Z1564 27),(R Z5215 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2542,Z6158,Z2542,Z2542⟩,⟨Z3260,Z7003,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3512,(R Z7110 u104 104),(R u68 Z176 68)⟩,⟨Z1016,Z4446,(R Z7664 u104 104),Z1016⟩,⟨(R u101 Z1894 101),(R Z5489 u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),Z6393,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z498,Z3745,Z7203,Z498⟩,⟨Z1212,(R Z4658 u120 120),(R (R (R Z7801 u44 44) u104 104) u108 108),Z1212⟩,⟨(R (R Z2165 u98 98) u108 108),Z5751,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z6630 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z694 u30 30),Z4068,(R Z7362 u104 104),(R Z694 u30 30)⟩,⟨(R u27 Z1397 27),Z5106,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z6038,Z2388,Z2388⟩,⟨(R u57 Z3112 57),Z6928,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4250,Z7474,(R u8 Z797 8)⟩,⟨Z1626,(R Z5321 u86 86),Z1626,Z1626⟩,⟨(R Z2590 u98 98),Z6216,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3277,(R (R Z7020 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3570,(R Z7136 u98 98),(R (R Z295 u66 66) u72 72)⟩,⟨(R u21 Z1044 21),Z4508,(R (R Z7733 u98 98) u104 104),(R u21 Z1044 21)⟩,⟨(R u37 Z1911 37),Z5530,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2784,Z6472,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3811,(R Z7253 u98 98),(R u91 Z550 91)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z4688,(R (R Z7820 u44 44) u108 108),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R Z2221 u108 108),Z5795,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z6676,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4130 u86 86),Z7397,(R u94 Z713 94)⟩,⟨(R u91 Z1429 91),Z5150,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2431,(R (R Z6075 u44 44) u108 108),Z2431,Z2431⟩,⟨(R Z3181 u30 30),Z6947,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z830,Z4306,Z7510,Z830⟩,⟨(R u94 Z1646 94),Z5379,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2642,(R Z6262 u104 104),Z2642,Z2642⟩,⟨Z3309,Z7037,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,Z7063,(R u65 Z27 65)⟩,⟨(R (R Z932 u66 66) u86 86),(R (R Z4356 u86 86) u120 120),(R (R Z7550 u44 44) u108 108),(R (R Z932 u66 66) u86 86)⟩,⟨Z1773,(R Z5420 u86 86),Z1773,Z1773⟩,⟨Z2663,Z6325,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z368 8),Z3633,Z7158,(R u8 Z368 8)⟩,⟨(R u21 Z1151 21),Z4568,(R Z7756 u98 98),(R u21 Z1151 21)⟩,⟨(R u101 Z1996 101),Z5618,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2854 u120 120),(R Z6558 u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z618,Z3859,Z7286,Z618⟩,⟨(R u94 Z1351 94),(R Z5038 u120 120),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2325,Z5841,Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z6895,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z757,(R Z4176 u120 120),(R Z7444 u98 98),Z757⟩,⟨(R u94 Z1545 94),Z5184,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6124,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3231,Z6981,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3446,Z7083,(R u1 Z103 1)⟩,⟨(R u91 Z980 91),Z4400,(R Z7650 u98 98),(R u91 Z980 91)⟩,⟨(R u37 Z1873 37),(R Z5470 u86 86),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2694 u120 120),Z6366,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z471,Z3690,Z7187,Z471⟩,⟨Z1199,Z4614,(R (R Z7778 u44 44) u108 108),Z1199⟩,⟨(R u121 Z2100 121),Z5707,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2872,(R Z6606 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z670,Z3881,(R (R Z7336 u44 44) u108 108),Z670⟩,⟨(R u91 Z1384 91),Z5087,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2355,(R Z5869 u120 120),Z2355,Z2355⟩,⟨(R Z3075 u44 44),Z6913,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z778,Z4214,(R (R (R Z7461 u44 44) u104 104) u108 108),Z778⟩,⟨(R u27 Z1572 27),(R Z5273 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2554,Z6176,Z2554,Z2554⟩,⟨Z3265,Z7008,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3521,Z7114,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u68 Z1025 68),Z4460,(R (R Z7668 u44 44) u108 108),(R u68 Z1025 68)⟩,⟨(R u101 Z1898 101),(R Z5493 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,(R Z6454 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R Z509 u66 66),Z3752,Z7209,(R Z509 u66 66)⟩,⟨Z1216,Z4664,(R Z7805 u104 104),Z1216⟩,⟨(R (R Z2169 u98 98) u108 108),Z5760,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z6640 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z701,Z4088,(R Z7372 u104 104),Z701⟩,⟨(R u27 Z1401 27),Z5113,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,Z6046,Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z6932,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z809,Z4258,Z7478,Z809⟩,⟨(R Z1630 u30 30),Z5331,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2594,Z6224,Z2594,Z2594⟩,⟨Z3281,Z7024,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3577,Z7140,(R u8 Z309 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4520,(R Z7737 u98 98),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1915 37),Z5544,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6478,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3818,Z7262,(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4700,(R (R Z7825 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z5805,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2947 57),Z6694,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u94 Z717 94),Z4140,(R (R Z7404 u44 44) u108 108),(R u94 Z717 94)⟩,⟨(R u21 Z1461 21),Z5154,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2435,Z6082,Z2435,Z2435⟩,⟨Z3192,(R (R Z6952 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z872 65),(R Z4316 u86 86),(R Z7527 u98 98),(R u65 Z872 65)⟩,⟨Z1651,(R Z5386 u120 120),Z1651,Z1651⟩,⟨Z2647,Z6280,Z2647,Z2647⟩,⟨(R Z3315 u120 120),(R Z7043 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3397,Z7068,(R u65 Z31 65)⟩,⟨Z936,(R Z4364 u86 86),Z7557,Z936⟩,⟨Z1799,(R Z5444 u86 86),Z1799,Z1799⟩,⟨Z2667,Z6333,Z2667,Z2667⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3641,Z7163,(R u8 (R Z378 u4 4) 8)⟩,⟨Z1173,Z4584,(R Z7765 u98 98),Z1173⟩,⟨(R u101 Z2000 101),Z5657,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2860,(R Z6569 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z634,Z3863,Z7295,Z634⟩,⟨(R u27 Z1363 27),(R Z5069 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2333,(R Z5849 u120 120),Z2333,Z2333⟩,⟨Z2998,Z6899,Z2998,Z2998⟩⟩,⟨⟨Z761,Z4184,(R Z7448 u98 98),Z761⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5189 u120 120),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6137 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3241,(R Z6995 u98 98),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3460,(R (R Z7088 u44 44) u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨Z993,Z4412,Z7654,Z993⟩,⟨(R u37 Z1880 37),(R Z5476 u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2698 u120 120),(R (R Z6376 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z480,Z3703,Z7193,Z480⟩,⟨Z1203,Z4626,Z7787,Z1203⟩,⟨Z2112,Z5735,Z2112,Z2112⟩,⟨Z2876,(R Z6613 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z675,Z3885,Z7341,Z675⟩,⟨(R u91 Z1389 91),(R Z5093 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z5894,Z2376,Z2376⟩,⟨Z3096,Z6917,Z3096,Z3096⟩⟩,⟨⟨(R u8 Z785 8),Z4228,(R Z7465 u104 104),(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),(R Z5294 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,Z6188,Z2563,Z2563⟩,⟨Z3269,(R Z7012 u104 104),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3531,(R Z7128 u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u68 Z1029 68),Z4480,(R (R Z7672 u44 44) u108 108),(R u68 Z1029 68)⟩,⟨(R u101 Z1903 101),(R Z5497 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2764,Z6460,Z2764,Z2764⟩⟩,⟨⟨(R u27 Z518 27),Z3763,(R Z7230 u104 104),(R u27 Z518 27)⟩,⟨(R u8 Z1220 8),Z4672,(R Z7810 u104 104),(R u8 Z1220 8)⟩,⟨(R Z2193 u44 44),(R Z5775 u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),Z6654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4104,(R Z7376 u104 104),(R u94 Z705 94)⟩,⟨(R u91 Z1421 91),(R Z5134 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2409,(R Z6062 u98 98),Z2409,Z2409⟩,⟨(R u121 Z3143 121),(R Z6938 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z816,Z4280,Z7486,Z816⟩,⟨(R u94 Z1635 94),Z5338,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2616,Z6238,Z2616,Z2616⟩,⟨Z3293,Z7029,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3593,(R Z7146 u104 104),(R Z347 u72 72)⟩,⟨(R u21 Z1096 21),Z4530,(R (R Z7743 u98 98) u104 104),(R u21 Z1096 21)⟩,⟨Z1958,Z5557,Z1958,Z1958⟩,⟨Z2806,Z6485,Z2806,Z2806⟩⟩,⟨⟨(R Z586 u4 4),Z3823,(R Z7268 u104 104),(R Z586 u4 4)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4712 u120 120),Z7833,(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2294 37),(R Z5811 u120 120),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2951 57),Z6708,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,Z4148,Z7408,Z728⟩,⟨(R u94 Z1477 94),Z5162,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2443,Z6092,Z2443,Z2443⟩,⟨Z3196,Z6956,Z3196,Z3196⟩⟩,⟨⟨Z894,(R Z4326 u86 86),Z7535,Z894⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5399 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2651,Z6296,Z2651,Z2651⟩,⟨Z3321,Z7047,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7054,(R u1 Z10 1)⟩,⟨Z906,(R Z4338 u86 86),(R Z7543 u104 104),Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5405,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2656,(R Z6312 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u8 Z355 8),Z3615,(R Z7151 u104 104),(R u8 Z355 8)⟩,⟨(R u21 Z1105 21),Z4542,(R (R (R Z7748 u44 44) u98 98) u108 108),(R u21 Z1105 21)⟩,⟨(R u37 Z1969 37),(R Z5582 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2827,(R (R Z6540 u98 98) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3830,(R (R Z7273 u44 44) u108 108),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1329 u30 30),Z4722,Z7848,(R Z1329 u30 30)⟩,⟨(R u101 Z2310 101),Z5816,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),Z6886,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z745,Z4160,(R Z7426 u104 104),Z745⟩,⟨(R u94 Z1530 94),(R Z5174 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2451,Z6100,Z2451,Z2451⟩,⟨Z3201,(R Z6974 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R (R Z7075 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u91 Z964 91),Z4376,(R Z7643 u98 98),(R u91 Z964 91)⟩,⟨Z1818,(R Z5457 u86 86),Z1818,Z1818⟩,⟨Z2681,Z6344,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3651,Z7172,(R u65 Z437 65)⟩,⟨Z1184,Z4598,(R Z7771 u104 104),Z1184⟩,⟨(R u8 Z2031 8),Z5677,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2865,Z6584,Z2865,Z2865⟩⟩,⟨⟨(R Z644 u5 5),Z3874,Z7303,(R Z644 u5 5)⟩,⟨(R u27 Z1377 27),Z5078,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6905,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z771,Z4200,(R Z7453 u104 104),Z771⟩,⟨(R u27 Z1558 27),(R Z5204 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R (R Z6142 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3257,(R Z7000 u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,Z7094,(R u65 Z129 65)⟩,⟨(R Z1013 u4 4),Z4436,(R Z7661 u104 104),(R Z1013 u4 4)⟩,⟨(R u101 Z1891 101),(R Z5481 u86 86),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2714 37),Z6388,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z486,Z3739,Z7199,Z486⟩,⟨Z1208,Z4650,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1208⟩,⟨Z2150,(R Z5748 u120 120),Z2150,Z2150⟩,⟨Z2881,(R Z6624 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z684,Z4054,(R Z7357 u98 98),Z684⟩,⟨Z1394,(R Z5099 u86 86),Z1394,Z1394⟩,⟨Z2381,Z6032,Z2381,Z2381⟩,⟨(R Z3103 u108 108),(R Z6924 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z793,Z4244,(R (R Z7470 u44 44) u108 108),Z793⟩,⟨(R u91 Z1597 91),(R Z5317 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R Z6204 u104 104),Z2585,Z2585⟩,⟨Z3274,(R (R Z7017 u44 44) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3566,(R Z7133 u98 98),(R u8 Z263 8)⟩,⟨(R u68 Z1034 68),(R Z4500 u120 120),Z7678,(R u68 Z1034 68)⟩,⟨(R u37 Z1908 37),(R (R Z5505 u86 86) u120 120),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2776,(R (R Z6466 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u91 Z544 91),Z3787,(R (R Z7249 u98 98) u104 104),(R u91 Z544 91)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z4682,(R Z7815 u104 104),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2217 u108 108),(R Z5784 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),Z6664,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z710,Z4122,Z7384,Z710⟩,⟨(R u91 Z1426 91),(R Z5144 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,(R Z6072 u104 104),Z2427,Z2427⟩,⟨Z3160,Z6943,Z3160,Z3160⟩⟩,⟨⟨(R Z827 u72 72),(R Z4298 u120 120),Z7506,(R Z827 u72 72)⟩,⟨(R u94 Z1643 94),Z5376,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2632,(R Z6254 u98 98),Z2632,Z2632⟩,⟨Z3302,Z7034,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R Z7060 u104 104),(R u65 Z24 65)⟩,⟨Z918,(R Z4348 u86 86),(R (R Z7547 u44 44) u108 108),Z918⟩,⟨Z1735,(R Z5412 u120 120),Z1735,Z1735⟩,⟨Z2660,(R Z6318 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z362 8),Z3619,(R (R Z7155 u44 44) u108 108),(R u8 Z362 8)⟩,⟨Z1114,Z4550,(R (R (R Z7752 u44 44) u98 98) u108 108),Z1114⟩,⟨(R u37 Z1973 37),(R Z5594 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2832,(R Z6552 u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u68 Z605 68),Z3840,Z7279,(R u68 Z605 68)⟩,⟨(R u94 Z1345 94),Z4730,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2317 101),Z5838,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z6892,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z753,Z4168,Z7430,Z753⟩,⟨(R u94 Z1538 94),(R Z5179 u120 120),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2465,Z6116,Z2465,Z2465⟩,⟨Z3205,Z6978,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,Z7079,(R u1 Z45 1)⟩,⟨(R u91 Z973 91),Z4394,(R Z7647 u98 98),(R u91 Z973 91)⟩,⟨Z1830,(R Z5467 u86 86),Z1830,Z1830⟩,⟨Z2688,(R Z6362 u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z450 65),Z3668,(R Z7180 u104 104),(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),(R Z4608 u120 120),(R Z7775 u104 104),(R Z1196 u85 85)⟩,⟨Z2086,Z5700,Z2086,Z2086⟩,⟨Z2869,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z666,Z3878,(R Z7333 u98 98),Z666⟩,⟨(R u91 Z1381 91),(R Z5084 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2351,(R Z5865 u120 120),Z2351,Z2351⟩,⟨Z3052,(R (R Z6910 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z775,Z4208,Z7458,Z775⟩,⟨(R u27 Z1565 27),(R Z5221 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2544,Z6161,Z2544,Z2544⟩,⟨Z3262,Z7004,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3515,(R (R Z7111 u44 44) u108 108),(R u68 Z187 68)⟩,⟨(R u68 Z1018 68),Z4448,(R Z7665 u104 104),(R u68 Z1018 68)⟩,⟨(R u101 Z1895 101),(R (R Z5490 u86 86) u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),Z6394,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,Z3746,(R Z7205 u98 98),Z501⟩,⟨(R u8 Z1213 8),(R Z4659 u120 120),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u8 Z1213 8)⟩,⟨(R Z2166 u108 108),Z5752,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2918 57),(R (R Z6632 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z698,Z4072,(R (R Z7363 u44 44) u108 108),Z698⟩,⟨(R u27 Z1398 27),Z5108,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z6040,Z2389,Z2389⟩,⟨(R u57 Z3117 57),Z6929,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z804,Z4252,Z7475,Z804⟩,⟨(R Z1627 u30 30),(R Z5324 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2591 u98 98),Z6218,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3278,(R (R Z7021 u44 44) u108 108),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z3572,(R Z7137 u104 104),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨(R u21 Z1047 21),Z4512,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u21 Z1047 21)⟩,⟨(R u37 Z1912 37),(R Z5538 u120 120),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2796,Z6473,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z554 91),Z3813,(R Z7254 u98 98),(R u91 Z554 91)⟩,⟨Z1254,Z4690,(R (R Z7821 u44 44) u108 108),Z1254⟩,⟨Z2222,Z5796,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6680,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4132 u86 86),(R Z7401 u98 98),(R u94 Z714 94)⟩,⟨(R u91 Z1430 91),Z5151,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2432,(R (R Z6076 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3186,(R Z6949 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4308,(R (R Z7523 u98 98) u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u94 Z1647 94),Z5383,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2644,(R Z6264 u104 104),Z2644,Z2644⟩,⟨(R Z3311 u120 120),Z7038,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z7064,(R u65 Z28 65)⟩,⟨(R Z933 u66 66),(R Z4358 u86 86),Z7553,(R Z933 u66 66)⟩,⟨Z1786,(R Z5424 u86 86),Z1786,Z1786⟩,⟨Z2664,Z6326,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z369 8),Z3635,Z7159,(R u8 Z369 8)⟩,⟨(R u21 Z1152 21),Z4572,(R Z7759 u98 98),(R u21 Z1152 21)⟩,⟨(R u101 Z1997 101),Z5619,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2855 u120 120),(R Z6560 u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z621,Z3860,Z7287,Z621⟩,⟨(R u94 Z1352 94),(R Z5043 u120 120),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2329,(R Z5843 u120 120),Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z6896,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z758,Z4178,(R (R Z7445 u98 98) u104 104),Z758⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5185,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6130 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3233,(R Z6992 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3447,(R Z7085 u98 98),(R u1 Z104 1)⟩,⟨(R u91 Z982 91),Z4404,(R Z7651 u98 98),(R u91 Z982 91)⟩,⟨(R u37 Z1875 37),(R Z5471 u86 86),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2695 u120 120),(R Z6369 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z472,Z3691,Z7188,Z472⟩,⟨(R Z1200 u85 85),Z4616,(R (R Z7779 u44 44) u108 108),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),Z5710,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2873,(R Z6609 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z671,Z3882,Z7337,Z671⟩,⟨(R u91 Z1385 91),(R Z5088 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,(R Z5870 u120 120),Z2367,Z2367⟩,⟨(R Z3076 u44 44),Z6914,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u8 Z779 8),Z4216,(R Z7462 u104 104),(R u8 Z779 8)⟩,⟨(R u91 Z1580 91),Z5278,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2557,Z6178,Z2557,Z2557⟩,⟨Z3266,(R (R (R Z7009 u44 44) u104 104) u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3522,Z7115,(R u68 (R Z191 u66 66) 68)⟩,⟨Z1026,Z4464,(R (R Z7669 u44 44) u108 108),Z1026⟩,⟨(R u101 Z1899 101),(R Z5494 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,(R Z6456 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R Z510 u66 66),Z3754,Z7212,(R Z510 u66 66)⟩,⟨(R u8 Z1217 8),Z4666,(R Z7806 u104 104),(R u8 Z1217 8)⟩,⟨Z2170,(R Z5764 u120 120),Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z702,Z4096,(R Z7373 u104 104),Z702⟩,⟨(R u27 Z1402 27),Z5128,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,Z6048,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z6934,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z810,Z4260,Z7479,Z810⟩,⟨Z1631,Z5333,Z1631,Z1631⟩,⟨Z2600,Z6225,Z2600,Z2600⟩,⟨Z3282,Z7025,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3578,Z7143,(R u8 Z310 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4524,(R Z7738 u98 98),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1939 101),Z5552,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6480,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z560,Z3820,(R (R (R Z7265 u44 44) u104 104) u108 108),Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4704,(R (R Z7826 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2287 37),(R Z5807 u120 120),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2948 57),Z6696,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z719,Z4142,Z7405,Z719⟩,⟨(R u21 Z1467 21),Z5155,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2437,Z6084,Z2437,Z2437⟩,⟨(R u94 Z3193 94),Z6953,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4318 u86 86),(R Z7528 u98 98),(R Z878 u85 85)⟩,⟨Z1652,Z5387,Z1652,Z1652⟩,⟨Z2648,Z6282,Z2648,Z2648⟩,⟨(R Z3316 u120 120),Z7044,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,Z7070,(R u65 Z32 65)⟩,⟨(R u27 Z941 27),(R Z4366 u86 86),Z7558,(R u27 Z941 27)⟩,⟨Z1813,(R Z5445 u86 86),Z1813,Z1813⟩,⟨Z2670,Z6334,Z2670,Z2670⟩⟩,⟨⟨Z406,Z3642,Z7166,Z406⟩,⟨Z1180,Z4588,(R Z7766 u98 98),Z1180⟩,⟨(R u8 Z2021 8),Z5663,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2861,(R Z6570 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z637,Z3864,(R Z7297 u98 98),Z637⟩,⟨(R u27 Z1364 27),(R Z5073 u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2335,Z5850,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6900,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z764,Z4188,(R Z7449 u98 98),Z764⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5190,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u57 Z2490 57),(R Z6138 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3245,(R Z6996 u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3465,Z7089,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1002,Z4416,Z7655,Z1002⟩,⟨(R u37 Z1885 37),(R (R Z5477 u86 86) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2699 u120 120),Z6378,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z481,Z3713,(R Z7194 u104 104),Z481⟩,⟨(R u8 Z1204 8),Z4628,Z7789,(R u8 Z1204 8)⟩,⟨Z2117,Z5736,Z2117,Z2117⟩,⟨Z2877,(R Z6614 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z676,Z3886,(R Z7353 u98 98),Z676⟩,⟨(R u91 Z1390 91),(R Z5095 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z5898,Z2377,Z2377⟩,⟨(R Z3099 u108 108),Z6918,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z788 8),Z4230,(R Z7466 u104 104),(R u8 Z788 8)⟩,⟨(R u91 Z1590 91),Z5296,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,(R Z6194 u98 98),Z2568,Z2568⟩,⟨Z3270,(R Z7013 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3533,(R (R Z7129 u98 98) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1030,Z4486,Z7673,Z1030⟩,⟨(R u101 Z1904 101),(R Z5500 u86 86),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2766,(R Z6461 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u27 Z522 27),Z3776,(R (R Z7231 u44 44) u108 108),(R u27 Z522 27)⟩,⟨(R u8 Z1221 8),Z4674,(R Z7811 u104 104),(R u8 Z1221 8)⟩,⟨(R Z2194 u44 44),Z5776,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z6656,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z706,(R Z4108 u120 120),(R (R Z7377 u44 44) u108 108),Z706⟩,⟨(R u91 Z1422 91),Z5135,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2414,(R Z6064 u98 98),Z2414,Z2414⟩,⟨(R u121 Z3144 121),(R (R Z6939 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z819,Z4288,Z7488,Z819⟩,⟨(R u94 Z1636 94),Z5339,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2624,Z6240,Z2624,Z2624⟩,⟨Z3294,Z7030,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3595,(R Z7147 u104 104),(R Z348 u72 72)⟩,⟨(R u21 Z1098 21),Z4532,(R (R Z7744 u98 98) u104 104),(R u21 Z1098 21)⟩,⟨(R u37 Z1959 37),(R Z5568 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2811,Z6490,Z2811,Z2811⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3824,(R Z7269 u104 104),(R (R Z587 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4714 u120 120),Z7835,(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2296 37),(R Z5812 u120 120),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2952 57),Z6710,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z731,Z4150,Z7409,Z731⟩,⟨(R u94 Z1483 94),Z5163,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2444,Z6093,Z2444,Z2444⟩,⟨(R u94 Z3197 94),Z6957,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z896,(R Z4328 u86 86),(R (R (R Z7539 u44 44) u104 104) u108 108),Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5401,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2652,Z6301,Z2652,Z2652⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3341,Z7056,(R u1 Z11 1)⟩,⟨Z908,(R Z4342 u86 86),(R Z7544 u104 104),Z908⟩,⟨Z1726,(R Z5408 u120 120),Z1726,Z1726⟩,⟨Z2657,Z6314,Z2657,Z2657⟩⟩,⟨⟨(R u8 Z356 8),Z3616,(R (R Z7152 u44 44) u108 108),(R u8 Z356 8)⟩,⟨Z1107,Z4544,(R (R (R Z7749 u44 44) u98 98) u108 108),Z1107⟩,⟨(R u37 Z1970 37),(R Z5583 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2829,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u68 Z593 68),Z3833,(R (R Z7274 u44 44) u108 108),(R u68 Z593 68)⟩,⟨(R Z1330 u30 30),Z4724,Z7849,(R Z1330 u30 30)⟩,⟨(R u101 Z2311 101),(R Z5819 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),Z6887,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z749,Z4162,(R (R Z7427 u44 44) u108 108),Z749⟩,⟨(R u94 Z1532 94),Z5175,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2455,Z6110,Z2455,Z2455⟩,⟨(R u94 Z3202 94),(R (R Z6975 u44 44) u108 108),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7076,(R u1 Z42 1)⟩,⟨(R u91 Z967 91),Z4380,(R (R Z7644 u98 98) u104 104),(R u91 Z967 91)⟩,⟨Z1819,(R (R Z5460 u86 86) u120 120),Z1819,Z1819⟩,⟨Z2682,Z6345,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z441 65),Z3661,Z7173,(R u65 Z441 65)⟩,⟨Z1193,Z4600,(R Z7772 u104 104),Z1193⟩,⟨Z2032,Z5678,Z2032,Z2032⟩,⟨Z2866,Z6586,Z2866,Z2866⟩⟩,⟨⟨Z647,Z3875,Z7308,Z647⟩,⟨(R u91 Z1378 91),Z5079,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,(R Z5857 u120 120),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6907 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z772,Z4202,(R (R Z7454 u44 44) u108 108),Z772⟩,⟨(R u27 Z1559 27),(R Z5212 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,Z6154,Z2537,Z2537⟩,⟨Z3258,(R Z7001 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R Z7108 u98 98),(R u65 Z130 65)⟩,⟨(R Z1014 u4 4),Z4440,(R Z7662 u104 104),(R Z1014 u4 4)⟩,⟨(R u101 Z1892 101),(R Z5487 u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6390,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z488,Z3741,Z7200,Z488⟩,⟨(R u8 Z1209 8),Z4652,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u8 Z1209 8)⟩,⟨Z2162,(R Z5749 u120 120),Z2162,Z2162⟩,⟨Z2884,(R Z6626 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z686,(R Z4062 u86 86),(R Z7358 u98 98),Z686⟩,⟨(R u27 Z1395 27),(R Z5100 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨Z3105,(R (R Z6925 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u8 Z794 8),Z4246,(R (R Z7471 u44 44) u108 108),(R u8 Z794 8)⟩,⟨(R u91 Z1598 91),(R Z5318 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u98 98),Z6210,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3275,(R (R Z7018 u44 44) u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3568,(R Z7134 u98 98),(R Z272 u5 5)⟩,⟨(R u68 Z1035 68),Z4504,Z7683,(R u68 Z1035 68)⟩,⟨(R u37 Z1909 37),(R Z5507 u86 86),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2777,(R (R Z6468 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u91 Z546 91),Z3799,(R (R (R Z7250 u44 44) u98 98) u108 108),(R u91 Z546 91)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z4684,(R Z7817 u104 104),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z2219 u108 108),(R Z5785 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),Z6665,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u94 Z711 94),Z4124,Z7388,(R u94 Z711 94)⟩,⟨(R u91 Z1427 91),Z5145,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,(R (R Z6073 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3172,Z6944,Z3172,Z3172⟩⟩,⟨⟨(R Z828 u72 72),(R Z4300 u120 120),Z7507,(R Z828 u72 72)⟩,⟨(R u94 Z1644 94),Z5377,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2639,(R Z6256 u98 98),Z2639,Z2639⟩,⟨Z3303,Z7035,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R (R Z7061 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z924,(R Z4352 u86 86),(R (R Z7548 u44 44) u108 108),Z924⟩,⟨Z1737,(R Z5413 u120 120),Z1737,Z1737⟩,⟨Z2661,(R Z6320 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z363 8),Z3620,(R (R Z7156 u44 44) u108 108),(R u8 Z363 8)⟩,⟨(R Z1121 u30 30),Z4552,(R (R (R Z7753 u44 44) u98 98) u108 108),(R Z1121 u30 30)⟩,⟨(R u37 Z1974 37),Z5601,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,(R Z6554 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u68 Z608 68),Z3854,Z7280,(R u68 Z608 68)⟩,⟨Z1347,Z4732,Z1347,Z1347⟩,⟨(R u101 Z2320 101),(R Z5839 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),(R Z6893 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z754,Z4172,Z7431,Z754⟩,⟨(R u94 Z1539 94),Z5181,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2471,Z6121,Z2471,Z2471⟩,⟨Z3211,Z6979,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3443,Z7080,Z88⟩,⟨(R u91 Z977 91),Z4396,(R Z7648 u98 98),(R u91 Z977 91)⟩,⟨(R u68 Z1854 68),(R Z5468 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2689,(R Z6363 u98 98),Z2689,Z2689⟩⟩,⟨⟨Z455,Z3670,(R (R Z7181 u44 44) u108 108),Z455⟩,⟨(R Z1197 u85 85),Z4610,(R (R Z7776 u44 44) u108 108),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),(R Z5703 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2870,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2870,Z2870⟩⟩,⟨⟨Z668,Z3879,Z7334,Z668⟩,⟨(R u91 Z1382 91),Z5085,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2353,Z5866,Z2353,Z2353⟩,⟨(R Z3073 u44 44),Z6911,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z776,Z4210,Z7459,Z776⟩,⟨(R u27 Z1566 27),Z5233,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,Z6173,Z2547,Z2547⟩,⟨Z3263,Z7005,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3517,Z7112,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1019,Z4452,(R Z7666 u104 104),Z1019⟩,⟨(R u101 Z1896 101),(R Z5491 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),Z6396,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z506 u66 66),Z3749,(R Z7207 u104 104),(R Z506 u66 66)⟩,⟨Z1214,(R Z4660 u120 120),(R Z7803 u104 104),Z1214⟩,⟨(R (R Z2167 u98 98) u108 108),Z5755,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z6636 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z699,Z4076,(R (R (R Z7370 u44 44) u104 104) u108 108),Z699⟩,⟨(R u27 Z1399 27),(R Z5111 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z6042,Z2392,Z2392⟩,⟨(R u57 Z3118 57),Z6930,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z806,(R Z4254 u86 86),Z7476,Z806⟩,⟨(R Z1628 u30 30),(R Z5325 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2592 u98 98),Z6220,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3279,Z7022,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z300,Z3574,(R (R Z7138 u44 44) u108 108),Z300⟩,⟨(R u21 Z1051 21),Z4516,(R Z7735 u98 98),(R u21 Z1051 21)⟩,⟨(R u37 Z1913 37),Z5540,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2800 u120 120),Z6474,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3816,(R Z7257 u104 104),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4692,(R (R Z7822 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R Z5798 u120 120),Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6692,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z715,Z4134,Z7402,Z715⟩,⟨Z1446,Z5152,Z1446,Z1446⟩,⟨Z2433,Z6078,Z2433,Z2433⟩,⟨Z3187,Z6950,Z3187,Z3187⟩⟩,⟨⟨(R u65 Z859 65),Z4312,(R (R (R Z7524 u44 44) u98 98) u108 108),(R u65 Z859 65)⟩,⟨(R u94 Z1648 94),Z5384,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2645,Z6274,Z2645,Z2645⟩,⟨(R Z3312 u120 120),Z7039,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3384,Z7065,(R u65 Z29 65)⟩,⟨(R (R Z934 u66 66) u86 86),(R Z4360 u86 86),Z7554,(R (R Z934 u66 66) u86 86)⟩,⟨Z1787,(R (R Z5427 u86 86) u120 120),Z1787,Z1787⟩,⟨Z2665,Z6328,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z373 8),Z3637,Z7160,(R u8 Z373 8)⟩,⟨(R u21 Z1160 21),(R Z4576 u120 120),(R Z7762 u98 98),(R u21 Z1160 21)⟩,⟨(R u101 Z1998 101),(R Z5634 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2856 u120 120),(R Z6561 u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z628,Z3861,Z7292,Z628⟩,⟨Z1357,Z5066,Z1357,Z1357⟩,⟨Z2330,(R Z5847 u120 120),Z2330,Z2330⟩,⟨(R u121 Z2981 121),Z6897,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z759,Z4180,(R (R (R Z7446 u44 44) u98 98) u108 108),Z759⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5187 u120 120),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2485 u104 104),Z6134,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3234,(R (R Z6993 u98 98) u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3449,Z7086,(R u68 (R u65 Z115 65) 68)⟩,⟨Z985,(R Z4406 u120 120),(R Z7652 u104 104),Z985⟩,⟨(R u37 Z1876 37),(R Z5474 u86 86),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2696 u120 120),(R Z6370 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z475,Z3694,Z7190,Z475⟩,⟨Z1201,Z4620,(R (R Z7780 u44 44) u108 108),Z1201⟩,⟨(R u121 Z2106 121),Z5711,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,(R Z6610 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z672,Z3883,Z7339,Z672⟩,⟨(R u91 Z1387 91),(R Z5090 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R Z5871 u120 120),Z2368,Z2368⟩,⟨(R Z3077 u44 44),Z6915,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z783,Z4220,(R Z7463 u104 104),Z783⟩,⟨(R u91 Z1584 91),(R Z5281 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2560,Z6180,Z2560,Z2560⟩,⟨Z3267,(R Z7010 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3524,Z7116,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1027 68),Z4468,(R (R Z7670 u44 44) u108 108),(R u68 Z1027 68)⟩,⟨(R u101 Z1901 101),(R (R Z5495 u86 86) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2760,Z6457,Z2760,Z2760⟩⟩,⟨⟨(R Z511 u66 66),Z3756,(R Z7228 u98 98),(R Z511 u66 66)⟩,⟨(R u8 Z1218 8),Z4668,(R Z7807 u104 104),(R u8 Z1218 8)⟩,⟨Z2181,Z5768,Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4098,(R Z7374 u104 104),(R u94 Z703 94)⟩,⟨(R u27 Z1403 27),Z5129,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z6054,Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R Z6936 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z813,Z4264,Z7482,Z813⟩,⟨(R Z1632 u30 30),Z5334,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2606,Z6234,Z2606,Z2606⟩,⟨Z3283,Z7026,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3589,Z7144,(R Z326 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4526,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1940 101),(R Z5555 u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2804 u86 86),Z6482,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z565,Z3821,(R Z7266 u104 104),Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4708,(R (R Z7827 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2290 37),Z5808,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2949 57),Z6697,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4144,Z7406,Z724⟩,⟨(R Z1470 u30 30),Z5158,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2438,Z6086,Z2438,Z2438⟩,⟨(R u94 Z3194 94),Z6954,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z883,(R Z4320 u86 86),(R Z7531 u104 104),Z883⟩,⟨Z1657,Z5388,Z1657,Z1657⟩,⟨Z2649,Z6293,Z2649,Z2649⟩,⟨Z3317,(R Z7045 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3415,(R Z7072 u98 98),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),(R Z4368 u86 86),Z7562,(R u27 Z945 27)⟩,⟨Z1814,(R Z5448 u86 86),Z1814,Z1814⟩,⟨Z2675,Z6336,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z408 1),Z3644,Z7167,(R u1 Z408 1)⟩,⟨Z1181,Z4592,(R Z7767 u98 98),Z1181⟩,⟨(R u8 Z2027 8),Z5670,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2862,(R Z6572 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R Z639 u5 5),Z3866,(R Z7299 u104 104),(R Z639 u5 5)⟩,⟨(R u27 Z1365 27),Z5074,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2336,Z5851,Z2336,Z2336⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6901,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z765,(R Z4194 u86 86),(R Z7450 u98 98),Z765⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5191,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u121 Z2516 121),(R Z6139 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3246,(R Z6997 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,Z7090,(R u65 Z125 65)⟩,⟨Z1004,Z4420,Z7656,Z1004⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5478 u86 86),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2700,Z6382,Z2700,Z2700⟩⟩,⟨⟨Z483,Z3715,(R (R Z7195 u44 44) u108 108),Z483⟩,⟨Z1205,(R Z4636 u120 120),Z7791,Z1205⟩,⟨Z2126,Z5737,Z2126,Z2126⟩,⟨Z2878,(R Z6618 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z678,Z3947,(R (R Z7354 u98 98) u104 104),Z678⟩,⟨(R u91 Z1391 91),(R Z5096 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,(R Z5922 u104 104),Z2378,Z2378⟩,⟨Z3100,Z6920,Z3100,Z3100⟩⟩,⟨⟨Z789,Z4232,(R Z7467 u104 104),Z789⟩,⟨(R u91 Z1591 91),Z5305,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,(R Z6196 u98 98),Z2574,Z2574⟩,⟨Z3271,(R Z7014 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z247,Z3539,(R (R (R Z7130 u44 44) u98 98) u108 108),Z247⟩,⟨(R u68 Z1031 68),Z4488,Z7674,(R u68 Z1031 68)⟩,⟨Z1905,(R Z5501 u86 86),Z1905,Z1905⟩,⟨Z2768,(R Z6462 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u27 Z531 27),Z3780,Z7232,(R u27 Z531 27)⟩,⟨Z1232,Z4676,(R Z7812 u104 104),Z1232⟩,⟨Z2207,(R Z5779 u120 120),Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z6658,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4112,(R (R Z7378 u44 44) u108 108),(R u94 Z707 94)⟩,⟨(R u91 Z1423 91),Z5136,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2415,Z6066,Z2415,Z2415⟩,⟨(R u121 Z3150 121),Z6940,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z822,Z4290,(R Z7502 u98 98),Z822⟩,⟨Z1640,Z5354,Z1640,Z1640⟩,⟨Z2626,Z6245,Z2626,Z2626⟩,⟨Z3296,Z7031,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3596,(R Z7148 u104 104),(R Z349 u72 72)⟩,⟨(R u21 Z1099 21),Z4536,(R (R Z7745 u98 98) u104 104),(R u21 Z1099 21)⟩,⟨(R u37 Z1960 37),Z5569,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2813,(R Z6534 u98 98),Z2813,Z2813⟩⟩,⟨⟨(R Z588 u44 44),Z3825,(R Z7270 u104 104),(R Z588 u44 44)⟩,⟨Z1307,(R Z4716 u120 120),Z7836,Z1307⟩,⟨Z2299,(R Z5813 u120 120),Z2299,Z2299⟩,⟨(R u57 Z2953 57),Z6712,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z733,Z4152,Z7410,Z733⟩,⟨(R Z1499 u85 85),Z5164,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2445,Z6094,Z2445,Z2445⟩,⟨Z3198,Z6958,Z3198,Z3198⟩⟩,⟨⟨Z898,(R Z4332 u86 86),(R Z7540 u104 104),Z898⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5402,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2653,Z6302,Z2653,Z2653⟩,⟨Z3326,Z7049,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37549 ok37549)
