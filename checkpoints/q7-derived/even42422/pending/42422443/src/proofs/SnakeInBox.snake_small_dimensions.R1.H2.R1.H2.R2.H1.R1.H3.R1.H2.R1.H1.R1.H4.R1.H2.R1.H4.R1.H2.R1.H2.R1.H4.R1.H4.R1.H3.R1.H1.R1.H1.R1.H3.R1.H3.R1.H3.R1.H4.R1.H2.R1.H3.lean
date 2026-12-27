import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s37600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 126458065453158) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570860085) (lf 806222408020246540) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 8781343810401557757964) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 3408241) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 954865386053386268) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862567457) (lf 1044919782925033498) (lf 70922862567457) (lf 70922862567457)) (node (lf 69826438324327) (lf 8781370833098833657870) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295670931) (lf 1144021519011135528) (lf 14295670931) (lf 14295670931)) (node (lf 11142328850567662002214) (lf 9298275998224501112872) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794255) (lf 1071960077420576828) (lf 1794255) (lf 1794255)) (node (lf 2039929) (lf 891797393983979546) (lf 2039929) (lf 2039929))) (node (node (lf 4093878285) (lf 864776900026302492) (lf 4093878285) (lf 4093878285)) (node (lf 9002857885867424759972) (lf 9298276011418640646208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 191321466421276) (lf 8559982879317617229832) (lf 191321466421276) (lf 191321466421276)) (node (lf 70926889590849) (lf 9445624768634053771300) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597603) (lf 3309885) (lf 1597603) (lf 1597603)) (node (lf 1368227) (lf 954862087250018328) (lf 1368227) (lf 1368227)) (node (lf 95509714816837451367415836) (lf 999897532962947084) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076870068535266394310) (lf 8560027917512914272268) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 1144024266984898588) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557105825) (lf 87968916832288) (lf 106115557105825) (lf 106115557105825)) (node (lf 8657903697) (lf 7305757407988951777294) (lf 8657903697) (lf 8657903697))) (node (node (lf 10671562903) (lf 1008913531397734458) (lf 10671562903) (lf 10671562903)) (node (lf 131403384938639) (lf 9371810775139363586092) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 122057803939920) (lf 16040714439) (lf 16040714439)) (node (lf 17114816731) (lf 738678305187987488) (lf 17114816731) (lf 17114816731))) (node (node (lf 52229017165839) (lf 783718703803252776) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564839) (lf 1117019164847833190) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 8560027915313891016712) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224555201) (lf 8191246178216592326704) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 6641584557038233780252) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971869) (lf 792711603165724686) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904835916005) (lf 891789697402585100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113811198713999) (lf 107213927612460) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266259734690) (lf 8264916051025648255006) (lf 102266259734690) (lf 102266259734690)) (node (lf 2654308) (lf 1044933530847346724) (lf 2654308) (lf 2654308)) (node (lf 2023635) (lf 8781695092272004923406) (lf 2023635) (lf 2023635))) (node (node (lf 10805780617) (lf 125357748936804) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783081) (lf 9298276000423524368428) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376054855) (lf 1153057309863182440) (lf 6376054855) (lf 6376054855)) (node (lf 2089087) (lf 8781496943784004911136) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076303) (lf 864786795630952494) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639529) (lf 9372081032898448162936) (lf 8120639529) (lf 8120639529)) (node (lf 8657838175) (lf 891787498379329544) (lf 8657838175) (lf 8657838175)) (node (lf 3227913) (lf 8560181066288524214332) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 13356032135) (lf 13356032135)) (node (lf 6912548903) (lf 9371720694350722990108) (lf 6912548903) (lf 6912548903)) (node (lf 4228243487) (lf 1153057303823384590) (lf 4228243487) (lf 4228243487)) (node (lf 16980418733) (lf 6051225688587089690638) (lf 16980418733) (lf 16980418733))) (node (node (lf 720655664502898824) (lf 109964250251288) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11611185293) (lf 9371810772940340330536) (lf 11611185293) (lf 11611185293)) (node (lf 8486466157489704943750) (lf 1153019922709741616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712114405) (lf 8560027925209495666714) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073901723) (lf 1144037463741677664) (lf 120409073901723) (lf 120409073901723)) (node (lf 417827) (lf 9298167918430513791028) (lf 417827) (lf 417827)) (node (lf 189122443132952) (lf 6051171642093026263048) (lf 189122443132952) (lf 189122443132952)) (node (lf 9445881521099733975230) (lf 9445804910420125663264) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293663) (lf 109964048859200) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819341499) (lf 1112479277041090568) (lf 12819341499) (lf 12819341499)) (node (lf 140752589668512) (lf 6493893502061884063756) (lf 140752589668512) (lf 140752589668512)) (node (lf 3277083) (lf 8560289158177139441734) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 1144031962760986710) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977645) (lf 1112477078286237708) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 6936696424625011425292) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3424627) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826474012186542088) (lf 9150422815860589019164) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96718788228421268288176160) (lf 738678303241830432) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140203773452463) (lf 738668409583337486) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295441541) (lf 1135014320024813612) (lf 14295441541) (lf 14295441541)) (node (lf 11879702671) (lf 6862999537914772619308) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 108863664291910) (lf 1695823) (lf 1695823)) (node (lf 9445854497302812360888) (lf 9445624763136495632410) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361549) (lf 1026906486611935260) (lf 10537361549) (lf 10537361549)) (node (lf 417831) (lf 126458065911910) (lf 417831) (lf 417831)) (node (lf 1826911) (lf 6493974564656153624584) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 1153011673150914596) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 1117002668952191000) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 1071933684510515212) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076870067985174806694) (lf 7305703363693911605260) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918820095555379332) (lf 3473789) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128105521225897) (lf 1135023664799907868) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 1044923082466983968) (lf 141300197695665) (lf 141300197695665)) (node (lf 1657395038999347280) (lf 8781496933888400261134) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 14429642899) (lf 109964250579008) (lf 14429642899) (lf 14429642899)) (node (lf 26941189365801) (lf 1117002670294368300) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714383) (lf 130849266335795) (lf 16040714383) (lf 16040714383)) (node (lf 2072701) (lf 9445471644047699640352) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615255) (lf 1026913083681701928) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023591) (lf 1117015867118256224) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161194702) (lf 7305703361494888349704) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1157564759124213952) (lf 999895880608383024) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 8264898035527627112476) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401697948) (lf 1112492471583473678) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835915945) (lf 9445624755439914237964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927837191354318991) (lf 107215269789760) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12483674274) (lf 9371954882630858309662) (lf 12483674274) (lf 12483674274)) (node (lf 1630279) (lf 1153019921904435236) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 6493974574551758274586) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278472) (lf 139651400097918) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318390276241) (lf 1008916279371497518) (lf 97318390276241) (lf 97318390276241)) (node (lf 118211661586583) (lf 5903588682303826657288) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711701987074490430) (lf 8560181050895361425440) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7010483411371519295630) (lf 1008901983707070510) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622745) (lf 16576544819) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329633) (lf 9445624753240890982408) (lf 70925010329633) (lf 70925010329633)) (node (lf 3244301) (lf 1044938474622943292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972292462395396) (lf 3211615) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11342766215) (lf 8264925057125391384604) (lf 11342766215) (lf 11342766215)) (node (lf 12953575583) (lf 738675009270349850) (lf 12953575583) (lf 12953575583)) (node (lf 16913301676) (lf 693632413309550606) (lf 16913301676) (lf 16913301676))) (node (node (lf 792721505079361672) (lf 109964250284060) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1417357) (lf 1026930677478359080) (lf 1417357) (lf 1417357)) (node (lf 127556839325832) (lf 103359462211635) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980549845) (lf 7305703371390492999706) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 1144040762276560998) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466531) (lf 116561655840826) (lf 1466531) (lf 1466531)) (node (lf 1007707) (lf 639585919246123016) (lf 1007707) (lf 1007707)) (node (lf 70927023841401) (lf 8191147092427720228900) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225560) (lf 1135012668878323776) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16845873339) (lf 846775145363636232) (lf 16845873339) (lf 16845873339)) (node (lf 15504023779) (lf 8190993956846249820172) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 9445777909713082318918) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 1035953268285292644) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723839311917) (lf 846775145632071692) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793767399556) (lf 3375481) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 954868684588318748) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421857) (lf 846764694902824992) (lf 106115691421857) (lf 106115691421857)) (node (lf 139654017433774) (lf 9445471634152094990350) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 954848893111255172) (lf 878307492533633076) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015240155279) (lf 7084387488397454164012) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465167) (lf 1044943977214443590) (lf 5436465167) (lf 5436465167)) (node (lf 2056315) (lf 1153006175592775706) (lf 2056315) (lf 2056315))) (node (node (lf 12684894365) (lf 864777999537930270) (lf 12684894365) (lf 12684894365)) (node (lf 1515699) (lf 1144031966519083094) (lf 1515699) (lf 1515699)) (node (lf 69825364418591) (lf 8191075019440519381000) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002361) (lf 9445777891021384646692) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 88255274414891845003001860) (lf 1117009266021957656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100906021021) (lf 1153057303689166860) (lf 139100906021021) (lf 139100906021021)) (node (lf 57731273498665) (lf 8781442889593360089100) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 8560118009301034123428) (lf 9150593952646429409308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933595545776) (lf 846766893926080548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 111830139851395718072385586) (lf 8560181040999756775438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 1026927930309902400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477615) (lf 1117009267364134956) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 140749501890640) (lf 14698586323) (lf 14698586323)) (node (lf 17249050875) (lf 8191147090228696973344) (lf 17249050875) (lf 17249050875))) (node (node (lf 88521357582479) (lf 810742500590780460) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543157) (lf 1144050659022061688) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918370892693662) (lf 8781442887394336833544) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227907) (lf 8560289146082511536176) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 6641602571436743295004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 135799216144398) (lf 1564735) (lf 1564735)) (node (lf 128108474212521) (lf 1152998479011381260) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015053) (lf 123158389719136) (lf 97316511015053) (lf 97316511015053)) (node (lf 33538393350157) (lf 954858789788827688) (lf 33538393350157) (lf 33538393350157)) (node (lf 127007486189767) (lf 891811144321777712) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007157) (lf 8191075029336124031002) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251082) (lf 138552693776508) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446912544936) (lf 7084387492795500675124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108003719927611542) (lf 7305541231908302716936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887647) (lf 1044923081460154400) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140627843072142) (lf 109963243552820) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711688377) (lf 1112466082901360648) (lf 16711688377) (lf 16711688377)) (node (lf 8657838161) (lf 1152996279988125704) (lf 8657838161) (lf 8657838161)) (node (lf 3162383) (lf 8781650081564498575420) (lf 3162383) (lf 3162383)))) (node (node (node (lf 84122371432583) (lf 3342687) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419399) (lf 900818891990007836) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 1112485875318915098) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 9445426598155821203470) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 1144021518340046878) (lf 1269907) (lf 1269907)) (node (lf 103915728511117) (lf 1035944473802883112) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 999902483382517820) (lf 745551) (lf 745551)) (node (lf 16443416757) (lf 8781442897289941483546) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 783709907710230552) (lf 33537319477275) (lf 33537319477275)) (node (lf 11363716799950966136882) (lf 1135023666813173818) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 9445372551661757775880) (lf 16846151899) (lf 16846151899)) (node (lf 8658083961) (lf 846766895268331556) (lf 8658083961) (lf 8658083961))) (node (node (lf 88521357598865) (lf 123158725263456) (lf 88521357598865) (lf 88521357598865)) (node (lf 9224227824150620029082) (lf 135798813491208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 5903651734897633214476) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 1153043558988234832) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1144050654458658936) (lf 1335331) (lf 1335331)) (node (lf 68723570810909) (lf 76971183071244) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777063) (lf 6936714439023520940044) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 128104447402121) (lf 1026930676673052700) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744801) (lf 891800695136108576) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449944113) (lf 8191147080333092323342) (lf 7449944113) (lf 7449944113))) (node (node (lf 954862087519273092) (lf 1116999922052169780) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16040452263) (lf 900825490133614636) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1112519963132674118) (lf 7449862223) (lf 7449862223)) (node (lf 8523833403) (lf 9445804907121590779930) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 1116979578671136798) (lf 1302559) (lf 1302559)) (node (lf 2023609) (lf 1135030264822464608) (lf 2023609) (lf 2023609)) (node (lf 123710025195735) (lf 6493992579054663139336) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358969537) (lf 8191201142220318539824) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 125905424130211) (lf 8264852999531353325596) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557073053) (lf 806232303759261710) (lf 106115557073053) (lf 106115557073053)) (node (lf 8121032805) (lf 8191201122429109239820) (lf 8121032805) (lf 8121032805))) (node (node (lf 9961593105864873598986) (lf 107212585435160) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8560118009301034107016) (lf 9150620974244193681436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602263833815416992) (lf 98417297195044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2007251) (lf 1044913185855504398) (lf 2007251) (lf 2007251))) (node (node (lf 3825410057) (lf 1144021520621748288) (lf 3825410057) (lf 3825410057)) (node (lf 4362477609) (lf 9371909854331165917228) (lf 4362477609) (lf 4362477609)) (node (lf 8043744303020015894674) (lf 1071984266676387944) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141304224719037) (lf 7305757417884556427296) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365609119) (lf 1008900884195442732) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543145) (lf 9298276029010826690656) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 8191201120230085984264) (lf 6510338129) (lf 6510338129)) (node (lf 3358983) (lf 9445777897618454413360) (lf 3358983) (lf 3358983)))) (node (node (node (lf 10134610055) (lf 3227993) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 954857689471877148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 1112516660839645198) (lf 8523358271) (lf 8523358271)) (node (lf 1049465172316979368) (lf 8781695091172493295628) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417976457) (lf 138551552508028) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685025453) (lf 954865386858692648) (lf 12685025453) (lf 12685025453)) (node (lf 8486466157489772093634) (lf 1044933531652653104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389566565) (lf 6493992588950267789338) (lf 8389566565) (lf 8389566565))) (node (node (lf 120407194837147) (lf 1144031966183538774) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446778294416) (lf 9298023803242437673012) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510272537) (lf 8781280757807751200776) (lf 6510272537) (lf 6510272537)) (node (lf 140204578824383) (lf 8781650066171335786528) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 35736342749213) (lf 864793392700719162) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 1112473779482869768) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 9445804897225986129928) (lf 6510223393) (lf 6510223393)) (node (lf 3326223) (lf 999907975236288582) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110511187370119) (lf 3359079) (lf 110511187370119) (lf 110511187370119)) (node (lf 1384489) (lf 9297969746852769595420) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 98416626106394) (lf 1581121) (lf 1581121)) (node (lf 8523735143) (lf 7305631307199385174030) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 1026927928699289640) (lf 14161240211) (lf 14161240211)) (node (lf 11611185293) (lf 9371954888128416448552) (lf 11611185293) (lf 11611185293)) (node (lf 1695949) (lf 1044938479656304700) (lf 1695949) (lf 1695949)) (node (lf 2040055) (lf 8191201130125690634266) (lf 2040055) (lf 2040055))) (node (node (lf 4093878299) (lf 774704907478728732) (lf 4093878299) (lf 4093878299)) (node (lf 12685058213) (lf 1144024269400817728) (lf 12685058213) (lf 12685058213)) (node (lf 1126021967331868826) (lf 6936669400828223897608) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658083905) (lf 891802891542118436) (lf 8658083905) (lf 8658083905))) (node (node (lf 123708011454623) (lf 138551888052348) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026781) (lf 1071931485487259656) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604255219359170596) (lf 7305604284502109274124) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424553) (lf 9445777922907221852254) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 138552693358716) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064438813) (lf 806229005090111500) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241445) (lf 9445426597056309575692) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 7896044218846057807900) (lf 57727649128457) (lf 57727649128457)) (node (lf 70922862469153) (lf 1112516661644951578) (lf 70922862469153) (lf 70922862469153)) (node (lf 61030076833839) (lf 9445453619753585475598) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12147990681) (lf 878307491996762156) (lf 12147990681) (lf 12147990681)) (node (lf 91277957943850287122137102) (lf 9372080988917983051816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794243) (lf 1153024870713393212) (lf 1794243) (lf 1794243)) (node (lf 113643749955258445950943288) (lf 8191246166121964421146) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813403) (lf 109961632940060) (lf 10805813403) (lf 10805813403)) (node (lf 466995) (lf 9372062987713613070400) (lf 466995) (lf 466995)) (node (lf 1567320846489042972) (lf 8781343808202534502408) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8658067553) (lf 999889283538616356) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1859747) (lf 8265006119719660945432) (lf 1859747) (lf 1859747)) (node (lf 95509714830349899516968988) (lf 1112511163147206668) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870068535266394278) (lf 8781388846397831544844) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160357) (lf 1008922875233304604) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197728433) (lf 135800424103968) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657903665) (lf 846754800640425998) (lf 8657903665) (lf 8657903665))) (node (node (lf 10268893319) (lf 1035935129162006586) (lf 10268893319) (lf 10268893319)) (node (lf 131404458745999) (lf 1008916279237279788) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 135804584968272) (lf 13893165199) (lf 13893165199)) (node (lf 17114816699) (lf 8191093047033168429088) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882915351) (lf 864783497096069160) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564823) (lf 1144050658216755320) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 8781388844198808289288) (lf 140202699612319) (lf 140202699612319)) (node (lf 141303956119745) (lf 8560181059691454447664) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 95119098552453) (lf 6862945485923151052828) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100905906333) (lf 806241099852414990) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608659657) (lf 8191246158425383026700) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 783713206245908614) (lf 107214061830190) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11678351522) (lf 8412490003615593103390) (lf 11678351522) (lf 11678351522)) (node (lf 2654212) (lf 1112516662316040228) (lf 2654212) (lf 2654212)) (node (lf 2056419) (lf 9445777878926756741134) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 126457260564582) (lf 12416458905) (lf 12416458905)) (node (lf 97318524493969) (lf 9372062976718496792620) (lf 97318524493969) (lf 97318524493969)) (node (lf 5839052823) (lf 1153057310265835630) (lf 5839052823) (lf 5839052823)) (node (lf 70927023726687) (lf 9445579730438756728864) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122608365592731) (lf 109962840899630) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639513) (lf 135798813253640) (lf 8120639513) (lf 8120639513)) (node (lf 6510338081) (lf 8191246156226359771144) (lf 6510338081) (lf 6510338081)) (node (lf 3326217) (lf 8781541995173441486908) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912598055) (lf 6641611578635998052380) (lf 6912598055) (lf 6912598055)) (node (lf 8523341871) (lf 720660606197432346) (lf 8523341871) (lf 8523341871)) (node (lf 15369609389) (lf 6493947546356924235790) (lf 15369609389) (lf 15369609389))) (node (node (lf 792713258540826760) (lf 116561320017944) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1417381) (lf 116561655693352) (lf 1417381) (lf 1417381)) (node (lf 128106595147913) (lf 1153057306105086000) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712114389) (lf 8781388854094412939290) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 1117018065000661092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417811) (lf 9371954894725486215220) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 6493893499862860808200) (lf 1794139) (lf 1794139)) (node (lf 9445881518900173848766) (lf 6936768495413189017636) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 53330676293661) (lf 1008911879311720512) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559963) (lf 806241099449761800) (lf 105016045559963) (lf 105016045559963)) (node (lf 17181712544) (lf 6936615359831718608908) (lf 17181712544) (lf 17181712544)) (node (lf 3326235) (lf 8781650087062056714310) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 123708011454609) (lf 1117015862554853472) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221977629) (lf 806234502648332300) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029942616135) (lf 7305631306099873546252) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7379454313395251101828) (lf 3473779) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582280) (lf 9297996768450533867548) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268019740704) (lf 1112479278651703328) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139654017630414) (lf 8191093037137563779086) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14295670937) (lf 109964250431534) (lf 14295670937) (lf 14295670937)) (node (lf 16040468655) (lf 7084360466799689891884) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 108859637760070) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315284664) (lf 999883785980477466) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861595) (lf 1116978479159509020) (lf 12684861595) (lf 12684861595)) (node (lf 417815) (lf 139652205445246) (lf 417815) (lf 417815)) (node (lf 69825498701911) (lf 6936696422425988169736) (lf 69825498701911) (lf 69825498701911)) (node (lf 8658034753) (lf 8560289139485441769508) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 1144024266716463128) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 1071955127001006092) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908841) (lf 792710505600253964) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128104984289417) (lf 8265105201110486532124) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695649) (lf 1112516662047604768) (lf 141300197695649) (lf 141300197695649)) (node (lf 1657395038999347248) (lf 9445579720543152078862) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 10671546503) (lf 116561320345664) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622125) (lf 1144024268058640428) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 130853897093200) (lf 6510223439) (lf 6510223439)) (node (lf 8658067517) (lf 6936768493214165762080) (lf 8658067517) (lf 8658067517))) (node (node (lf 88521357615247) (lf 1035920282936459304) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023575) (lf 1117019165653139558) (lf 2023575) (lf 2023575)) (node (lf 8265145767599913156766) (lf 792708306576998408) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1157564758855778496) (lf 1044931877553176624) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 2617368583) (lf 2617368583)) (node (lf 125905424130181) (lf 8486258964412544385052) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298023808194401632412) (lf 891790796242968590) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108608430249) (lf 999876089399083020) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837191354310790) (lf 13423370384) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 1468229559387799623) (lf 1153057305299779620) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1859763) (lf 6936696432321592819738) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 117661972848726) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 1144024268192858158) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 6051162634893771505672) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358985967) (lf 8781541979780278698016) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191075032088930599054) (lf 1116988374764159022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622837) (lf 630578718045208584) (lf 16711622837) (lf 16711622837)) (node (lf 794705) (lf 999873890375827464) (lf 794705) (lf 794705)) (node (lf 3260685) (lf 1071960072789819452) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061028098481635332) (lf 3244383) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 9150368772665060474908) (lf 15503532199) (lf 15503532199)) (node (lf 17114341567) (lf 792718200235491354) (lf 17114341567) (lf 17114341567)) (node (lf 15302492332) (lf 8191048001141289992206) (lf 15302492332) (lf 15302492332))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 1035937876733116456) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556839325832) (lf 103366106153020) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980549813) (lf 792718202181648410) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 1135043458626453624) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466515) (lf 1008916280176803898) (lf 1466515) (lf 1466515)) (node (lf 745499) (lf 8190993954647226564616) (lf 745499) (lf 745499)) (node (lf 8658083965) (lf 8560081973902582349860) (lf 8658083965) (lf 8658083965))) (node (node (lf 10625756967207516209176) (lf 1144019868133081152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 138001394393243) (lf 1112492471180820488) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789603) (lf 8559928838321111941132) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 9445804931310846591046) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1117018061578109028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311901) (lf 1112492471449255948) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777123) (lf 8781370831999322030092) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744829) (lf 846775146974248992) (lf 141300197744829) (lf 141300197744829)) (node (lf 1144045712428351662) (lf 6936768483318561112078) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954862087519273106) (lf 109964250480692) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 131404458762415) (lf 954865387127128108) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989319) (lf 1112516664597741638) (lf 6375989319) (lf 6375989319)) (node (lf 8523849851) (lf 8560289133987883630618) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914654638221) (lf 116558836924446) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564857) (lf 1026943873765376096) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664186958) (lf 8560009900915381501960) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304359002337) (lf 9445804912619148918820) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 6862900449926877265948) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 693632411363393550) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121032807) (lf 9445525676248111906828) (lf 8121032807) (lf 8121032807))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8560081976655523119240) (lf 9298167905236374257692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933595545760) (lf 846775147242684452) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023669) (lf 8781541969884674048014) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1035935129564659776) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 1135023665873649708) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 140754065293392) (lf 14698602707) (lf 14698602707)) (node (lf 141304224768189) (lf 8560081971703559094304) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606352326807) (lf 837764098355052588) (lf 122606352326807) (lf 122606352326807)) (node (lf 3825639465) (lf 1144052858045317244) (lf 3825639465) (lf 3825639465)) (node (lf 9371950412022486253726) (lf 9445525674049088651272) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3252619) (lf 8781650074967428808752) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3260753) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 6862963500321660567580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592315) (lf 999877188910473230) (lf 4362592315) (lf 4362592315)) (node (lf 136904835670185) (lf 8560289126291302236172) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520417992841) (lf 125357412974692) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538124849165) (lf 8264925063722461151272) (lf 33538124849165) (lf 33538124849165)) (node (lf 118210990497927) (lf 1112497971423395888) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389599349) (lf 8560009910810986151962) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590957988797898440714) (lf 1008923970718318603) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 797232803100295312) (lf 8264979113515059462196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568553853078) (lf 630578719991365640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358887615) (lf 1071944679627030560) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8191210140077751713934) (lf 116560313319476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416524441) (lf 806222407751811080) (lf 12416524441) (lf 12416524441)) (node (lf 6510223393) (lf 8781650052977196253192) (lf 6510223393) (lf 6510223393)) (node (lf 3211535) (lf 9445732868219250393148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503581351) (lf 8264952078723155656732) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 846761396367941658) (lf 12819226783) (lf 12819226783)) (node (lf 7449960551) (lf 6051252710184853962766) (lf 7449960551) (lf 7449960551))) (node (node (lf 1728659) (lf 878307491728326696) (lf 1728659) (lf 1728659)) (node (lf 12685025453) (lf 1135023665605214248) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 999902479355985980) (lf 876623) (lf 876623)) (node (lf 991351) (lf 9445525683944693301274) (lf 991351) (lf 991351))) (node (node (lf 2214830107) (lf 1008889889079164952) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447589) (lf 1008916280579457088) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 5903651732698609958920) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808609) (lf 8191201135623248773156) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677910169) (lf 125357748519012) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548349) (lf 999897532694511624) (lf 1548349) (lf 1548349)) (node (lf 6778806309) (lf 6051225687487578062860) (lf 6778806309) (lf 6778806309)) (node (lf 3309861) (lf 1071984262045827152) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 1144052853481914492) (lf 11208532131) (lf 11208532131)) (node (lf 68723570745373) (lf 98415686582284) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608413863) (lf 7305649320498383061004) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716705222821) (lf 1035937875927810076) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171377) (lf 1112497970349654048) (lf 106115557171377) (lf 106115557171377)) (node (lf 8657952849) (lf 8560081961807954444302) (lf 8657952849) (lf 8657952849))) (node (node (lf 2080579607) (lf 1144021519816441908) (lf 2080579607) (lf 2080579607)) (node (lf 12819226767) (lf 8265006130714777223212) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 1153030368271532102) (lf 6375989263) (lf 6375989263)) (node (lf 17114833147) (lf 6493992592248802672672) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022454287) (lf 1134993977180651550) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564851) (lf 1144037464077221984) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 7305649318299359805448) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358772929) (lf 8781496952580097933360) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 8412426952121298173980) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472877) (lf 1112477078420455438) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258153) (lf 8560136003903971360780) (lf 7047258153) (lf 7047258153))) (node (node (lf 81605370723245044522893318) (lf 107212853870620) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12550791341) (lf 9298275991627431346204) (lf 12550791341) (lf 12550791341)) (node (lf 1630403) (lf 135800692539428) (lf 1630403) (lf 1630403)) (node (lf 2007219) (lf 1071934784022380558) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 14228717763) (lf 10805780631) (lf 10805780631)) (node (lf 11215908654132681343016) (lf 9150593961442522431532) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16376307922) (lf 1112519965414375528) (lf 16376307922) (lf 16376307922)) (node (lf 17249050813) (lf 846764696245076000) (lf 17249050813) (lf 17249050813))) (node (node (lf 87421577519247) (lf 1116987275252531244) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362543129) (lf 9372063005305799114848) (lf 4362543129) (lf 4362543129)) (node (lf 8657838175) (lf 8560136001704948105224) (lf 8657838175) (lf 8657838175)) (node (lf 3383707) (lf 9445804919216218685488) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 8486276978811053899804) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341807) (lf 1071934784022142990) (lf 4228341807) (lf 4228341807)) (node (lf 1117020816129196200) (lf 9445777877827245113356) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97316510998665) (lf 139651064135806) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686285) (lf 900825489865179176) (lf 11879686285) (lf 11879686285)) (node (lf 7896134315035445444742) (lf 1112516663121346608) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389566517) (lf 6936714446720102334490) (lf 8389566517) (lf 8389566517))) (node (node (lf 102814874558611) (lf 1117015865977405536) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466419) (lf 116561655791668) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 9445363544462503018504) (lf 8120885273) (lf 8120885273)) (node (lf 140203773386943) (lf 9445732852826087604256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528793629) (lf 1008908580776837178) (lf 53328528793629) (lf 53328528793629)) (node (lf 11585104751533025091634) (lf 720650710592782344) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345490593) (lf 5682236762817187397644) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522835) (lf 1044943972181082182) (lf 3522835) (lf 3522835)))) (node (node (node (lf 110510650499205) (lf 3408231) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 9371756723147742019612) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260913) (lf 84670381948954) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449927727) (lf 720654011073822734) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147957907) (lf 1035935127954047016) (lf 12147957907) (lf 12147957907)) (node (lf 12684992653) (lf 8486529186987256873000) (lf 12684992653) (lf 12684992653)) (node (lf 1679555) (lf 1044938475629772860) (lf 1679555) (lf 1679555)) (node (lf 2089207) (lf 8560136011600552755226) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477261) (lf 783712106733486108) (lf 33537319477261) (lf 33537319477261)) (node (lf 134702859460773) (lf 9150593972437638709312) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510305309) (lf 7305604282303086018568) (lf 6510305309) (lf 6510305309)) (node (lf 70927023611969) (lf 8191246171619522560036) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88521223381137) (lf 139651399680126) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311931) (lf 1071955126732570632) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241507) (lf 693631313797922828) (lf 15638241507) (lf 15638241507)) (node (lf 3457321) (lf 9445804944504986124382) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 90119) (lf 90119)) (node (lf 106113677861009) (lf 139652204986494) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570860077) (lf 1112473779751305228) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 6051252709085342334988) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 8264979100320919928860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96718788228421268288241712) (lf 1071941381091909658) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826438324271) (lf 6493992582353198022670) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295474329) (lf 109964250415148) (lf 14295474329) (lf 14295474329)) (node (lf 11879702695) (lf 900815594528817196) (lf 11879702695) (lf 11879702695)) (node (lf 119860593524930) (lf 1153057306910392380) (lf 119860593524930) (lf 119860593524930)) (node (lf 141303956185273) (lf 8560181047596826542106) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223397517) (lf 116558702706716) (lf 88521223397517) (lf 88521223397517)) (node (lf 516153) (lf 9372081002112122585152) (lf 516153) (lf 516153)) (node (lf 191323345469468) (lf 9445426594857286320136) (lf 191323345469468) (lf 191323345469468)) (node (lf 8658067521) (lf 1044925280483409956) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 963880281621315608) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 1044933529236733964) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076843046387410583718) (lf 9445471633052583362572) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447385737) (lf 1026937273742819356) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728417) (lf 1112511164489383968) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047094321) (lf 8191201123528620867598) (lf 7047094321) (lf 7047094321))) (node (node (lf 14429659287) (lf 1116999922454822970) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 1026930677746794540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845519) (lf 127555362160720) (lf 16040845519) (lf 16040845519)) (node (lf 16846119099) (lf 8560027928508030550048) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915343) (lf 109962438246440) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023615) (lf 1008923978503028822) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 9445471630853560107016) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157564759124410592) (lf 8781541988576371720240) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 125905692598437) (lf 900812294920142876) (lf 125905692598437) (lf 125905692598437)) (node (lf 7084401006900703232156) (lf 846754799298174990) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608659625) (lf 8560181039900245147660) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 927828394321764486) (lf 107214464483380) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12483674284) (lf 9371720695450234617886) (lf 12483674284) (lf 12483674284)) (node (lf 21744091140) (lf 1071946878650048548) (lf 21744091140) (lf 21744091140)) (node (lf 2056403) (lf 9445804900524521013262) (lf 2056403) (lf 2056403))) (node (node (lf 12416393353) (lf 136352865214584) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783057) (lf 9372080991117006307372) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976631495) (lf 5239505895649074839560) (lf 122609976631495) (lf 122609976631495)) (node (lf 115457138711704186634747966) (lf 891800692518862880) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218043535) (lf 116559910666286) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526453) (lf 135799215906830) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 8560181037701221892104) (lf 70925010329681) (lf 70925010329681)) (node (lf 3178765) (lf 9445624781828193304636) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 900815593455075356) (lf 11342766243) (lf 11342766243)) (node (lf 12953575611) (lf 720660610760835098) (lf 12953575611) (lf 12953575611)) (node (lf 16980222125) (lf 6936669404126758780942) (lf 16980222125) (lf 16980222125))) (node (node (lf 792721505079378060) (lf 1116999920173121560) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12684992653) (lf 963880282695057448) (lf 12684992653) (lf 12684992653)) (node (lf 15570903238) (lf 891816092325429308) (lf 15570903238) (lf 15570903238)) (node (lf 16712114357) (lf 9445471640749164757018) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 1144039662764933220) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482931) (lf 8265006138411358617658) (lf 1482931) (lf 1482931)) (node (lf 778331) (lf 6936615357632695353352) (lf 778331) (lf 778331)) (node (lf 9408965512754617893054) (lf 7305703376888051138596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756950164884652056) (lf 1026926277821235264) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 138001528627387) (lf 1112485874110955528) (lf 138001528627387) (lf 138001528627387)) (node (lf 6913040483) (lf 7305550241306580729868) (lf 6913040483) (lf 6913040483)) (node (lf 3440927) (lf 9445732873716808532038) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424565) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 7084274890716363292816) (lf 1135030261064368224) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311925) (lf 806241099718197260) (lf 68723839311925) (lf 68723839311925)) (node (lf 61029808365639) (lf 720652911562194956) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7379454317793297612932) (lf 3539315) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 89464347826477860678565896) (lf 9371783744745506291740) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96718788228420168508112928) (lf 792721498770374688) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 139654017630382) (lf 8560027918612425900046) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14295670941) (lf 1116999921649516590) (lf 14295670941) (lf 14295670941)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 135802974240838) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521933496) (lf 1044919782925271066) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386186381) (lf 1134992877669023772) (lf 103914386186381) (lf 103914386186381)) (node (lf 516135) (lf 1008923977697722454) (lf 516135) (lf 516135)) (node (lf 53332690001951) (lf 7305631303900850290696) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 8781650068370359042084) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 963886878691082264) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 1112519959240359948) (lf 103916399665325) (lf 103916399665325)) (node (lf 7047274597) (lf 8191147079233580695564) (lf 7047274597) (lf 7047274597))) (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128105521160329) (lf 9371909845535072895004) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197630113) (lf 1071944679626792992) (lf 141300197630113) (lf 141300197630113)) (node (lf 1007733) (lf 891790796914212878) (lf 1007733) (lf 1007733))) (node (node (lf 14429708439) (lf 963877535526600768) (lf 14429708439) (lf 14429708439)) (node (lf 3288719405) (lf 1008922876307046444) (lf 3288719405) (lf 3288719405)) (node (lf 184724396580942) (lf 135805658841168) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566525) (lf 7305703374689027883040) (lf 8389566525) (lf 8389566525))) (node (node (lf 105014166282395) (lf 1116985076229275688) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653869361316282518) (lf 1135033564162654310) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194654) (lf 8191147077034557440008) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1157563659344150720) (lf 1071953475720052784) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 9150341751067296202780) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 78070694699022) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136904835899593) (lf 1044912086343876620) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79724190736521) (lf 14228676752) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538393350181) (lf 900814494748737576) (lf 33538393350181) (lf 33538393350181)) (node (lf 1468220762757849094) (lf 846773490995847216) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1728691) (lf 7305631313796454940698) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 123159530987616) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751733905) (lf 1117009267498352686) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108007568553951430) (lf 6493884492663606050824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358985951) (lf 9445624766435030515744) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8191210140627843104918) (lf 837768496401563700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526441) (lf 806221308240166920) (lf 12953526441) (lf 12953526441)) (node (lf 1056865) (lf 1044909887320621064) (lf 1056865) (lf 1056865)) (node (lf 3293453) (lf 1153024867290447932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972293469052934) (lf 3277151) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745419427) (lf 6862999529118679597084) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 806241100657721370) (lf 12819325103) (lf 12819325103)) (node (lf 16913105068) (lf 8559982882616152113166) (lf 16913105068) (lf 16913105068))) (node (node (lf 10109185075051814371347) (lf 109964250300446) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 97318390243469) (lf 1117002670025932840) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839325832) (lf 135802303152188) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443547861) (lf 8191147086930162090010) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 1144050657881211000) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 1144024268998164538) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 8559928836122088685576) (lf 6376087579) (lf 6376087579)) (node (lf 70927023841377) (lf 8781442902787499622436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88521357631633) (lf 14228717712) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819325083) (lf 891811141637423112) (lf 12819325083) (lf 12819325083)) (node (lf 15504007331) (lf 8781289767206029213708) (lf 15504007331) (lf 15504007331)) (node (lf 3277089) (lf 1044957166320730192) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 1117019161089736806) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33538661785629) (lf 891811141905858572) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608643271) (lf 9445453618654073847820) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 122891) (lf 3424633) (lf 122891) (lf 122891)) (node (lf 97318121824393) (lf 9298023790048298139676) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691323553) (lf 1112492472791433248) (lf 106115691323553) (lf 106115691323553)) (node (lf 8657952873) (lf 7305703364793423233038) (lf 8657952873) (lf 8657952873))) (node (node (lf 954862087250788484) (lf 116561320247348) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 131403519221903) (lf 8264979109117012951084) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731143) (lf 1071965570347876403) (lf 7449731143) (lf 7449731143)) (node (lf 8389615723) (lf 8781650062872800903194) (lf 8389615723) (lf 8389615723))) (node (node (lf 12684861581) (lf 963857191340261406) (lf 12684861581) (lf 12684861581)) (node (lf 1515687) (lf 1035951073020133472) (lf 1515687) (lf 1515687)) (node (lf 105784551419033653416149022) (lf 8781370829800298774536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002305) (lf 7305757426680649449520) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1122437) (lf 3260741) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044227608580) (lf 900806797361922076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557138589) (lf 1112473779885522958) (lf 106115557138589) (lf 106115557138589)) (node (lf 7047274537) (lf 7305757406889440149516) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593097067773902854) (lf 3473791) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8560118005452542083208) (lf 9371954881531346681884) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602264933595480224) (lf 891811143516471332) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056437) (lf 9445624756539425865742) (lf 2056437) (lf 2056437))) (node (node (lf 1677910025) (lf 1116999922857476160) (lf 1677910025) (lf 1677910025)) (node (lf 3288703017) (lf 1144030865128407084) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 1153057309192093790) (lf 14430134419) (lf 14430134419)) (node (lf 16980598973) (lf 8781442900588476366880) (lf 16980598973) (lf 16980598973))) (node (node (lf 105014166282383) (lf 864785696119324716) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825639449) (lf 8486511197877514797142) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 7305757404690416893960) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 9445732861622180626480) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 7084324429206577840156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 1112511163281424398) (lf 4362592303) (lf 4362592303)) (node (lf 1117020816129425608) (lf 8781650055176219508748) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97316511015049) (lf 126456924602470) (lf 97316511015049) (lf 97316511015049)) (node (lf 1351112876781576228) (lf 900818892795314216) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 127007083520135) (lf 96762392371248) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121131109) (lf 8781370839695903424538) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957989897410068490) (lf 1008923977362178134) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864788446912544912) (lf 9297996781644673400884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798001593970114710) (lf 8190984947447971807240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358756543) (lf 1153009474127659040) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1318945) (lf 1008905282241953844) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 1112467182413004808) (lf 16711622825) (lf 16711622825)) (node (lf 8657838113) (lf 9445732839631948070920) (lf 8657838113) (lf 8657838113)) (node (lf 3244303) (lf 9445777904215524180028) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110510650499207) (lf 3391845) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503515783) (lf 8412526031313100505116) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 1112492472388780058) (lf 17114325167) (lf 17114325167)) (node (lf 8523735147) (lf 6493974567954688507918) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403111059) (lf 109964250382376) (lf 10403111059) (lf 10403111059)) (node (lf 11879686285) (lf 1144030864859971624) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 1112511166368432188) (lf 876635) (lf 876635)) (node (lf 1040503) (lf 7305757414586021543962) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 711654512695427100) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685090997) (lf 1117002671636545600) (lf 12685090997) (lf 12685090997)) (node (lf 14698569883) (lf 6051225685288554807304) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808577) (lf 8560136017098110894116) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677910161) (lf 126457260146790) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738222026805) (lf 1044933528968298504) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 6493947545257412608012) (lf 7047258149) (lf 7047258149)) (node (lf 3375401) (lf 1153049056546455632) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 7084252369413516525592) (lf 1351843) (lf 1351843)) (node (lf 95507501207548606221221916) (lf 76973800554508) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 131407143526599) (lf 738667310071709708) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988890263601156) (lf 3187075) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318121808009) (lf 1117002669220626460) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171361) (lf 87966299349024) (lf 106115557171361) (lf 106115557171361)) (node (lf 8657952817) (lf 8781442890692871716878) (lf 8657952817) (lf 8657952817))) (node (node (lf 2080563219) (lf 109964250529850) (lf 2080563219) (lf 2080563219)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 7449731087) (lf 1153057307581481030) (lf 7449731087) (lf 7449731087)) (node (lf 16980599003) (lf 6936714450018637217824) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165851) (lf 1144001176435408926) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466535) (lf 1035953272043389028) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 738665111048454152) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224751841) (lf 9445579739234849751088) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 9150296715071022415900) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472861) (lf 738668407637180430) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500738601) (lf 8781496932788888633356) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96216999387271) (lf 107212988088350) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550774947) (lf 9372062967922403770396) (lf 12550774947) (lf 12550774947)) (node (lf 1728707) (lf 999897534573559844) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 1152999578523009038) (lf 2056439) (lf 2056439))) (node (node (lf 10268893321) (lf 117661167542358) (lf 10268893321) (lf 10268893321)) (node (lf 97318524526761) (lf 9298167914032467279916) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 1153049056546455603) (lf 1761367) (lf 1761367)) (node (lf 16980549821) (lf 8191201133424225517600) (lf 16980549821) (lf 16980549821))) (node (node (lf 122606218076311) (lf 1135001673762045996) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120705081) (lf 9372081019704308629600) (lf 8120705081) (lf 8120705081)) (node (lf 6510338081) (lf 8781496930589865377800) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 891816085681651772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 4228341791) (lf 1112519959374577678) (lf 4228341791) (lf 4228341791)) (node (lf 1117020815994978472) (lf 9445804899425009385484) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 97317584773261) (lf 878294296514854936) (lf 97317584773261) (lf 97317584773261)) (node (lf 1450157) (lf 8265006128515753967656) (lf 1450157) (lf 1450157)) (node (lf 8486430125394151096454) (lf 1071953475719815216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564533) (lf 7305649328194964455450) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073885339) (lf 1135030264486920288) (lf 120409073885339) (lf 120409073885339)) (node (lf 434227) (lf 1035937877538422836) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 5682236760618164142088) (lf 8120967193) (lf 8120967193)) (node (lf 9445881521099734106334) (lf 8781695102167609573408) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342749209) (lf 1116994971833925690) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124558541550665754) (lf 738665109102297096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712606) (lf 5903597691702104670220) (lf 17181712606) (lf 17181712606)) (node (lf 3162395) (lf 1071965570347958342) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325701) (lf 3424615) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786647049) (lf 7084387479601361141788) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738221944865) (lf 135800021450778) (lf 35738221944865) (lf 35738221944865)) (node (lf 8523735119) (lf 8191075022739054264334) (lf 8523735119) (lf 8523735119))) (node (node (lf 14295441555) (lf 1116999921246863400) (lf 14295441555) (lf 14295441555)) (node (lf 1433647) (lf 9150611973642008690728) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 1112516663926652988) (lf 1794253) (lf 1794253)) (node (lf 2023655) (lf 8781496940485470027802) (lf 2023655) (lf 2023655))) (node (node (lf 2214830093) (lf 810733704497758236) (lf 2214830093) (lf 2214830093)) (node (lf 16443220149) (lf 9298167925027583557696) (lf 16443220149) (lf 16443220149)) (node (lf 8389402653) (lf 693629114774667272) (lf 8389402653) (lf 8389402653)) (node (lf 8658067577) (lf 8560181053094384680996) (lf 8658067577) (lf 8658067577))) (node (node (lf 106113677893785) (lf 123159530569824) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504365) (lf 1153019920025387016) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425509) (lf 8191048000041778364428) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391789) (lf 9445804950002544263272) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 123705863905425) (lf 1008923973939626070) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723570860061) (lf 806232303625043980) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099005867797004452) (lf 6493974566855176880140) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 8412553052910864777244) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 96718788228421268288241696) (lf 1153006175592538138) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826438291503) (lf 7305649321597894688782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147957893) (lf 1116999921515298860) (lf 12147957893) (lf 12147957893)) (node (lf 12819243183) (lf 8264925065921484406828) (lf 12819243183) (lf 12819243183)) (node (lf 1679501) (lf 108857020432435) (lf 1679501) (lf 1679501)) (node (lf 1153058410315284712) (lf 8781541976481743814682) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914654638235) (lf 1008892088102420508) (lf 103914654638235) (lf 103914654638235)) (node (lf 466983) (lf 123159531028576) (lf 466983) (lf 466983)) (node (lf 191323345518620) (lf 6051252706886319079432) (lf 191323345518620) (lf 191323345518620)) (node (lf 70926889394241) (lf 1071946878650286116) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 1008916277895102488) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 1112516660705427468) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870068535266164902) (lf 6936768482219049484300) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907479523460) (lf 3441021) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716705222793) (lf 1117009266290393116) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115288670369) (lf 1044923081459916832) (lf 106115288670369) (lf 106115288670369)) (node (lf 8657707057) (lf 8560136005003482988558) (lf 8657707057) (lf 8657707057))) (node (node (lf 10671546515) (lf 1144021520219095098) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 1035937877001551916) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 135805256138832) (lf 14966972559) (lf 14966972559)) (node (lf 1144052860663316666) (lf 8781388857392947822624) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664369572614550798358) (lf 1008898685172187176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1368215) (lf 1117010369560117334) (lf 1368215) (lf 1368215)) (node (lf 140202699514015) (lf 6936768480020026228744) (lf 140202699514015) (lf 140202699514015)) (node (lf 1157564759124410560) (lf 9445624775231123537968) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 954855490448588828) (lf 99517145063557) (lf 99517145063557)) (node (lf 9298023808194401697964) (lf 846775145766289422) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835915977) (lf 8781541968785162420236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837190414786694) (lf 107214867136570) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12483657890) (lf 1135023664934125598) (lf 12483657890) (lf 12483657890)) (node (lf 21744091140) (lf 1071955128611618852) (lf 21744091140) (lf 21744091140)) (node (lf 2056371) (lf 6051252716781923729434) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 138551888470140) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766697) (lf 8265006131814288850990) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631447) (lf 5682227753418909384712) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634616894) (lf 8191246169420499304480) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122608365592719) (lf 963865987433283630) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622761) (lf 135800423866400) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 8781541966586139164680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 999902477678149692) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188963496369373188) (lf 3162463) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745435815) (lf 954858788983521308) (lf 11745435815) (lf 11745435815)) (node (lf 12953575599) (lf 738675004706947098) (lf 12953575599) (lf 12953575599)) (node (lf 16913301708) (lf 7305604285601620901902) (lf 16913301708) (lf 16913301708))) (node (node (lf 792721505079378056) (lf 1135014318682636312) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1548461) (lf 1008916278968844328) (lf 1548461) (lf 1548461)) (node (lf 13490503816) (lf 1112497972228702268) (lf 13490503816) (lf 13490503816)) (node (lf 16980549861) (lf 6936768489915630878746) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 1117019164512288870) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1532083) (lf 9298023806540972556346) (lf 1532083) (lf 1532083)) (node (lf 745555) (lf 7305550239107557474312) (lf 745555) (lf 745555)) (node (lf 2105473) (lf 792723699739787300) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207516225564) (lf 1116998270368809024) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12685107355) (lf 846751500763291656) (lf 12685107355) (lf 12685107355)) (node (lf 7181475939) (lf 639588118269378572) (lf 7181475939) (lf 7181475939)) (node (lf 3490079) (lf 8781695123058330501190) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 1106053) (lf 1106053)) (node (lf 8264866511433774596240) (lf 1144037460319125600) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221912093) (lf 1112485874379390988) (lf 35738221912093) (lf 35738221912093)) (node (lf 61029808136231) (lf 8191075021639542636556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 900825489059872796) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421873) (lf 806241101060374560) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407076245678) (lf 8781388847497343172622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 810733705035399300) (lf 1135014320159031342) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 131403519221927) (lf 9297969755648862617644) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747535) (lf 1112511167039520838) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315186360) (lf 1071941381092147226) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805813389) (lf 1144000076923781148) (lf 10805813389) (lf 10805813389)) (node (lf 93696104730989123072213014) (lf 1117010368754810966) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 720650712538939400) (lf 69825498701855) (lf 69825498701855)) (node (lf 8657838145) (lf 8781695104366632828964) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 106501) (lf 3178821) (lf 106501) (lf 106501)) (node (lf 88255274378863047984037892) (lf 1008922874964869144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 1153019920293822476) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 8560081960708442816524) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6789194545579406164104) (lf 8412724189696705167388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7121298999747529801888) (lf 1153009474127421472) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1007715) (lf 8191246159524894654478) (lf 1007715) (lf 1007715))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 14429642887) (lf 14429642887)) (node (lf 3288719401) (lf 1035944474071318572) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 140746078945331) (lf 14430150867) (lf 14430150867)) (node (lf 14020102025499227619388) (lf 792721500716531744) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 122606352326811) (lf 783720902826508332) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515577) (lf 1135043459767304312) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161129118) (lf 8560081958509419560968) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162371) (lf 1153018270220681264) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79187223900077411688054791) (lf 3211601) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229436549) (lf 9371702679952213475356) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 98415820800014) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835899561) (lf 1071933684510752780) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520417992845) (lf 117660831580246) (lf 88520417992845) (lf 88520417992845)) (node (lf 26941055082509) (lf 954857690277183528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468229558850871302) (lf 846775148047990832) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 9224480056518695862450) (lf 720660608143589402) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 136353670520952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084346957107568115856) (lf 9371954891426951331886) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1108007568553951382) (lf 6936606350433440595976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358985919) (lf 999887084515360800) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8191210140627843104910) (lf 864790094165835828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526425) (lf 630578722608611336) (lf 12953526425) (lf 12953526425)) (node (lf 794657) (lf 1071931485487497224) (lf 794657) (lf 794657)) (node (lf 3326221) (lf 8560289152679581302844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972293469052932) (lf 3318163) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15503515811) (lf 7084360458003596869660) (lf 15503515811) (lf 15503515811)) (node (lf 12819325087) (lf 792718204798894106) (lf 12819325087) (lf 12819325087)) (node (lf 138553767592108) (lf 8781343811501069385742) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 1237139) (lf 1116999920575774750) (lf 1237139) (lf 1237139)) (node (lf 11879686309) (lf 1144024267790204968) (lf 11879686309) (lf 11879686309)) (node (lf 15570903176) (lf 999902477677985843) (lf 15570903176) (lf 15570903176)) (node (lf 16443547829) (lf 8560081968405024210970) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 702645114417414168) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337380) (lf 1117009268303659066) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 8781289765007005958152) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841345) (lf 7305757420083579682852) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863954589) (lf 117661167124566) (lf 123705863954589) (lf 123705863954589)) (node (lf 16845856923) (lf 74772159815688) (lf 16845856923) (lf 16845856923)) (node (lf 1035953273856082082) (lf 9445372553860781031436) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3326241) (lf 1071978764487606352) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 1135043455203901560) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570810925) (lf 1112497969007476748) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777095) (lf 6493992581253686394892) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 128104984289447) (lf 116561655595036) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744817) (lf 891800691847618592) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449944145) (lf 792711605111881742) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087519223940) (lf 1008913530995081268) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11745419407) (lf 9297996777246626889772) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 1071965574978715718) (lf 5302181903) (lf 5302181903)) (node (lf 8389615675) (lf 9445777885523826507802) (lf 8389615675) (lf 8389615675))) (node (node (lf 846764701413228684) (lf 1008893187614048286) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515671) (lf 1117015866312949856) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664121374) (lf 9445453616455050592264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358969569) (lf 846773492338098224) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063587) (lf 7895918118056491204636) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472885) (lf 720654009127665678) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500754985) (lf 846753701128798220) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593105863866925062) (lf 3539327) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8560118009301034123400) (lf 9150611967044938924060) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933327044768) (lf 90165322604580) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2007267) (lf 999877188910710798) (lf 2007267) (lf 2007267))) (node (node (lf 2214797321) (lf 1135014321366990912) (lf 2214797321) (lf 2214797321)) (node (lf 4362477613) (lf 8265105209906579554348) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 1071984262045827123) (lf 14698569875) (lf 14698569875)) (node (lf 17249050869) (lf 9445525687243228184608) (lf 17249050869) (lf 17249050869))) (node (node (lf 122606352326799) (lf 109962706681900) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639541) (lf 9371954913417183887446) (lf 8120639541) (lf 8120639541)) (node (lf 794719) (lf 846751502105542664) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 8781695110963702595632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 900814493943431196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 1044913185855266830) (lf 4362592287) (lf 4362592287)) (node (lf 1117020816129425576) (lf 9445732841830971326476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 97317584773263) (lf 136352529252472) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686309) (lf 900822191330246696) (lf 11879686309) (lf 11879686309)) (node (lf 127008023044231) (lf 135801497845808) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121131061) (lf 9445453626350655242266) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008792731) (lf 1135024766928781398) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912512144) (lf 8265006135112823734324) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8120967255) (lf 8559919828922833928200) (lf 8120967255) (lf 8120967255)) (node (lf 140204578824415) (lf 8560289137286418513952) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 18144022470681) (lf 1135006071808557108) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622809) (lf 806229004821676040) (lf 16711622809) (lf 16711622809)) (node (lf 8657838161) (lf 9445777875628221857800) (lf 8657838161) (lf 8657838161)) (node (lf 3260687) (lf 9445804925813288452156) (lf 3260687) (lf 3260687)))) (node (node (node (lf 92919001325703) (lf 3457381) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 9150395794262824747036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 84667764465690) (lf 17114325151) (lf 17114325151)) (node (lf 7449960495) (lf 6936696425724523053070) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 963877533915988008) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 9298167911833444024360) (lf 12684992677) (lf 12684992677)) (node (lf 1486246157188972554) (lf 1044938474622779443) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 974951) (lf 846761397710192666) (lf 974951) (lf 974951))) (node (node (lf 1946378253) (lf 756690508969213980) (lf 1946378253) (lf 1946378253)) (node (lf 12416622757) (lf 1135017070146060352) (lf 12416622757) (lf 12416622757)) (node (lf 16846119067) (lf 6493947543058389352456) (lf 16846119067) (lf 16846119067)) (node (lf 8658083937) (lf 9445579732637779984420) (lf 8658083937) (lf 8658083937))) (node (node (lf 123705863954577) (lf 136352864796792) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738222026797) (lf 1112516660436992008) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 6936669403027247153164) (lf 7852564517) (lf 7852564517)) (node (lf 3408169) (lf 1153052355081388112) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 8264843990133075312664) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899919622172) (lf 135799081926668) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 131407143297191) (lf 8191093036038052151308) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258698) (lf 3219847) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128104984289445) (lf 1135017067730141212) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728441) (lf 98417028759584) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449747505) (lf 9445525677347623534606) (lf 7449747505) (lf 7449747505))) (node (node (lf 10268893331) (lf 116561320296506) (lf 10268893331) (lf 10268893331)) (node (lf 16040452239) (lf 9298023798844391161900) (lf 16040452239) (lf 16040452239)) (node (lf 14966972615) (lf 122052099571763) (lf 14966972615) (lf 14966972615)) (node (lf 16980598971) (lf 7305649331493499338784) (lf 16980598971) (lf 16980598971))) (node (node (lf 34636831121423) (lf 774711504548495400) (lf 34636831121423) (lf 34636831121423)) (node (lf 1466519) (lf 1117018065336205412) (lf 1466519) (lf 1466519)) (node (lf 140202833862815) (lf 8191093033839028895752) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224751809) (lf 891809488611885104) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 9371657643955939688476) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971885) (lf 806234502782550030) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121032745) (lf 9445579719443640451084) (lf 8121032745) (lf 8121032745))) (node (node (lf 96217938927759) (lf 107213659177000) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550791331) (lf 7895981169550786134046) (lf 12550791331) (lf 12550791331)) (node (lf 1859779) (lf 1044925280483172388) (lf 1859779) (lf 1859779)) (node (lf 2023651) (lf 8781650056275731136526) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929289) (lf 123158725681248) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 9371954890327439704108) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151175) (lf 1153049059969204328) (lf 5839151175) (lf 5839151175)) (node (lf 1153060609606975676) (lf 8560136014899087638560) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 105014032031887) (lf 1144008873016803372) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825541145) (lf 9150621013826612281444) (lf 3825541145) (lf 3825541145)) (node (lf 6510338129) (lf 9445579717244617195528) (lf 6510338129) (lf 6510338129)) (node (lf 3211529) (lf 8191246184813662093372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3195229) (lf 13355901063) (lf 13355901063)) (node (lf 3154452519) (lf 9297933718055750565916) (lf 3154452519) (lf 3154452519)) (node (lf 8523341883) (lf 1153019920428040206) (lf 8523341883) (lf 8523341883)) (node (lf 16980418765) (lf 5903651735997144842254) (lf 16980418765) (lf 16980418765))) (node (node (lf 97317584773257) (lf 878307490654584856) (lf 97317584773257) (lf 97317584773257)) (node (lf 12684992677) (lf 9150449844055423057960) (lf 12684992677) (lf 12684992677)) (node (lf 8486466154191170060422) (lf 1112519961656279088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980582645) (lf 738675006653104154) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008776339) (lf 1144037459110920203) (lf 102815008776339) (lf 102815008776339)) (node (lf 483379) (lf 1144024268595511348) (lf 483379) (lf 483379)) (node (lf 189124053827670) (lf 5903597689503081414664) (lf 189124053827670) (lf 189124053827670)) (node (lf 9445881521099734106302) (lf 9445777888822361391136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53328528793625) (lf 1135009370343440442) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751532957909018) (lf 806234502379896840) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101313184) (lf 6051171644292049518604) (lf 15101313184) (lf 15101313184)) (node (lf 3195163) (lf 1153030364848586822) (lf 3195163) (lf 3195163)))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128485) (lf 900822190524940316) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862567473) (lf 1112511164086730778) (lf 70922862567473) (lf 70922862567473)) (node (lf 8523735087) (lf 8560009904213916385294) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147990675) (lf 1135014319756378152) (lf 12147990675) (lf 12147990675)) (node (lf 61026184060943) (lf 9150620980841263448104) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695939) (lf 1071960072789655603) (lf 1695939) (lf 1695939)) (node (lf 2023639) (lf 9445579727140221845530) (lf 2023639) (lf 2023639))) (node (node (lf 4093911069) (lf 837755302262030364) (lf 4093911069) (lf 4093911069)) (node (lf 16443154597) (lf 9371954901322555981888) (lf 16443154597) (lf 16443154597)) (node (lf 191323345518682) (lf 8191047997842755108872) (lf 191323345518682) (lf 191323345518682)) (node (lf 70926889590881) (lf 8781541981979301953572) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677893777) (lf 125358553825380) (lf 106113677893777) (lf 106113677893777)) (node (lf 33539064504349) (lf 1153057303420731400) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789605) (lf 8559982881516640485388) (lf 15369789605) (lf 15369789605)) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p37600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38240b98df6a33705f40bb8ecaa3330a0c03651978f7e1f1e44f87c6a02f0d9c80b486390c621fc41a519582ca005c0624b03830205e46fe4b018e421d823eec0270fb92bde5808af70ee62c0a8c9c31b07594646028918f806a021a8c6c75306461a428c0c469230207421f8c36708de0fc28c4c17f2311462e18f9014a31306040bc8df0a30f27ac4f1877313cd4616278872b0baa160a8c1c36707e146061cb84ae8aa31bfc2a8517f826e019a8bec17722463bda8bdc2e122f30874163487d912e21f28bbc37704a145d629786cea2e70a0c81a5171807206240788116a2df006412a4873803209423f3c8730fcd45b62e7858083cb04dc0f2516b8b0245a6897884e80df0704891406d80de00040365075824241d28b3c7cb0fda07aa8b2c8310fd5458e02880cd018d458618f86908fdf208c3f750c58dfe43128afc1b70e71457623e81e6a2b744341d687050f59456612b83770759455e8aa8fdd0a323f628aac50f0a1a3f8a8a9c5710a0945462b981668e73176c39c514f8ea21a42899c03b2265453625f86cea2970074087514985c242128a3c21d0581451610e8250a27b061489e80a8a2870f3c25751418b76160a89fc145075944f627e8164a27705040445139802205a289bc57302d5207e43f881e8f9f208c3e751358032031a899c2e1015d44c63a586908fdb21fc3f6512f913e217a896d04b0b0544ae02880e8a2530c7c842512780a20334062512580a2034c062512381e215cc0b25121804e027288fc4fd09f21bfc37d85a8a23b0874011511b8c2e1a3a88cc2a101191f7604d87c50f8e227444f87dd0f7e053c0038068a22f035c88ac315018d44160db9104a227009c03447e190fe1f82888c21d05911ce63a885ae8e671ccc39c86cea21f087412a510d893212ac1d6510b89f644261b583690045441e13e822ca20b0c7c0655103863e031a403c86f100d440642a886521ff14b42788580a1fb172c2e685b71fe143ee28380ae89bf12ec80c83ad09ba137c132851f004614d42a750f9855a051404650f7836206d41d650f584c23ffa2d8c3d3029116b62d885010b5943ce094854e90271bec23888128ec31bec3b050f187aa0ada877c7130dea1dac33f87448fa31f4444e87bca1db05dc70350eb805e43a629690e789864396418884ea1c700bc870c09d21bf14b486ec7cf10462152857c46b0961419e37c90668f83223c3e048ada15e22b2819c6f92065425684a8370a1b70f5c81943dd86be05341ee50d986be0f7286bc82521ab22bc45650d38df20f5438450d18ada06940a750cf874612da866c1ff09694306860809ca1971f4c418c89f1061432680d87c4a18f00bc861809aa0cf194c83350c58a5e1542861c4c321831f3c4118838a17f20fc44787d4a17b219c44e884c905720ac41688aa901b225c4064819915e206285dc1771ae542e61358624a16f17ec36750b5839e0dc2849c6f907aa424a859c6f90c9e1c22835c4750d1d40a6142838f20521fd2408c1a7071e41ac3f247b78f6e20421b8c35d06e142c637d871b0eb942be4578890a15b429c14547fb910e1fea855c829112b225c44a50a98dce1cfa853c7fb110e22620e7c80b1125072e0e583a3039d429644f87eaa1471bac39f50a18dd61c6c39f509f8f6e20aa84ec46b096d426e37c86e1212e0e5438450998df21b941e58708a12f17a43125095904e202e452880a90271c8c3b047bb8f76204c1c747f9912e1fe243cc8af10f1424e36f8708910b221c44250918d8e0eb2847c71b0d9d42360bb8d7ca1170d9c37d87230d9d0e061b28380a1131c5c1edc35f07b5421e38d875ea10b087416150838dfe0494297854ea1031be43708a30a0bb1be48404ae18df2417225cc6fd04de17b431144b589720e4c25a4adf95c22b743b98adea1030f54371870ca0ff06bc83ec0f102c941ee1e982b6a0f3063c83bc039015141d61e781f3029141ce2548497075941c617c8507007602aa419c88f106541be1e682b720db0e84258470f87a21c3a42bc831113e215a181c303071e1ffc835c8971029137625d84dca0d31be4833c3d50e1d417e82f83a30ec5419635a86c50a75418e17680aa9003221c400506187a604940a4505f8df6153c362875c857309ac31342b385660e5415c4a3187aa1c32517ca2f146141761eb870c945f28bc516c5571459416e13985e90c4541663708706a0af04b42d284770a9e1b143b05055818a031c0458089025a11cc1e99018a0a70c2c3475051813a1ece3e487b310661312827c3c5096541363e5904b90fe218a824c029050201a2823c2230d9d4116174866aa08720dc3f9c86f0fe541062b786cea07f0f8c0d68162a07b013481dc2ff016d40e62b985048fe300b43f8809d8126027281bc03104fa40d60238068a0671b7c38540b7812a02da818c03104fe17d4117502f8612031a816c2ab011540ae1e784b69077227441d5029915e204a813c29d0115409602680b6a0470a9404550218c162c9a80fc89d0fa1407609f83aca03722743ee47f1845e1f2444787f0a0331bf413583aca02f11c439183f0a02b14a406550138472092c0115011879e08140a4500f8df61a24806c2730c512bfe316863b15fd402e1358622a01318b42f285f8a00f04942a7500585520a5c1d6500380be1382800c3b107ea12127ffc5e50c21) (ReplayFast.packedGroup 6 0xba405552918a52449a947c2dd05560d4a946c4cf099a18242a08fc70a4a1a3a945ce09010d4a2639b86cea50f0bbc8ab5285808201a2941c7290ccd4a063d687ab0e361d9293fc0c703da032a93ec4710e461d9285bc601216d49ee93784c4a4f317a431148158bf2219c40a52778f221cfa93ac4f90cd549ce0628059075949c6297854e82a7063c0a952198a3a4862937c5f10cd549b6141926b80d249a68ed84c282a7497471b40eb81d6054a8e0c56b02a5455e01b80df053a0d4c8e08359061e40748ab52678aca160280ec147203949962a58130a44f159491352638f9e026a930c4c324bf20ec417525d82da225a92dc5f50989496601791b524af08a426252558be21312929c51d0c16491a928c2fd23c9493e2369182a49b1654436884082bb05742ba8577208e0b1a909c4ad0bb60d541ac83071c1204fc0d99212a49720f43e3809aa4931ba439f5247809a36dc1409113099e491641d87bca48700ac41984c2a48300e408b523f80760bb4053523d854a021a91dc72507e148e61d69237824e04ac0115235a03e02d2919c7e10fae02d2918c56b0aca3bdc0d78fc6a45f16dc2bf522d81b241e2915c61709b140e62929038a4530bf405b52278b6e1602912c0570045488e014827d00d148868ed84c4a43f15ac2b28ef7108a3f1a90ed1bb010d486e16d80a6a433010481d52178bba083a2fec21f0bf9485606f84ad0419484e25680df0429484631d8068a41f15ac77b920d830641f2905c6c50aa1482618383aca40f1a3c30484cea40b140418480c8a407086c011520185fa477a45bc56b02a1207640e88b6a3ff0864117505f8306417a8fec01305851ce62b98738a3f712b47e651f98ea21ea28fbc13f1c11477601e91dca3eb15ac3da51f38c16133a8f7c03723dd47c613c8068a3df0a7404351c9892a47228f6cdb723d7009c04d51e98ea21a2a8c7c141231d479e01784c2a3af46141558357011e0bf427180bb009a3ef288dc5212235463618283aca30b36dc8b0c0410169457e06f820d22af472404341438276050c1d646138a42136a2fec5fd0c2617ba8aac0d7062a14a406450f98082019a87ac041016d4346291805d2205431e291805d0195417e0788110a0ab0134814c5410999400617f9024910f0694443800701693ffe30b84dc9c130a5415383ac945b013426648af8a46017406248a5a03e02da451c0570976475a44fc027205122760289054912f024c863488f8a524632446c17f2309222e01a90f88e73149439c48898a52457a443c09721a11bde37b90f490ff1bec82f48778aba28b2381c6f71ffd184637b861087bf0d7c1ef46f38de61c0a3a3c6f50e8d1d2637a87488e8b1bd43a24155812e05520a9c09702a5054604b8150829f025c0a740b9812a02e21b7c35d06dd02ce04a80b28177025405d40b5812a02d243ac4532001026e049809a813f024c04f40a181260282416c82d22ad21be2949160908b149c704482d8a164552076c82d01d92076416881c9047225c422438f912e0e3a006c82300191f8e41187e28fb3208c3ec47b9913e1ee2433c88710ed216e45288a290b3229443a481b914a206a3fec8a50ff9013e457804e904321bc410484b90fe216a3d8c88f0f6121264478858907f223c41f47b5913a1ed23d7c89d0f5d211e44e88668d632234358484591121ac240ac88b0d6113de42584f68fb7212427b47b9908e13da3dac84509ed0e3e40a838e81db1f6c076404f8f72013a006c7b500191ec63d8800c8f5f1ebc00650258a2e025481250db8df2436a877c46321dd42e637e90b8a1e714d487950878df6421a859c3d52165426e320909aa12f1bf484b50578df6415a82cc6f920b11c3e37c870e94631be4518505b8dfa416a15cc6fd0571138625d84e089b312ec26c50038976400a3aec6fb0eb91d9637d87648ebf1bec3af4539897a14e2386c6f90e191c2637c87088e0f1be438347638df61d8a385c6f90e15189637e8624a01b1bf480646298dfa18a2310c6fd0c41402e37e900a8c471bf431146278dfa189a26dc4bb09b517be25f85eea00f1bfc803454d8dfe15322aac6ff0aa9153e37f854e8aa71bfc2a951af8a5246ba8f2c2e3210942063279080a3c7035c8f0c05d0a4640ba436c87f10d909de30f8276857b007415e8168a3bf0b5c84251dd875a050c1bb810ea3b720c43df51d98a4214128ebc037223947562f58022a397035c0a09191054e0a5487b91cb0419474e18683aca3a30b5c1849084a39f14a48e6c3150d1d44562949114a39743dc06b849506820eb402c80c2a393129c8dd51c7807a09528e2c71f058d470e04a87bf0fa6019c05a81330332083a8ddc0532375470624a831306ad46fe3048658a37b0b6c05651bb80aa0eb2814d11300ce0efc81447ff871e205444b87ff060146e601980a88f87208c3e140918556023e047800f012146de18582c2a36b011c88951b3826e173c0f551b1808e45fa12dc2a30759094e12d801304a546be02d8321018d46b61e283cf021d46ae0dd83aca35300bc82851a78b8645728abd1570a2614547f751a5855a0eb240bc38f105a205a8d1c85f0b051f7e44f87dea3430b84894519f82f205fc76750a5803a045242fd0a510bd467632e865b0bd218a28cdc5f10c12139c32c5195806e0a9412d4e098ae607048ca4df7a336)) (q (ReplayFast.packedGroup 6 0x3ef47b882cf013a1f244198035011a005c088810f0de2131c1c085f1079619727e5c6e525a93ef601b860324a2023400c8057005e09547de82cb19db483c812409181be0242675d17d028245f47e58ea301a601447e3815319d633b48af91d7055a0a6432890f7224a030c106820f09f24ba28ebd17d1f963a8c0699190a39700dc91e515fa2fa3f2c8e58ea29f9738dc8be8fc71f963e5c0a0915e9f97138c7de804d0a2e00bc8eb8f71059e02743e2901f1076409417e82ff251a3f2a8ebc02f09c63ef401b860324a20a9481287d30f8e0274165910ea2bf3f1c8be84e31f7a145c71b802f02a633ac67680df055647bc01a8087002e043c08886f109860e044178393094e407c8af819923ad47be15580370c0647bc177916e9f8f45f40a08fc69f93150492a4fc7a2fa3f2406980511f8e4be601a80889f9345f40a08fc8a5df0c141614fc99c6e3a8c7e38fc922fa054c9778f97006a43047b8925125ee3ef425d8057011a4be477b92fd82ee225a97dc51b034a02e297cc0f1021e08dc01152f7a04a4bd691887d2a5df3f1c8be815301be023c14e803525de022400b92f3821e1bc408852f18e3e0fc2977c0df011e022415380170702043a973c1b70a4e449290fc0d30a5246bc87b91249f8f45f49738f971f8e3f2490f92ed81a60144975c52922054ba623384b10f42199a973d17d1f8e472e0a98ceb19da472a972c529222d495628a860b09953f1e7e4917d1c6e3a8c7e38f9721823dc492892310fa640947de889702ee3bdc07888a2a46300bc8c250c1805e0b3c860520f8fa647ee3e3809ca183430492d4fc79c6e00bc7e4917d02a6037c92a8f710bea131441a904b09ca12ec02b82dd006a050404382a71f8e47ec90781771dee03c4917c10f02221bc41c0520fa45e160427e9231241d47ee0a985b50b9a47ec10b522f8cda141439485630b093f1e27c851f0cda3f1c3948565245d49568be80df1d4633ac67682ef250e0a747e592551f7a015c971c14123dd495628e917d006e38dc017804d0c16133c10e883d04aa20c492a52e1a36e4b7e1118606a5bb133c17e92db8c121a3a961c141010d4abe41f8860a43f1a647e5517d9c6e36dc8be921f1f2e4abc7de92c302323dc2961c05d09764b0a957d21f1f2e009c0a9804725463dc401e8897098605dc41c8ef70f8606ac078806702ca04cc2ba810f02220dfc29d521f804e487a94fc31f0591491e3dc8868a3db425c347517da55e38dc75191ed1f7a491c94f8f9701c645f296cc05f23b945f66db802702a6260c8be92d78fa6461641884c2a2fb05dc77b8db70082054c90c91851f9645f429086171f8e1a3c28d9228a56b15dc1f78168a53f36dc8f68fbd0082009c0a98ceb19da4ad47b892d71f964a7c3e987d50f8e20c43e09121098a08a403452d78a42185c26e868f002e003c030805f0626050c1d69005021e0f2c32d529f8082009c0a9851d016a02dc0cc82fd05ba0b1494f84fd20fa4b6294fc66b0cda17c4300871f098a1cfc41c84ad0f8647c41a852479c6e3a8c6db8041004e3f24923926d1f2d491e7e48db71d46010471b924725663dc2929c2dd0cd5491e6db8041004e054c01e8897098605dc41788391dee407c3e180f1230a059403384fd0aea04cc95281110c0a14ea8f6cdb7248e3dc48f692a31f2d47b69238f7123da0b746db929f204a0bf41628517008202d40cc815324a613e427e92d720fa3f2c96ccef7202e05dc33f8aa0a4a7009c336866b0e3e17c4300873f098a12b441c83510f8609e48da52479b6e009c26192cb105d47b628b8db700823f2496c8f710502494c92391b51f9618243df87bd0f8e407c8f69025016a05dc17e81991dee4834280868ea5b336dc7e4851700824b2401387d30faa20c43e0883f098a46d431884cea5af145c6db8041204a02d417e81990d1e41f43048ef7099e05dc41e87c723d94a7628d929ca5ab0f2c38552d381e614e2968c04125654b3e00e8254a59b494405b52a1a54246d2965d01f2593494481252c7899e4b1685f9024a55f38dc6db84e709764abc02e91e31f2e04647b892c3912e05dc77b803d01e2447208cc027059e430c89041138232004408952c185c60952957ce3709de36dc01381531d46010444b84c302ee20bc41a88391dee407c82587c30f9e01a404e82cb230a45f483e8fc709fa158c28d85b721ea15fc19487291f2e19bc30085fb0c864abc284851d20a63f2a957cdb7008243d405a82fd03324abc16252b58c064ad295fd121232e444a95ec2fd25770b7416152b98c064a9295bc2cb01394ad66db8027254a13f444b84c302ee20bc77b901f241a46160cc81af230a146c7e352b3804e0a0492d91db22254ac60d580caa55f33ac67691ed02ee3bdc90683ef255b15d436752ab85de443a953c0d722aa0c548d781b5036243dc80284a706ad4a6e18f91e490f721ec42c85f8a43f035c90f87c5105e13142f8929b09f213f495380a102ee3bdc954c1ab24194a9e1659135861244d4161529b81ae4a6c90f87c5014205dc77b920583564814906521f81ae406c0a9921f05ba0c2416282c307b20064061819903563bdc0bb8150a54b0bbc33552a3859e40dc950d19722414a7e3e987d50f8e20c43e09259a4b2448294ec1a501694a6e165866aa5330b8c33552978a0e48b294ac0d92527) (q (ReplayFast.packedGroup 6 0x28942ae8b8ea81b144405c540b809a145c05d532989fa199a455c6d726511ede3db88aaa8132254441540790322282a02c63f0c6a2e82a01c02f1f79500628093ff8dfa1bec34553fd80524a129fdc4fd015e004c163526d80be1372865c03d021d2ea6077810e974f00ac9364ba5a1964092517d01f204921de5178877174e15645d4487790ee156c5d253f9807a044c088836526a14fde8dd808ca7974f2c31d863f173d4f2e576863915d14f262a08e2ca247061c9e7488991123e1288bc1990b5543ae0bb856b029d3e468268580911343ac288850d1d1a3e2c88b806f1dc23e440b988891e49445e0b68f918a0e225c71048898a163df42888e8d00ba143c7c7850d1f1613f427c8889222e3e443538f6aa1d743ac7c5912302da4fb442787c727864f22875d3ed0b96159442787c72796141c71093c521d63b829e5d12f0b011ee62b2850d0f71448e9f6884f225e4f2c79291231dc24fce2b5817322d9448e9e58f2527da213480f806f1d1a4fcc89153cba7da213480f85cb279606640db8e8d27eb02d49f9c00121d14fc602684cea7df16fc29653ed8b9614b29e8c7c7203e4f4404d53eb82ee3b82896c02f271113de89684f6a7d3412c2c3531b80664c6a9f3c7430b2d4f96423882ea7c70f4c15a53e1a03a4a2a9efc4010b094f7617482c6a7b714a489253d990c616129ebc4c310c616029eac141006a125425084a7245e46ec077928a913f009c02090f5016a444c033846102360ca412f889ea24702d4946819922463e2a9e9c14506ea043a875c0f102da13f40b490eb1e4a05ec1f38f74a1d705b427e907d035e06ac7c58e8d0a363e142df90eaa517037c94553d1800202d29e7c4fd07ce05a49e6c01d058d4f2e27e93cb241a3b829e5d3cb109e14b47c253cb8f8e4f149e4c5071c414f1e02384cca1d3172c87453c582ee4f0e017809aa783022404581211c114efe07883e702d14c6e283931aa2c714a48b153bd8d6a1c2a9ddc2730c454ee6011910904da0eb238ec71d0a094ede2318744a76b003c00c8258a7670c8c0da80c89fff138c02b8ffea7631eac3d486df14614ebe38c90d8a75b11948c153ab80ba148c06353a98e261d129d3c6eb0e3e460c1c9846d23ca0e029d2c457090d4e8e0ab83f0a74342f42c9539f8e361d828a0c56522814e7606e80ac85db0bb4057536982fa4da49b7539b8e5219b2831c03b20c54e663fd880ea64b4c9483e5395850a4e542fc5397a0124e5642c87f6a7274dcc29653918ae64e3e0c4907ca71b4e2c86e936ea717009c9c4c17d01354e1e9b2852ca46b48d43de5385830641fa9c1c6f90cad1ec63d887c8a703149c0db80c4a6fb1f1c9be937f909e14b29bec0470f8a1f2441d87c1099a1564033537b895a0d629bcd23510994dde2e99375833614449b8852ca6e71f6442a5371909a407c8b0536f8ba614b29b2c7c310a94d7e9af84cea3f7142c01391fb26c94db641f8850a6d70c5429491af23da19aa9b4d0dd01354d9602387bf107a4d929b3d1690b0d4d96267863523694d8e2b587b8a6c306dc8aa535f8c6240d2402d01f100944660a29118a6bb186c1d6535ba08613129acc51f09b94d5e00b808c9f2f15cc0e84e3781b648fa048ce370a0e38dc048816d00723e5a999c6ef26654d5606693538a0e41da9a8c0ef075902460488e37269f00e48af534d84fa08be262883710721fcc3e1822f001201a2751c71f2305024675180911c6e4c9e0668f3b80723bde28392929b6f00c499340919c6e062477b856b01223cec9a48db6a697410c117534980564d1e8b68863098544d60689134a68b09e41a9513585b644d29a1c7c300d14d060e280c4a67f17a4367533d809a145c05a47db907e1f6a99dc02b09853a8e71b85071d454ce6825916c9d473a8c99c8ef71c6e00e40c480af05d238da99cc56b01223cec0cd9337a2da2174430901b1066053c00184c2a66b1f649465333849a0e02998c2ff01714cbe15e8022a65b0a9412b532ba656130a44ec52300ae137444e84daa077147481d532b90c6499a994c3b70de54c9e92d9043206111c639184710ebd4c962378168a647216c39753218fb2219298fc19b22c14c7616d80aea637036c98cc2db01554c5e2b5916ca62b066483e502f80a240ba42bc4c310ae15828d2c29923494c4e06a8309251d4c4628c87b4a3a703148e980c6a61f1ecc050432186420c8c1d652c1843a4b028c9c31723254c360e281c70759474e23991d2a04f00dc02880d5204d4c2e29a8550a4cf16f4933502f81aa40ba984d1b1260f1efc3e391eaa60b08fc01151f380b2016c1d651ab8a2a47ca0dfc1bf235538de71b80911e764c0e0be8896a46715ac0cd9233029d4c060a291baa5ff006412b480190020c028ecc4bb23b14be63f687d6a5d300dc044808d053a039296ac06107594a3628d81a1016949561409034a4a30f240a4523d8f66026a8f7c2c3058e099c8ebc46d06493ffe2908ffea2bf141c7cb4153819e41e2048c1530122141c8af91bd807202ba8bec03301b202a28afc2e901213f1e28391329f2f0ba40574f718fa201a2675c50701ba46f2048d17d02820242378c2cf013902468be8ceb01223a8c02880d325f1024671b917d1f8e33ac0488f97005e1bc41528f71059e3ef6861809c8de345f47e38ceb01223e5c71b802f02a6) (ReplayFast.packedGroup 6 0x213c42687df203e54b605a8007222d3dde7e98dbf2a5a02442e589f10bba4b9c7bb552d9e8602442ec85e313e143fe0c48fd31b7e00cc8af4fd39fa638fc87f950b9e86141ca854fd39fa63f328e1c04123853f4e7e9952b909e54a6418933aa70b03ec0115243a00a0d627e9cfd325fa3bfa83fd2430f913f4e83f90ff1e86060c7e98eab00de545a7e9d0ff1e8617c4288852d28060b2ca3793850b723f4a83fd07f2a2f2c247e9507f8056131441c87cf171e05b487f8f43278a545c77f84fd20fd54262869508aa4f010494655258aca160a8a6c4bd229943fe87f8fccaa2320e43e191b0a1ff174c87f816d02e63bfca9185110a1a5442a91c02b21d1548617c866ea1ff4cec41a88332096214487f551f89e214b2a8ec18900dd546e4b9855b140d52a6a549024aa3353443de534585fa4d12a8bd50b1c7e47ac0bb8eff2a2b15cc9c25513808e40a2a1bc5810a1a412ca1b550baa1641e2a88ceab00de3f4aa87c0d728a154362b5817728894dc6288937126dd542e0678f77831e3ddc755523b905e20e480f87c3016e0cbc034416182c248ea9a5d34b09893dde283917d1b7e141c1748f76aa13171c296550781e205aaa82c51126dd4e7628d80b49eef3f1c7bb939d1f3a09f4015804100d21efc418950505960b3c71f850724f55416015827d008201a43df88310f8e448471f95038a0e5406174927aa6874d0c41c54ff8a5e1532988c565262153f602880d5222953a622f871907b620743a241cfa9d2073c45554fb81e2058aa7cc183027606a4a4d52038976018490150298a2640a2a7bc0dd20e153d63b1881308d6112aa79c30b23bd462636c87170e5d1b7636e83709bef46246fb470384c619ec38154f18daa18f4a77c3c10de5422640c9088a9db1b4c31f86f2850b097c14254eb8db60dc2a74c6d706dd539e1e294e58dd60e02a71c29d04a9538686a93a888eb11d43b154df8e261d1aa6ec1771ce14e960d981b9251502ce0b980b2a1af435c9d254db8f620272a3bc56b28ee432404f54d98e321d1a983c02700824c1c03454d58dca5352a6bc04900960e3aa6ac3cb0e19534e1e586e50701534628b91fca99f0284210881f903e1f2aa66c73b0cd9532e25d84bd28612346468802289a704bc26990c4a9931e4481950af87a21e6485754c784e60c9285fd0bf235553163ec8870a98710e425a54c182fa027a8b1c31f22c552fe01686f0a97b0b2c8944f719ee24862a5dc37904a552e680b85aca96f15bc2d454b587ce058aa59c18b277d52c601e9144a95f017401154ad831241daa55c189015d52a617e9148a2c3146c8b040eb87b203aaa53c47d2365107e23f841ea94b00d40465119806e4462a51c0570115528618a9162a93f01348d55169a2d2160aa4ec0df006a0504043803f016e02d417e819923920d3c10682cb02da027a89ac2db2269526e078920d0aea2dd6979853b02211dee3bd8b74a2df003c8b75499803212e426e525580524952a4bc51528b9525601b92aaa927015c26e54918bd21882922d24500d5523e099806ca91b15ac0cd8150860711541815035808e40d492291aa883f1cac20f548b8322085aa44c1ad041902ce0cd81e70fd61fa43ef901f017202cc2789487800e053aa42c0f503520592a41c17f22b952061bc8250a8ff062c037547d83221294227547b8522086c128547981de04f408a547782ee053aa3ac29d01be0d62a2fc2f728bd51ce30285ff0d9d07be10081ef115d51c606581f7018d51be27e866aa6bf00ac427884d10a220c441d87c126be1312a36c3e7058928b628b8a2ca8d7176409b942ea8d30b8c8bc546796021412a32c60325bb141c17c866aa3fb013480f883b25ba02da89ac0d1061244d48fe80aaa26b13e489a54638a0e0bec0565335a0aa013499a8842a22f15ac0b9814e8baf175c2964a2d9076407c0268a2d016a14f488b54618082227c1149112a8bf08741f382c6a8bb011c267530982fa4c22a2dc4c310c615faa2cc6030cd1515e0be94558b06498e93188649f233e440505453819e51460db88aea89f218441984c0a89b40141d6944b89360d42a24c73b0cd1511e24d829b06b151167c8809ea887009ca1752d580be4b52a20c8870f8950fe00e80130229429601e90a504b150f610e8258a8770a7412954398fda50de429852ca86b017429184daa45714849155433879e12caa18c1250aa1108e114822b084550be0208511285b4e1c03352ff801e4bfaa15c34b096950a6285936ea84f0fdc4e754258a2e28b2a11c5110a5945860d29160a84309e4036541f85a602829acc55126b2153a43bc54f10ed2956207841508062d42529ca53283a29441fa8a54a83b294c1fc83ff16155016a028aed0c662baa9f7c2ef0cd948d6020923500d12c46592863916512c2628693ee94a7294c584840b16214f269e48e28962f507458f8b0f07ea2c5aa0ed41d16221004585541d87f61034584412380564884a0d411f8246047c011541b8056019aa0cc02f0139505e28880b6935318fc4d4524186ca0dac920541586320c741d6541385c6181aa08c82f0985221e80d901f0a36221a821c51127dd08d626290430469503e2f88b8ea47b01040268d50971f00bc91e4b8d8252008a514c21d006e095a513c041016528965128b8d144e155c5144b8d8ab615645cb4a25971a)))) (q (q (ReplayFast.packedGroup 6 0xd840178093190a44548f0835317f2345413c8047236a1ebc3de4c85a3a20d6c06b8c8526b633146568cff289b05ec210535b86120b0c1108019058a14a49ff886f202a405c23b81c10376204c802907306a13216184835b28da4d6c8648c84a6b70c247bb82c3044200641628529239e4ffc4379015289a0714409873b094619a43228350a5c30b1ca3492dea05f53cc9704cdda6b608c262bc6e70c0d312e27c9536809f013c5f78c4b188a2fbc0c08421187a53d4a078d28989743240278cdd29fa40bc27f85230cd619b42f886e72626312ca468051006a03c401185eb0c0e13948134c4b99fe1ec60c08b8e809f3374027438b82fa2e3a027d53917de00d48648c3301e22f141ad804f0be22e3c0be8c372a5e3f34a7c8e08871313141c1d0e51611013e5f7804f0cd251bc62b404fa19230cc0c58065064e0e2c1c18389012618ac155952f186e05f489687b10f8e213c6269429009e312c3fa84e30516291281fc0f1031640faa9cc0d52a6f0c2433682c508560d5266ecbef012613e427d8cdd219240bc6228c33030203c401a87b1007e008ca7ac18117de108410e8c3c884300bc04d87cd10420d7c1ae82d3046610842f8943b8e5219a266ecbef29e9315e8648c3318ae33740c580f10bea05a461e842f28753376864835b178a30cc0c580f102d24f4c5c783e302fa46ec66e8c36a9eb13f427c902f219252cc6194b7582522dd27e2c0df1f894d2e018934aa937060ca4d523382e648ca8fac09723e951de85894f4a83b05dca3b53358a2e4cd252aca55283954d629291e8839f0edc0e754ed8efa53b282ac51720a94f4e01a93d2aa6700c492d55318052496a932c05f24c903b61b180ec9b7f0b8c6df4f7785ce3dda7a1c5071e851c0e3168702a8f300d4a3c547b806e51ea9f8c51727e1536622f94d8a74f10bc9d353af88be4eba9d9c52927651ce60d787388def18c437b54e7886e539a879c125218942ce37f90f298b71b848594c299852316a378c02f0de1286e50c89eb0f02286aa97c0df09420d62a8bc51d21e9523663b869719014a2e87284c4a27717d4119c02f05a608cc04e4ce988ce0c92378c6f1059e08ce3e687f304652fbe01791e7105e406c89d8ce9185214745f790e918ed2fbe5f7803523ce20e43e793c3030205b4896882f203644ec80f8ce91852147494582ff01720664a46814129354a2e5f791e710721f3c9e1818102da44b4017809506c60d8441787af007e33a4614851d251643a464e528b81e200d41ad814122ae4bcca4d853b035a06a43608531251605a41f38ccca9c715942ca54db8d0a165a9e6c3e7279a058aa5ac7c5108e165aa52c67f0b2d42f685e8596a94319dc05b549d81e23f34250818307ce0b64a7d82c7088a0b140d4801900260dd49dc548d98c642fc6484fd7807a3f5a89dc17722752dd6092854916e91076168841ca913050c08750c982ee4f14864913a9f8b00d4755814103063f148e4948899d300bc8fb889717de05f40c0817702da327463b8ce9028200d4078810f06f2500c65b82cb059e3354a40c30b28d92fbe017809506c60d845f787af283720bc8f34bef805e01045f791f78a2243a28abc0350282417a89dc36306be47023d8c36306c200bc3d893c2a0d741ac3454d29806e538a614cc291a51441e2f48645201542fe07894b499bb03c40b4907d08de00d40a09485251530a666e8c29208f144487f503fa9660f9c336866b256a15d416386e7208d40f601e94809faf0de49018d378286432a119c36106ba00b41194cdd9a6e00e487d8fd719ba0d7c0b6818f032a06246568cff190a11f4a46819b20361fa40f385d31a513f5e6948d37207a00040128fd7014e036c0158bf89faf14447eb503da07a010498d8bf8a07b144469b809506c60d8401c8fd7014e037465687af109a4dba7ebc36302da063c0c48cad2466321269bcd3705ba337269bc2e9059630a469b8bf91fae1f348904fd7804e0b2c3f9903d06c20d748834d37985234dc1738cfe9a6f0b2c69b87cd0302027a69bc2cb1a6e34547eb802d207b0b8c6624fd7809a02541b1836129b534de02b82cb1042107465687f306c20d7401782e3198a08b481882791a6e138c0a094a4883b0d7c1ae817b08fa10727eac04728353f4e285945c9f9b061c81f4fc59f8a02248fb808a9f8b0154029901d1c12023a7bbc3e105893d0e17d80aa9dff17d45c74eab806a44ea71fc04d0a2e42fc81e4dbf806e0a9410e860304a9340e6818fcc87af0f5c3854d05836a4692681d4a10fa63f147a18eff1c7e3f4c6df8d051a0600bc7bb80df2a2e3aaca9793c3013a05b4165949d1faa1a5c7eb915706164f541aa549d8a223f4c6df8eff1c7e341468182ab2939545e7e28f431fa636fc06f94a1109e01449c09516aa5f3bfc71f8f9d8f9220cc8f34f77a942213c7ce85cb1eed542e28893eca9433bfc9188e3ea1ff00bc8744fc59f8a43fc4274fc58ba63f4c6df936f1eee14442878f9d1f8a3aaa87fceff1c7e1f1c8964fc5a9fa3f5a7bbc69f1fae3f4c6df86a50a5a3f542858fff1f893bfe7e68f771fa636fc77f85110a16143c7558fc51fae138ca508fd50d4a3e7277fd3ed109e542c89790ff27e63bfa7bbcfd31b7e3ddc0668eab0122144406c8f430bb214b487f8eff1fa636fc06c8f43019a3aac0cd80910a22) (ReplayFast.packedGroup 6 0x312e16f8c4aaa8f05c48ae43238646431a89dc523227555062b59540aa8b1d44437554386f2111aaa0c1730b014fee24185c903cd44e605e802284b70a4c12d4595833a15b42ca42e585ca0f9c0c693cf27f644e4057553f81e20624088553d81e2062c86555078ae6541aa9dd0b31145057e237815f039954e60c494faaa6f445c6fd54f98baa53d624081e6a99f014401b910886230c44064846906a94c161279304a59f0044967549786ca0da412c4a13807e47c48b74a11942218cc509548d805e05dca26904da09a02829a0c059268151362b581770b05508676f85f51e194e8e1bc938383224d6a9afc4bb09d2232a9adc4a1089d4c5627e866ca4e7016c8e9524f81ae017445781b123a544ee37e86ff00ba13820b3c1ab02cd3bf60c081771df9347e1778603053e08cc12983651a3d3d060c08f40a25314bc29d5125a1860282864c56b0aca35fa843c50f0a16371a81fc5b90ba23752816c5b90ba234d2642c359190a085a69ec4a1095a340a68fc0d724ea347c186831114a234be25382a906b1347e06b80c701920d4c02c81b5200934560a0919099ff142c2868dc28257035c18a8bdb276614a4348812b06aa1b1c256876099bb17446cb4cd59b2a1a6c6cb4ccd8b7217447ad4cc58dfa138265fc4e5011532de0be9266996313e43364caf8a2a4f1a656c04726bd32362938315229d32269459508990b04cca104c818ad615947854c778ada06740a84c7386120b12633c05101aa00d48164c53aa3e160a626c30928d931161b28367089931061b5836702d130de0938121219530ce0bb8ec697df00f4129825904f20074865813300da2f268ed933a978b0b2ca01441d8356449428092a886b706643a08596809f013c5f7835b178a311420e8c41189a0b440c090c91866545462985650b72511220ec04f17de0d6c6208c37083a31145e2c35b178929ee10e8c9094c70a84043481f8f96412c91347b18c16525a378c18b26290d76078818b007a0de408b435b809e00bc1ae85f106b61bc466a809105a24142378c35b06ba17c40278a7b0be21ec4666435b903e0d742f8804f14c633543788cb70c0a17fc5e4835b219231dc9548c3d8aee4ab25f3c05101a63aaa531c35d0be22f9c378881f18e61a948648a6297cf013c40f8c73187929ee378802f098a20e43e7809d0d3e0b4467f91291961298e63386031901207e1ae804f14c6207c2f8802f17ce1ecc6424a6386ba32245318a7a99130d742f8804f005e323437887b328be44b46444c8d87163232648c2c7249e0b0a643c50d21d1207e66a8091193a1076896881f08393216017809d013644b420d8c9098e7061c0d593cc987b43246354bf9832206ac85f435d809e51bc334872917f230f45f38cd506ba024261ed0c9190a0d749548c7286bb0d7c1ae802f187932169548c6a97cf0d7c1ae802f17ce32346488c3d85a20604a674bf98cd251bc5fc8c3d21924aa463b4c3d8cd21ceca37804f219230f2625c03d06f250f261ed2a918d61a9c6434c29807a09625fcc73b0e522fe46978c9d219244b40be8c770f96062c825806f2282347a5fcc73b0e52013c5f38c8d0d4e32ba5f3d12d02fa174c210d3e90f95013e0278bef189a013c2108c2917bb143c87f442197de013c5ee8c4503021084a798c3c97bb013c5e2cbef178a0d6c8648c3303164f3c81f4bdb8a4e06dc0644bc7802a00841284bc38a4e032a53cc37304a529de377838094eb1ad4361860694a343dc939412b862a14a48e791150d220d4c1aa80c9025611dc1e6901894831bfc09683ac86c71cec9cf42338dfa4e0a0ddc617239d013e1198309058608848e8804f03760d861a98355079a0ad20ddc3610466474406b81bb194e324489d8c8883770d841198309058608841118019058a47441ad835d06c60d4452886070d661ad437386e10dde4eb433684f9019605f49d181bb14f229dc52090730c7e1df469e4a5186ba19ac33484f90e3e539c065817d274629d45288a410c7608a465f436386c208cc18482c30442004c00c801d058a474402782b5078e0f4c531866b0cd213e438f80cb2746043a1b0c309058600641b08c4b018d0d8611991d1009e00bc06b836317b6329c64482810bea0d821b1c0d7061251b411982c304420b148e8836306a210ac3348a638be20e2a1b1c04f04f20d3415a83c707aa0d8c2f88cac86c70d74334873b086205f453a8a7714de18e43c58d3c84670c241618019058a47441ad835d06c619c411980c3018e0d4c1aa846909f2149ca9b866d24fa1c7ca7393ad274606ac0dd8a63200a05f45e3423386c6474402780d704662f7465b8c890a1e4e32119c309058600648e8836301ae2fe4162804f190a143c5e18351198a17c41198c91271a2f9a662c67106ba19ac33484f90e3e539c06593ad2746070493e8a6302fa06046484c85993a51340484bc384f200bc5e185f106c12f0e1b1850f0612474406b8bf905860064162804f06b619ac33484f90e3e032c23783f1037640145e1938d178d2fe6162946d1eee0fa464285f117f20d4413c8cad995a33125fcc67106ba128c21484250ebe2fe2662cc8918ce05bc5c74c858ce219a4642873b210d32b60178360990b0d74334842f08622fe6531817d14f743246314a6394f619fc531436186c20d7466e436386120b0c00c804f06c6)) (q (ReplayFast.packedGroup 6 0x3842508351032257e4b058305060e31ec2fd86011cc232c4336938308964c549e7837507d232140bb8b09186a39ac36783ad0bb606cca30c5470b55398639d8e612c02317434d8c609cc31cec642c1771ce2592c7374c7b81320384334964f0e765374a444bd59d123984a8a8b091d15013e16585f118f62f5402786690e521cec64282290bee4c1c017809b0f8e213cb0f8d9728c2363ab0fc327032212844c189771302194c4c583bd0f161bcc855848c990b00bc04d87c7109e321479094611e5132160c884a124d5013e63d8bd5059617c4a3794b3009e08a46424ee58a2e144428e961f1e89321663490472119013e16585f128de52cc334873b1866013cb288ee497ab225c2f882cb28de51346428bd52c0205dc6ae544d82ee52cc72f4c8585961284334873b0e5251bc01794b32912130c41a883920961f0c642964b0b6a513473855d784524c1a63dcc7b112d49ae017809b0f8e213c9358da51b3a51862e89422a4d700bc04d87cb20961f243e087c5203e4c1c87c8a2704f204cc0cc835104220bf42da90f509e2160a513c041144e01a417e827906a131ee63d82cb013203842f8802f2c9e5224027822918d205dcb294c69805e49aa027d4610596128402785112bae3e1a027c2cb009e00bc2618831113e05dc634548983221284afc866902ee39bc61a830b236e0b147bb801d002608849d39488a8c305dc6ba4c7b813203842f882cb005e5934b2786690e7631ec772822902ee3614935c04124d53b960bb8ee498f70b2c027851d005e130c4178839203e1f0c34d81771afa31eca305653a3ee35f2b28c1770d363b7ab27d60128da1bf437c83430cad593616585f10cd251bc39d94b329bb5374b25c1770d3639a2730c1771cc14f9e28e856d034a4f9a980c03501164c040474357875a58dc1ab964988d61a42b23cc3f204a32d2b22c5170a4a47f2b1bc30f2c6d12a62548350ac87062c83e56418dfa1be432d563fa04a3b7c17e946cac7b128c1ac563b86ca0da412856398a4e0704062563786260eb2b1ad50521bb437489656339ffe3a1ab18d0250cf64fc2ab3d00506a5456601e9567003201648ac562f82da01baaddc3652b7558b601795e506f240f42f8801d098a432c41c81332c571f0c87c56298ea25892b13c1df284558961858690ac472e3c0b68168ac4346dc00c9014ac3f573c7a9561d8612431ab0dc29f2bb958663ce8fcaac2f128c1a8561587a212cab09c1332a794ec614e8037197d4a06272808e94634a049d88a310d6a1d92b08cd3d06a957de0c195f6ac1f035c1848354ab1f563c99d4bdb86122f6ab06c2eb06a1582e18582d906a1582616c91b6a6a306447eb829b051e4d42b03c42f058d525614e949497eb2fdc5fa83acaba34b542a584e0a5c7037c971434f808243e4889813304f20834ae8834eac0b1bec34656038aca15fab00d4b30a065272affc013003200740a08087054e48baafec01d0026045a44fc7bf0fa6227aafdc29f2a9957e61b28367088957de07891dcabeb4e7c34855f386ee4b52af8d1c928e957bea8a8ea4abdb17c49554d3788da34daaf5d25f27e1465e890919721f1576625095d8a0a317c482855e98df21bec3d555e780ae1392af2c2eb297545460d7818707ce4542ae9c30b2ba53216165816d1909578e17593a2abc3480c1d655df881a26c20b5cc3d02d5577610e82d7238d528e27194a2abb7060489255d985d60d62aebc30b06a2520413c8edf2bab05dc98355d385b20d52900d20121e957460cc82fd144d573e290861720a5563eac7882eab9b09c49dc53fb82de06749fd52db863e4b6aa9ec3792a79464eab290e2a1ef0ab414c90f70186464c0af854d0d7214bcaae947903220e02ae5c085130554962de9524828f01440698147243d572628685bf21c5571e07490d0935f0cbc4d755c5837e431aae1c48303d5570625f821f004556fe65c8cbb234956f633a8592ab770f141d655b98bea4d2aadbc36706d20b22811c037204556d69ec933aab6720bc99d55b181e614eaad7c18f021d56b629381b7019556ae3448656ab5341948c155a78a1e43a2ad2c3770225568e9b69028ab43143c6e9559f8dfe1bec2d6559d909e2c22acdc52309ba22bc30d81b50362469480e808eab330c7c86351058a4e4412acbc187217d565685984e0828f00dc0a38a62ab27099c158559188ce12c2ac7c83b2a25563623f8f54ab17007486555898a82153449e558788d61d8a881c529007e440a9f4d3e91069561626d84e10c2e13ba9c3c5d90056142c8d8d3872361560e30f84e0ab0313bc26e435b8a520c7c437835b019555fe09b8856aafb1a7c6ca557b8b723642abcc279221f00ec170910eaaef1d5c3935575803a0962ab9c63110f7179443d8610aae309e412a556f8a521bec37e831f0d2555460a29550aadb000c80d9116aad715acab4c173268d03d607a8022aacf0d941b48256aacb142c2868fa0aac70dac1b28114aac300c4874555f832a029aaaec035027a03bc088555b80a2462a872d0e52a65556615082910759555ea848e2caaab062c0b4432b86660cac569555382420eb2aa8c3772195553610e954caa9f008c077919282bf04f40778130824f049c0af554d85be40f2aa5c19d2a8d4cde2b58173266d4d76271888b26ba13728bbc037054245daaa4c01d04a1) (q (ReplayFast.packedGroup 6 0x1afc3034c03980a300c1d654fd86124aea62bc4bf09f619b462b866aa91b00dcb1d53c18ba616e470753138a1e143472a50dd8d423972813ce3b02e23842633c17d18652ca6394948c964b0bccb1e4b05a1ba50a2317c71f0c5d1a1e30386ef0dda50fa317d3a7230610c408740d581aa4784317931309c918be1848c670c5e0b2c06a8051018e409cadb93c10d661afc30392748c5f03549d58c6729fa575c15c80d500a2031c293902729fa0b7463995b727822c14593927d0d661afc37c8b2b0c0e2ca43438b250c5e34eaaebc05101aa022c00992ba8b3b16742a753c180a2035406182dd18e60b0c23780132781424635e9090888b06441bc8444a17705f485d55d59b160b4c6c355d38fa61f5441887c12abb4844262552f8dda14ec3648606aa5b3e5c0b4551785360a3c1d654dd833654b2642c29d190952764fb863913e552262b5858499f7448c67d866aa89b17c433454218a1614b29f5c00720514f3e9dc827107594f3642685d6a74705dc4435383a38a32429bed5150bb929c62068a70a68b0d441058352a4d70b74336525d85560bcca9751bf82fa060473b504d805e06048269140842f06442508216a31b17443958c52a2831cac8a0404f809e500a8bfc50b26f9436e86d8666a11b0bcca24505d8a1e3afa816c5f1237d3b96418927a809f013c730c181112d36ee2e68d378e56161a67dc3e70cda1cf49704cf781e233760c1810e98d31314513c5f124a5013e981804e8ecb138c26d404f944e013c63487651e7e49740a080df19f233f401a82cb190a0a7415395ff245e03bc70483070585321606f8ca88ecb0b2c6428d251a4e3d440c880df02821284106821719520d54183830b1c1255740d9905d20ca17743b2873b0f4d32a60a08035011e579c0434c85990a32a2661c3071eed32a644b91e7106621440bb8b091da63d5c653c57329653216017819101be050425082170b6a439ca114c69805e31a48fb809098d30aac16590472a5e31a444b4c7b827a4872634cca3193e05b40bb82d51d9d289e981804f144e39fc75380df0322050425082170b6a316401796011cda30d60bb8bef8ad64f5a513c03505960aac5138e771892311c06f8141010e2f568e48358944f0b2c5f780df1cf6289c5ea4bef85960aac01a952f06b20d4c61d8c39091e126c90e813d23192f56155802f171e026c2f887cb0f8e412c427952f0cd21ca439d8c530ba23a0a513c2ab059654bc513489fa876314a027d303009d15ee3e1917e85ab52cc07892b528de15d485b404f805e013c04882d51b763cfc7538cf719f6144444f82250af5227e7ba889f02da575c5c7489f8a220104165802f18d21314091882f107204cc80f87c321ea4a1417e827905860d4400e8013094e48ba16ac2d5053e00f430192aa91031cc436742d5809e0244165802f01320b5473b80e11e3a362c288888118d21312440c82f1072407c3e18be085ab013c048904705a915ee8c2889e85ab00bc2618897106605dc4288e65161257ba027c2cb005e013c11283792bf60b5473f8f511b2632a46538511113e1f1c418809b098a05b42f88bee85ab0b541bc82cb005e06449d184a1088a57e42bd871f1ada31645f7947306b20d54079828f1a6d0b561bc82cb005e0264070819127461284222871f2bf20b542bdd0471b9a49a4017962d069f09e494242d58132038401e8d6d18b22fbca3985f101e62e3c865811702ee07c4298907d1cd9013e165802f009e220416a8c35098a2e3c4178839203e1f0c1a78f5117aa364a1a7c8390f8620bc80f816d059600bc250857b069e373261acc351b263c94634c22918d10b5662c8e7f26be527416a4881809e00bc04c80e1110230d42628b8f0af6349cb0081771e1915ee165883310a220e43e1882f203e064425095f9005e508c2bd835128da09e49428c7a986b30d46938f851b9a580411495d5284130d62f884a103220b2c0178c3501361f1c42794230cd21ca439d926b04524c1c2e88dd6986b30d41148c6917ee580463dc1771b0130d6661960127d5220604c80e118b2580416a47fd82ee2e3a16ad2fd1cd9013e02787fd11020b5401784c51066214441c87c3105e407c1658c351b1e3b945f04c35805e1444a1185b517c23374251873b0f5a0d64327866897c34a149a290f497ab01049428511268a02da440c2cb171e2204513cc3b18725134a37931502ee17ec3008735255a397a440c2cb270612841ac816d2ba63984334844b0c9e0f9c64287ad0f4e176c93e47fd813203845ea82d5805e13145c784a110721f0c417901f05960b5444087fd04f24a1484647fd86a2582c17e81770ff92206250819110721f0c417901f2c024f345f88199144d1ff66be95171e1d0b561658191094257e45c7802f098a20cc428882f203e20dc3f9942305aa15ec1a88f77058609e414b801d0432004c118836d26b6045c087873d02861b06360853a8af716d428882fd060a0c1c05c81990422050caf4959f20590b56419885128461444417901f01260c9c16a87fd02ee17442bd88810f6a1aac33b90f517c258046ba4bd5971e0264070802f098a20cc42882cb17aa4e0c61a8297068609e404c80e103221284afc8b8f005e131441b87f318f63ddc1618645003a0864009823106da4d6c0878e612c0a050a9c1cc512c0205dc7344c358132) (ReplayFast.packedGroup 6 0x1ec1b4836728d20b2417e8075182232cca5f87c5203e1a9467c84230d3e340418f8c47204a43d46728fff17d1108e288850f188e0c7c6804075944605fc48f807b144611f41b4836705920c9c1cd8391095e310c03a8c8f01ca0c7c4908b05144501d648f866500f6288c23e836906ce0b2417e924128d20c9c1cd8391095e3e5c365839d0e521984402831f0c52264404f87cd100e208419d869f0d4a09e45fd8cc71a72108c32c893100ea27924c8cc4300f6248634f8c2a900b310c03d832706ca03944e789e51242027c6058c0104564094402833a92431f343e288071042407c19d84232c8d247e332807b144611f41b4836705920bf49209469064e0e6c1c884af1f2e310c1b28c15196a05ec04f87cd100e0cec34f82791a2e0c7c0728c8f17c219844f2466580f6288c23e9241064e0e6c1c884af18862644332891f01d1199629184bb06ce0d9464789cf13b222bc33283ff0a0a24840ac8196932312ec920836906ce0b24a34839b072212bc1ce836501ca0c9464789cf13b21484330866507fe14144f28921032e247c81c8159055e26445f08c3f034232f27cbc2cb2481333e27893d69447288c649c2e72481301e17b86032329288e6218c0700f6324c50ec2d12805076e23e890283af076c0ef81d71525076e51181db1439323e1b3836518db273c4ec840113d12fee5fd827d198d310e1b4836727b92f864d1822b139d2d6e42793d1109920365ad880c96cb00cc2214b5ba03e406ca6e4b5387360e7c1b3836b02c63e5c6204b15805647da54ac5590a5901ee03d8a7386d20d9c16e82c693ab0b5c4ea4a21804e14443e287c9203e1f045f049ed86ce51a24eac29d2919274e3e388310f8649623ecc7cb0ad64ce2221c36906d612ec912407b80f6177c221407b888616d4647807b17c6274c668850b0fb24e349b78c0d109e44bc58a951d199e31b40bf856b0b01274e647807b17c6274c02e8c430a220d9c9c69371181a06640cd953918d9274e25d9109191e00e49818c0c80f701ec668891f8976015cb28407b80f6323c3ec8b0526aa30323ecc50b191e310c9b7885506ce0dac3ec407b82da110c2da8c8f07360e4401a87e32ac604cc03d8479095e06544e9407b806a558c647807b06ce275488484bb19a2247c4958b0507ea30340ca8cce93ab01c403c89ec8fc71aec366853a8fb31f643f194dd267a31b40cc913693a730340f587eb122f1f1c9e14915952a100453e4875816a407c406c84d2a0901ee4068c8f0d760e44366839f06ca14ec5ad891500ea2f8c0a48137144101d603a807b2211203635d86cd06ca14ec4e94443991e245c53984430bb20e6c1c884b70ece12bc1f98c0d191e0d9c1b289db13aa21d450687170db61cbc45388a1101a20641b8838507b521d621e817d130d110e6478a73181a245c5a98ccf16ca174c0be898710ea2834221924186d20d9c163487586ca27541d8836713b649043c28874a4831b6c84a4b53991e245c5a98b658ba6278a5a9cc8f122e17641b3836513b60fd44ea4a73922e3cea490c36706ca25fc4be83f51301245e48b8a7312412c561c8839f06ca0dac0ca80390292043a542c2fb21f529ce35d86cd032a14ec9204921991e0da41b580e5181a03a40288b0519a212ec01a8022922f323c2ec8ccf07360e44257836706ca245c5ab8b65125e0ffc1fe8a932ca62c6a48bc36906ce0d941b5891716a624842058409150a2c5405280e501d200d40288022922f0d941fa83f907ee2c3453989172ca7029407280e900a2594601a9108a527141c0199292ac9f2f8c34f8bfaac9b04441e48116ac970bcc14f860328b211041295555850201b21f5c0f107d65552afcc1c12c39576e3d687a90e0a1d541d655d58dde1b3a626c5bd1fe1145689a80d50fc214546a495d501aa00bc179830918e653f462683d9003235cc85d95f8884310849a055d58fc2035428a8d8b1a9200bc8e895d52bb5587e01390e8aa231a5c7084515aa2200ac28a5511a3a21f84a888f208fc344d43f0961f160a1f84b0f80d523a2352c01885158a2a43a2b1ec6971aad587e8e8961e85730ae4a4884b904a958b60138379007a011c8da806704f204cc8a5d14b20791f8689a938723a24c0c3f042f180720bc23f0c7e11c39587e06a95111b39582e0e080caabff1ca42c351b18bb246c2af7c5150a82544c3a1884110da164aa88d1350fc1298628393188fc31f845308e0d0062544499d4a618062298417995ef061231cca7e8c4d07b2006476781772bf34f143e287c9203620cc45b84c5033217c493a80ca94b716f452d55ef82fa47d683f93c294c302440c0907f2681296e0ce85968fc303546c78d5302fa296c179830918e653f462683d9003235f453087e10f9644b2530cc77116e372c0cc8bc294b703546a98d8f02fa1454264867101220b4c9a087c50f96412c1848c7329fa0b7400c8221044618a452d8b8f0be249d433480cb0e520704a928dca94b7354c6c7817d1afa065c80b91f514b61a0453055e784f211e41ac55d78382541aadbc2f31899557e07895548fb715943ed9512a83f497c3d85245808e0a0492291aaa7d744d47094c7385ba31ca9a0c02d283d21ae00090288b2b19cc2654553824a154a178c2f12abd053e2a0819d0b2a15b40b8886910d61f7c41f93eb029d301629393408d7f))))) (q (q (q (ReplayFast.packedGroup 6 0x49647e78db901221a7c3538fd11a06185c290868b0e9649c471c907123b23dcc0568be302bb17c482240ad99ea33c416580ad0cd618040ae8cd0a4e32f142f8860324e246a25e2cbc50cd549c61678f72a4db0ba405585050026058416352598d4a0242927c6a51f9d4936285942ca4671a2c8358b00a4574864a9487d2a44b120c68140c9a5d60c7c00c801b0a0a03240b082c8a40f08749c151f98a3a4cc28f4c54f09b5476e26c926d24e146f601591b38a1643a28cac5cb2a2a4654a118ea4a32b54540d593ed0a16143c7df95991fa145e616c948085bf0b7c8bc517d82820644106514f83024d02892c7410b25410e2b585b7034a29ba7c5c19924193e1601791249eeb0064009808a965b17345964f6b88ce11cc10a4f2588da0b1a5e0c78b17813b863b887790ed62e02710c47306492f063c28bc09b4311cc520476d8eda2dea3b9c7690ee62df269cc341079a5642623c507188d222601a949a8007000c7c247158a8216dc8f393e529c50fae2bb83ea8007000c7c58715111243a49f6802f0056213c7108da1225e48b49138d391e493a3629086909a03568c2964cb38b7e14b49b69054988f06148be40039f0a000c3e3884f0e2a4fb2001ccb3000600bc71040039a0232cc0128889015e000c0c78f24800732cc01288891a0202bc0018001188e1c548a78ee124663a340688f6b208606547ba514f9966009444494ab1a030b2c68082e91c413df60b6934e99673df471093891966026a7becf7d22563c9289bc2fb237944ae01c911d831e457a7bec2e91efa06547ba8f85188e222401c80af03123b848218f6b01a24c6c746946b1b41410e69c8f850ba6311c38a847d20863a340668da123661c54a1c50438336551c3f587e9205f1f7c80f94dc9a7305fc69c82fb1ee93e3e80f903a9efb22248de4d39911205b48de4d1780a258e2688c05709ba441c0454d01813e5304659ccb31e4933e601c8a6099cb009c3e38bcc99bb19ac33686e7205d33662929628996705dca8a8ee0988f311c7108cb31e4a00bca8a8ee10ad605dc9e287c90f9620cc8258889098e16142f8928299a302ac0098c90998f176c8fc4cc18ade15c429287510cda19ac3458737267d32f625d8cb589ca232a659c7151f0a4dbc42787c7225a311c710457ba67600ac020857b1071311e4448c4699270beca66481580663d0a38ac7151d1a14447c24715902a1c547be4815992620547c54c939f0a1424444850f1f1e47648689599017e168c34848158a1a3e1238ac50b1f09179e2f387151029323e0bb91ea988f0ba401c80aa978701445e145ed84de17b43124c3f83364cf2615c21d2a9d29f606a804e94df146c2a0924d284929b6137802285130dbc9cc828894ab32c4348413d81e2554436087e320ca00dc8dd8a55021604f41d695590436095c01186ed2299295607886c10fc64194979914d22391b0635986c094a7294c52a8a7d14da0fdc5374a7d88120ff453e4c21984230ac5bd8779177530ae3bb878f170530863c587890ee22dfa60ac03d06f20962606d0fd13f9302e3b489e8980341248ed953297eb0c7c88d4bf3818e11cc0624bed8e320f6a5f1c03126992f7e0c780e697a7148c9274bcd82ee026a576c50b27192ba62ea95c285db00ec1764ae580824e72571c6e30e15268e4d1833113412b6e27e8ad788d611943934ad5806a0d941b5814119b9028e1ce839117f6028c30182b68d9b064c7e346bb8d761b341b2836b0a76045a4f2c51121e90ffe53983fe914b14948a7480585de0a7c301825281470da41b280a287ff0d9c4f2946907fd028e83882f91f8e028c12c43ff87fe1b2e6219241178a3032363c02b2b4d0ffe5e68ae507220e7415786a70d3e0ffc27786cb04fa1b1c36ecc4317be30aa363c02b00ea1b1c35d839b0722148488d86170d161b7438587612b5617c426288390f9e1f0c61f9285185e514c62f46dd8a42185c345911b05fa1b341cf875118864904402854f0596138401f92bf00d2308460087bd0a1a2292365ccc9198e148430b868b188649043a88c0b0596572465e43ff8d4a1a7c35380750d9a0e7c1ff86cb1992331c91585210c2e47a42a746cb84fa1aec366853b15c50ffe36586bb07220d9c1b286070e1a330413e8ad515ae26945748aed0bee0edc379889310161b741fa83ff15b607fc5224ae587220e7415786cb0d761b341cf84e70aa22f4c303870d279633646608d1104fa142ca958ae515da155c2964bd387220e74157807517be2f8c6068cd117da2f4c7ea4be397be0e441ce82af00ea2f8c5f690371faa302c5e9c13317a52fb601587bf0f7a20c441d84c5205a3f4a5f1cc4318292f7e7cb9402979b2f8cb2786a70d4a2ff45e68bed0a1655845ef4bd386ca0dac01c95ae979b0e441cf839b073a2fd45ef8031179a148430b8c3f0d161f1c4028751109e2f4c8218bf2987f3e5c04e4c1186d20d9401e825682a7141c0a94bfb86d20d9401d82f904a12fa60c99462979b310c5e64be186d20dac25d94ae93cb00d44f24a238be21ff24f2c0750d761b340a0853b2ac5273e1b483650c064cb24d5d01f109a4fb2490c36706d624824c8c6330c7e26aa4b9c50b240d24860c38162923f27d433c89fa900b0da41b3929e80eb324c03a466580fa01dc01144238a52405489580c880f704dc4b940759886) (ReplayFast.packedGroup 6 0x3a7c4d58ef305ca40bc6d942e596b60b9494b8f3693570b9479b8b5b1f5e16e428689ab09fa48b46d9952b0a5926ae5ad82e51e6e4a5474f8faf0a1a48340cc8cb3245a36cc4d58ae49967141c5adcfb91c651fa63e3959c85cb4a5474f8faf0a1a06841728e3302fa2d6c9b742e59f5e16e494a8e9f0b1207542f087e91de632cc0bf82e499673ebc2dc92951d3e16240ea85e10fd23bcc0c4898724ce075494a80e71d3e06847d785b90a1a15946598fa710ba407c42390450172165c7dd82fd0e823a323f4c1a103aa16240a58173110e072c3f4885d132e28e40f3952501ca02940ca8ac10822340a94acfb91c663ebc6598fa7224e36cc89cc50d2a45449e0a98f370a4603348939353033205b40c491391de5493689687cb209632da7dccce31f5d10be217866e99c31f3c5e64cb39f5e32cc6704d01831e4d4a670cce11e7638ca659cce11c6632cc2df8e9f28420334a958db29967144c6598fae99c33ebc6708f3d1d3d338e0178c8699c313242c48ce119c649346808db300a24bb40a08d1501a63eec34b8fb921ef472c87b524d8b7e15042898f370a5a213c42687c7107613340009388a313011c9265045a03e14342b280cd208a3a7a172c2e51a0544de2839136a1b32f340bb9440a16b4a143df88312a612c3e0c48fc696172c3c585841b082a2d62585cb0f163e10645854b0f881e104c2058b0e90571e141fd8485105646226d0c7170e5e501c86c4b51878e5392246c2671b4112261b283c707590e16246838509112ce620b840516a12cde10584ae958b1b5c85a88aa957f2afc59b8ac10b222cfa55fcb39157e162c5624b398b1a163c59c4b5587ee10442048b54a4e354249b9928ca4db141c936525980ba4eacad680e8a4af09f414180028ee71dd43b947e183aa1f82927c31f2c4133362e98ccca48b0baca234bd3a2762f4a44ecbe1113917be2ff85eea3fb03c49924bed88be2fb24e7c037139d324e2838c9282bf014c0af4d1581a634528d8c2ef28b145fe1e094ec825304a49854c9f80ea327a7ebc1911fad137e96a84de8fbb025c3ee5163833644e62e7856b22da4f5cab6885ca20703c4992813c8e2b144c38a50d1aa5220f2831c029248941160d08ea50cee02e2817c9ab22c1408e0d580d7115d3f4628591b09f9f03740c7803924353efe2c6800e9f3301343a885251ee71a4434582fd0c124b1a79ec5111965340628980470b7e3402752c51b012a1ed271cd1af2766294267ac05726b9070e0e183ed2a0d01b618f81c11785003e048806d1c72003c67a86a51f3203548238ea49b731f143e4883b10664fc431684c499eb01b471c802f19ea3f4400780911f9e3ffc7df850b14fa3e646dc8ef9813a1f1c42793ec99eb02440368e39001e33d47cc80d51dcb1a5c0274db980da38e400782cf1b7e3dca036c06d001e4c6c7cc8cf58d3e0242679c05720451876066907080db024430e8f9900da51949274cef909e40bc426461d80da53cc7e8406d9ee63f4400780330a0e01b4048861d1d4a003c98d8f990d4a3f3c7ff8fbf006254140488511109e213441891fd098a17c417492748c3b458c007406da52a3cf2007c09119de3efc285800f00da3a9430e8e39019e3cf49b788510f82213c4188db9008e03447cc802b098a40dc03485f12af23dca677c61d1c7200e430e8e3900da3a9429184bb0a0e1414048806d1d4a003c30e8e39019e3cf42e98db90056141c2b18cef0cda51bc87d87290be205b4431c4c510c6160a677c61d05d238e230ecdb9004e01b4752800f0c3a02749c48c8f1e7a3be406b92a901e23e6428182cf1ee600f48f2821d227118763e48833267636e22f7c21f0c3a17ba510c5f10f8e213c3e5904b0ba605f444f406d8162003c03680e103aa024471c8db9004e01042888cef19e62884427884d10a21f1c80f87c121ea02d4889806708c2097c08d83bf071e1f945e681a69443542c048406d80da003c06e8f3d1b720bd4048803921f606249bb8ef880db02c400780e71f32038c6dc806d008200ac17489731ee609f40348ee50f7d25ce0c78fc6815b09f49fe400f9b72003c0568ea500db0244288806c815b02b47e885071c7225cc7cc8a2121a23efa510cfd125464a6c7b949738122009c88a897300ba0b2c7df812b15da3cf20f4d11500b20c541889566815b0244287806d8a0e587c71c400f80da3f3c6dc80ad1f320244015800f1c7207a4752851100824b44ae992cd1ee507a67e7800f1c7207a48e88f7290ab445402e936a83d3024434b92b322063f42007c02b0122418c5308f73001e0a04a9888390f864a1475291150d2e3f42036cdb9015a3e6451082cb012200ac0368fd10cd607a48fb8ea483d3473c18a864506a501b6048850f059633d48228f3d0a2a176409b8fbf0a5a22bc428885503321f043f781e92bce01b2822c09105960c2434d961099eb0244287862b1d4a013c0208e3920c629847b9801319a21f54678d2bd016d334601587c11066495c9424a21815a36e46688e390122009c04e8f9919e23a9416e8a2099e3009c04e8cf123c23efa678c091004e45fa4b9c091013a1f1441d9115062a14a401f805d12e63efa668c0ad19f23e62064c52901912f1602080b52c4e43e2056d2591b7202b47df8be31ee641c471c8fcf17c63dcc3018bc497c700ac9349036815b)) (q (ReplayFast.packedGroup 6 0x284615a829d24a20ad4124834d05820f241b2849520322842160c2b501922e7c1a08347046e0b025d0c62d0c722e825dac08120212ab62f8863915592e7e15a803d2bda0ad2588ca450c7a2a7257dc14109dd0ad61e483810d6e1acca698a770c56032457d95bb08d62c4416582b50d0241143114aff8ed2340a15ac3c907021adca698a770c560d3415a8aff010a2ed45cecb9f0c662e725dac62d13e92c461e494d314ee18ac5da8347056a02145884affa0162bfc3124bb588d60f241c086b729a629dc31586810c4a188c57fc5212c492bee1e480fb020e534c53b80c915f622b4231868095fb54b40b1446384de118a57dc02115f60d041644afb8d0209cc55fc02105912ab647e863b12c51a0657d8aff15fa2efa064c46501920f241c086b5275a040ca738a770d0212bc0f9932920f91a0623283c901920e0435995bb04420c1495d446384ea3a4a176c3c108c503261e48465019212bc10e82d705da4bbc84842ed88ca032417683c9021612bc08181491c6e28fc8ef834513090bb61e48465043a0dfc1768365229a3a4c8dd907485db0bb41e48465019212bc10e82d725dd0bb61e48465019212bca1995bb21224eb4081907d05ae13f42b990850612369c1768a3f0df61bfc51b8680947f28fc604817f182528fe0be818119291a066528c2318aa58d469140c9841207cc08380fb0d02032451cc10b12a707f43edc20513091a06232959f17d6480cadd40c9955a08240f9837f028203ec08381fd040a0f24232821d147228fc62495bb21224eb483e913d0a02140c27e8c231d2616dc06488af23ca304c23282bb157e106c34093ff06491a06256830b18621cfc6168743177903262db8bd10dfa018c60b80c90a82144c6168bb7176a254c34087da989305040838205043a0b8c161826704e20954749860326bd2faea8a8beb24164eb25f5d51529712ab6085820503fa2fac0c08984947f11941b286fb202e1c8c77395bb229a0aec7ca8e92947307f40f984650dfe3cacadd4a37946e28e45558591156928e62c7858d155928de51c8a370b1628fa5f5c09103e6050407d8107040a11940998f9b115e480cadd8beb1892172ca214f9b8282119410e81331f3656ec5f58ce70b96009c8c4430d80b60c340614f9b840a3e6c13891e4a55f1c7c9d64f9b821623347494f95802e09d40b285010ae61a3c93e4f2b820e03ec90185550d8a14cc83e93ac9dcf11941e283650df649f4add8221282a0b0a134d30514ed09961e48365075a09a41328e93820e4e12456c2691159388613380bf1c41389e91392af2051369e3d09314815302a40078e271b4e00ac6438090815302447138da7005602a47958f9b258e3e54a2893249c4f02440548f2b257a4b9c74985111dce43fc71352bd8122003c7738ce31c4d46568728b08911305044444ee781524a5c79540a981223b9c74981d51f3602a495e8f95260612ec457852324da389a054c5d30152389c7b1c02f232902a62e98f9b0066141c83880a91ec605b40188ccea64700b48704ee78a223e6c9978f95160a50a4713880d26463b9c27d94aca65f144425d93ed26473e6c427884d0f8e1f7c80f912d29ba389c7738039031203c4a5680a709fa4e3c0cc80b5007e4cba7cdcf9b2672389c06c80cd01223cac749880d1dce47dc0c49322a6cf00c48fb535d8342159428885d30fa621a4a5280b8a6ab47dc9a6c00124e14ce699c8090a67f152c0e18cf4a67300bc992802f1f36034c79593318ba646560be8cce9f373e6c07480911b4e389c0138897267643a40bb88330a1a3b9c42891949f373e6c0485325a3ee3a4a7cdd2c71f2a369c7cd9331264a3caa7cdcda700564cec41988510122139c9f685cb23ee14242878e931f36033c02e95851e5614f4abf5331819e2c54749532d8bea0a049a55325805604dc2e7933b1072215c3e1853d21f250d47495323805e00c47138fc71ec5483e017920f25194b1e9638da6a61719cca2e52c7a37a024295ecda71e564e1c048529f85c651a410e866b0cda18142ff93830e3e453436785750a094a560be932aa4cf00ac3d991209ee7013428b8f72a2cf4e2c0be9166a49700cc06680aaa26f06848fc51278a2220bc419901f1076214499e94250b1a14b2822c30b05892d461208b50915b099401147498daa18e437944638cfe1dc423186f3115a1d22667cccf21d140be2e693d69f77099c1924fb982ee398a7dac5290a093ebe2e9936726dd1a1634294e89f4f1b5c4558f9da646224a440c66b0cda18042fd8880829f144c0a744eb897613aa79bc6c90d8615e2779d44f0b0d3a7e36486b70a752bf631a8afc95f718fc319863915f53a3632490b89c67221445a4db38456000a0cac195226d34061d08393055d2b96a328f2885cb0b947d7480d8a222032172cae50072457c5728d011d3e054c79b85d305ca3ed4a8e8ef302e615ac6d98fa72852213c89785830e52141c71980a50cd938ce79d8ae49b672b941728fb51a023a7ca8e8ef30ad6054c79b8173224e4d246d94d019c66340479b4e338a222b941728fb52a0a213c42687df203e53747798573271e06649fa4d0195ca2c546d980d91a022b965728e3299674cf49b9942095cb3e747198ae527852d6e0d981b92ab12b961728fb502fa3cdc0bb95151de526ae013924b27e10b967d7850d252a) (q (ReplayFast.packedGroup 6 0x9a61768103080e308c5f5835702d2042c10484b50ece1e8c53383c902164ccc552810b15521b6408583c904d22af41ef8a4f04be0f04a77832f11321fec145806502910f7e1208d0100fe263a134c67f21de22d444286ab065e291c134898486bf38cc35542ed81922fac162426980fe0522057c3c9015e040c24c41a392f6263c5578977131218e417640af880e05a408580af12a612d2057c407184611a40818a07015e28d40408974815f040c5038beb080e02bc4bd808114c902be1ab84071846040c0578a070192114423487671466041c13480a72b960d7c081876707920b841c094d30da226344bb898f13161c5c12f86f5078253bc448881921aa1eec1ef81a329bd09a61ab840706ca308c1d2910d020602bc50380c917d6114423480fb0ece28cc1e4807f010201c455f8269221e040c1e4838129a61ae43688aa1148616242c8858f0bbe401c5554a43a9b222cc44a8a4529de2a72519ca3315162a3408383c916224ccc54382e10702534c35c8a891506537c459889529e2290c0428a7e950716242c8900715052c46053808114fd281e1b28c23074a443492840af87920d9461183a5221a052431583c90206101c0b494d5015e29dc1588a07010226244c5863d12ed02be31594d518460e9408183c90216101c1ab80c9015e4ccc120823b132201e450340af820618aca6a810701f6101c1e480af014e13ec03f808100e209a45034aff8b7a16e47974aaf930e25d42c7898e940f2c4454c499d95622abc31e8a48880f308c23480c902da53ec203499397422e72203c3c9019205a45f58407041212d43d08df7058a4ccc2d6c5070ccd101e0b68c2308d2032420394fb1bee16b40648169080e12d45f58357058a0b844c9499186fe03ec08383651d26570428194cb1321264ea6987a48b5b05b41e484999f8e5392203c0c906ae2fac6118469040a126408589930b5a532c4ca84070afa280c85186c50e3a147c2a844078b5a3f2c4ed8a0b141e26742d78571214628342038afe933b0f2428f94310d72304a4cac4f909fa16ba4c9c16d29f6264c9a98b02932727f44c9858f14091636503858d133a162c4ca4b039606003a504cd03001e1714048458d8b1a163c5044c2397d603241e495bb0d66304e888838097d703241e484672b761acca348380973f07cc23481cc947f119c13895ba89d707cc0e4449780c21484ac1446394fa396a186c04f1bdd05a624b8bb5020605a415ac10b1309099606a8a7d1bd505a615a8265173e05b424b80c907920d9407d94fb02d207cc0e485010a0615cc2ba8a3f01aa06fc803846300b6138427442b584ca0c340b680c91826081406880fb039253ea132cb9f061a05b415a8265182608145f54265973e0c3424b82b518461254102810701f60504275826519fa320c0ba8c2684cb0f24add82652b9a0d4a62acdff02f238ea609c107014d2ede10d8254973f2e7c1e48bb70c0629da601c1731cc92e7e186816d01920f241b2834d053e0e0408386b3014e2e7c8024bb7861a0d941198bb70cae534c8e38fcb043641ca5dbc30d092e28545da8352861b05b41e4834b068e2edc999830d092a125c1e4923f0702534c0a086b3194a2bea186c3c92666032415a8497176e12540f984ad18aa0d1c0a08fcb061a304c0bc83c91bfe31d46014c13892e0ad46098e3b194b56ec63ac6570c36139a186cbb701920d2c24a81f318aa05041658133030205dc63a8d792b76009c18691971cc931560b694fa976f05b40648bb709fa315407d816898ab0b6c6fb4bb7869605b45db90771bed2ede0b680c907920d9407d9077173e28fc5db95ba989314546c64bbf9c2614547054bb7a9f605a40f98bb7039110164bc897f080a2632559cab313be100c4de4ab38836101c4d944978192125c1a583450589125e62a86ef1892040c37286b3056a03240998365092e12540f993d52b7653ec1868bbf1566260a5dfd0050cb92ace001803115662efc0bc91f71d4d2efe6c08e6d0b9650ba559c09102f23c3224bce37020603ec0838c550dde1b9437586b3056a03241e483651566125c6528148956750cc77383470cba0b6ca19846b08f204cc5cf8ab31b4e2efa71bcc550dde041c08186e50d6603241b28e370cba0d1c8028ee7814e2e7c4c14e378206041c90d82b50412040c07d80c9079205246d3c0d5039253ec6118982994b38249804c5587920e04624c0c928d1281e5078a070b22265a611cc23204e37fa611cc231df605ec7694c2382ea05bc79f4abb8df21bec3d24ab395661e0c3b58ab495672aec3c48ab297d72fac79f81731df52fae0bf81791da52efe7af8dd71cb6459c2e98ff4856b18aca6a82b4976f140493942c1953e29fc2028a56856b032415a82c1068a0d2c8a34a4b8c3e14841ab86909423284431f86331495284652686351571072623481c8935301e426a49918a721c9c36743578df611acadd42c193220ad45088353058209344d48356935b03ecae08e93097618924c8c357142228544c8435794220d5c50a89ad0d01285623386fd04e656ea4d6c357142218ac1e48365176e26b431a8a14976f1bf4b1b905a83932bf40e44b9f88d21254a7d8df686af032415a8357228d1356104814886af284416082b50c560f241b2823b049a258c9e586810dfa118c749807909aa189c031852906ad) (ReplayFast.packedGroup 6 0x206e1e887a315c5203e2358b00900311cc91c47fb88e6554a3fac6db081a0dba3edd1c729a50f5e37183d68f771104851407786ca01dc21983a70756050c8a1412f825e2e323a3c11f00ed1ab6433880e8cb710c47514595a16219b227ac111022a0de40cb44f38a8213d427985bf0b2a21b4ade45958a8213cc42085948b831704af745e98a22143c6f644eb8e52515226ac62b009d134617a92748927407c98f445f94e61b2a22dcee117822e12224c05d0a465602211c3ff1a11101e56f8af70ede1e043c38bba87bb01347c7438586ce0d94252844883e7209c1c24169876e2b120a4c9d707ea277a053c0410a221efc41e884f21f22a54266407780ee404403b83c9029201c603884a5092207cc0538433086a109421b94fb08ba05a203bc14100ed0d5e54e863f14890b0657f8f3080ef029c038807706ae10cc21284d080ef01c41bc8076820f1c9c8a64077879203ec083807706ae01c42198425086e0d94211848f05820f7432d96412b76163c8dd8a6c87bb01c421283c9086a10cc05380770216041c07d842301aa13ac0408353058e00842f4959f18190b0603882c10dde4b7c219807d884a0b1a03bc2c10dde01c42198425086e0f2412480fb0cda01dc03e84fb0046101c2f584b70556181a1edc341058909762b9955e814f082405385e28297119c1a284b6814f0824085835700e210cc212876709461e6c1ed814b014e097437e83dd159e2cd45988b13165e45fc22f867929c222421eec433084a10dc1f984d50dea4c54aaf8c7084bb029c1ed814b0f3601c424984a30ece08240858357086610941f995bb04ba0f74032845b09aa1bd43568ad916de45fc1e0863f21591ab63a386d317621ab49d78bab1036285445890ef16991d1e38b872f1b42229c22f8895176245fc57a46f582e605dc0ca8e0689ab0cd41968af515b22b4450a94e90cf22bc222dcacf166a2cc48bf87130da63e72053c209079205241e4807109260d9480c810b00fe28040388435086601fc07d81070792135424983db02961e6c3b382090216109421b83f3014e56ec2c788ac814f029c22d8a0516d21ab622f8679275e20749d4445b82e605dc604414b8f3601c424987670216109421b83f307920d945b88bb302962bcc80c8bad0cf253a20a5c07107e610dc104810b0ece0f6c2128b710f362ecc0a587f506ae2ebc2198b3309260f2419a83c10c7e0524032828b04ba0984add86fd17590f6e1ed807107e6109421a835702161d9c54087470e2e1cbc3698aa687b701c41f98437084a10d4219835702161d9c3cd8a81114e228445488951032221422d82790d5a1d1c38b917f07b629ac50a8a110de91d1e038810b086a10dc55446f5866a45fc55c8abd0cf21aaa356ca5d22fe297a22dc8a1103201c41f98425086a042c3cd8a8108b60f240388435041213540a4807f1305116e5f68a4e87b7116c1ed414b8e32206486a81a3275e53640a58ac689ab021426a414b829616245cf435780e21be4219842506ae3f2a311c46b0ec117a62338a3f2771163e27d866c8b1b11ac3cc84b6870300dc1c040a78066029a2a9c2cf00050d5e249845d2b7505a61ab81692b751346268845d06ad134621b87a487d7557c1f592ac88bb08841634423896e101e23382c487bb0824928438185222eda0b4d59f02d10bb601990fa84d30bb46ff817d1da505a637c86ff0b1a31fc69a826902d10bb60b981771c210b060388437086619a215acd4d1c5e0a0470b426984d20ad40a689870efe263215ac9df0efe276a134c9970efe266a0b4c98b13ba05344cc40c989f619ba03cc9950cdd01c61e4816900e20324085807929ca041c07d83a1095e086c1028269059109c6461832f117d09a61d083a904e223349dc41a388ba0f7203cc3c902d201c41d084af040a042c50183c902d201c41d084af0412042c10289fd0afa05a403883c9074228e4257407180e218aca6a8071020603ec2038169034601e211dca450582299452b83290151068e31583c9056241ec03e8077010a08dc057c8e9004501e60388103080e2fac1e48079015e29da03cc407020601c4508862b17d60f2403c83810d6e188c525862480f3101c08180712796284403c80710c56308c1d28beb06ae05a4064810b0792068c4d489910bda12e4268869083471e9457d84b480f301c4081840717d605a41e494e504d202bc0d1899d17d6101c0818071079253940b480af00f2068e083862b046e41ec03b8085135a264a03ccbeb1846101c0818071079253940b48269015e4f2c03c846906ae2ed40d1898a815f18ac1248a11212e17a4525862280f30f24a7280710206101c611846908a22fac1ab810b04761ab403c8aa50c7e09245234079947a2af45358ab70b1e4ccc12487770cfe1d1c52e8a4d116a0cb412f880080e30f2403886eb00f21e7c385407982d201c413480af0206101c6118469074a2fac1ab836505da443415a842300f2431c072442387920524085808100fe2a8c0728bc30846431c8ce85cb1fd91266301865687bf19fc9db42ed82d2040c203810b0fb612d2134c2090f4212d211dc6d5154d01c6038835704d205a411d81410f4a12d211dc1030216101c808898480f316242a98a3680e30f241768103080e308c1d283570192042c1b286e529a608ec385910d0292264403880791305)))) (q (q (ReplayFast.packedGroup 6 0x2abc73b82cd253e39ca557c24d12062a9473a85e7032a3772555ca950cd92a9612684fb0cda093427d84bf004212f461d8c39154a39fc3358601238a1b3a552c24d004246dc31584bb1cf212fc5528e80849b093416e8e74849b2aac1268aaf1d012a963108aa4955f1a7c73d4aab897a24ac553c6e90a7509361738c3b18722a745538ddd049a39cc55590c11cfd2aae27d86670a0612fc25e84ff0c021b3c898874b05761c9a554c7310e6e4532126ce7709f624dc33385f1049a244420c8b8e954f0ba42c74aa58c1624ca551c77d12692a7673b8e830e563a0c54e82dd004246dc73d869b1d012a767418e771cea12d423f8936952b1cd439e914c845f00ac117431784420c5c1614a8d940a49ea544c2e90a520c7c16182c500320084065816113bd2a1e17485070cde3f1c8f2946906362a0e0c4865a824709f401481229503033c5f44a7f8a0e00e40c494ad149e039a535c3a107260ada533d08506865532431c66d0cd61ca42f8886294cb0b2c82848758a2221d252fc8351066412c428951f0afd2976897939b0b05293e17a90fa949b14448fb93ed00024de2525c0291fa1291e2dc8565286d29164298b089487003c51ec52529a220ba51cc2cf21c528d63a086909467015c271808c942b1a9498d80a8940f0c7c92c4a0580821444015923a8b4314cc2d0857894074e0c3364a0183124d3a4efc5070a091d7e3cc875e93bb0f3413382ae9307099c4c182b693b720bc4198a2d10a216d4a1049a9825e057a16fc3e905bd179e16882cf0596179c4d48f1d1e42276ca07895302da322c92086010bf61b3c1f482c7003a4ad461949db8be2276c1f3857501f2588a4edc5f118662e3a4d4c6030be226a479f945f171e026413449a98d4a17c4048945f0ffb1ff408e499d8a8a13824c7cc3b2276326a2f3c2cf064e179c4228f2087d70f9c163822307d5179e1688c4b064e2114048434f8db2179a08ec9a9069e0474764899d131e3b1a4cec9a9133a519476949ada8d247942838fc70c0611b432d866e93532674769834f059604747648df1059e0b447638ecb043a180c60a499d823a3b243528ece931f0b344c7426d84da0c924cdd46907d208748f28c4b207a0de42f8947304ce2e3c079907b02da432a4c7c1951d952616015922125090d3e1a78ece93070e4c192481180c2187c26e434f869e3b4c08e86a51d911ebe2b29227082615fa1a7c34f280637c21a7c34f28ca3b1a1a7cecf023a3b243d78df1297e1f243e0834f1daa260c7668fff1ae602b44088e5e93071ebc6f8802d0a163be23d7c34f1daa047476487af1d9a446c7ff82fd1ae6204472f8041015a1f44a0b4811869e2fd476a47af8a160d3c76a811d1d921ebc72f8529264e35cc81b87bd0f821a9c41d88511dae5174304868b0ea22c2476847af8062141c1a78ed5102254021a7cecf023a1a7c764412380823dc208ec11d069e3b1c76781231ae6035472f85112a6620cc42893ec869f0d3c6f88ecf024635cc4c78a7c869f048c98d8d7283d314a40f44123824637c41a787af1d8d20464179127135253421a7c1231be23b3c89a8e5f00822044a0b82fd069d20460918df10a0e00ac3e9883118d10d3e1a781231be20bd41618219265a04721a7c1231be20bd42838ecf005644d472f80410f5e3b1c66887d5282e0bf416182c524a619b400985f1263a131432d883908ca1f0c1a783508f5f0bd4283913328d24794183865b0cd90efe023951900d1048e4c18ece823b3b4c6318c651d9e266c6b98985133a37c489a82db1cbe025428880410a0e4ae4335866d00563b1c2f893830246131410c882f107220cc80f87af0f86214405a9417023a4a145848461077e09ec40849a98a4a3b424cececf133635cc01389851d96013c8e88ec705a63ef24cdd31b14fa37c24c2c985032a37c24c2c0991da657ec7638029130a430c8f5498fa9e61a5c76a4985930a3b246f8802f130647dc85d80d51cbd26166f88327108b00bc4228985131d262ea5982e7262926168f3883310a220e43e7802f130652fc34f86a523ee500c5848f231eb252f44c548458b9626448f388390f9e00bc04c884501ca43a4667850f02da2614a5f962f1daa4a6c76348458b9626440178983108a36247648d1723ee39d24c8c02f186921168f388390f9e00bc4c185cb297e1a7c3528ccf23ee2f340b6898b108a2644763498b9abe39cc6df8e7e93070264032961f0a2226744cd80e9130626a44c58e7493532674b0f851113364a6c4c1499dac3e1444287850d004e172c7408f59199e05b40bb806f1da9266e4cd862b009e266cb0f850b0a1a06ec7a382dd249e070444b81771d99266ea79961f0a1201942e5809905ba0c2cb129053058623a400c82210bda266cb0e80e106c1266e4cd84ef2b0a04b42a7852f170d266e2d29584933313bca1a49978e6a1b3a4c8c84525363b524c5c0270b9602644c5889721d24cec0b684f1106a500c352904b059615fc39486690c0639fc42282689317009c44b90e9030205dc286800f28be3b424c1c0651306009c4c58119131f321c798498b823239d444b816d02ee26160378ec8930702640748e73004e225c874816d186614344228f2292a71a9400148e98bbe22942f148ad92ee0ce44c048a9807a30aa453c4650f4210ac25948a18f224e7a40ec3d10e11) (q (ReplayFast.packedGroup 6 0x17e46ad801b197a05048e58e2500622edc28184ff25ce37bc4ed84c2976f13ec25d8e49245a37222fcc4bb00ca17e25dad3ff1a8501c60388bb3897617e627388ca80e301c465e81410036472c36a8f8880e332f400d84bb00e205048e5813f8daa3e02038ccbd119613ec28585f900e2235c32690da80e3232c65e850b0bf2021445f813f0c561b54a0182d10666073c464807111891b5616794028bf3232c31580150036021c45c86510ca6192c46988d711aa179436a83c30de6226443385f9059e15748714bb1897613925d7cd33064e12f459a8af3156d2eb6352869f1ff92eae7fa86991fed2e8e3e1962c929f25344a784bd097615742ab88e32862252a5d0c29d05e6315a5cfc28121692a2e1cb90ce8ecb015c3b24915922a0fd42068a8a973b0664acb4b9190662144a104b8d8ba234da5c5c513009a068405a85c3a5f245720a7c5c3029d2dbe08995b1021d223601e837905ee06448a545d78c0617c472685d71bd6130441988512a15175e30185f1016239342e584c1106a20cc82588510bae355c1328e2f111a3844584936f1ca613c42c0816d00de09a2446cc27184a051c42bc69f1cb1175e72684c1106a412c41988510bae396c2e58065005613bc42b8e110c5e2db46678e532a2a315242bc02b0b9650a409b8e4510ae14f4a1a45d7984e309434d8e590bae38440a38d5700562dbc17b86a7025638ba2ebc5cb03aa2c242eb8e5309e222342c08e3b28fe09a25c3c17f22812de62ff86050c06504c3364b7181e62bca5b7ce3b0e561b2472995151bfe3154a444b6d80560e221b5c36b01f251ca364c5650d912da635082e496bf09cc84b868a96a31bf437c9404969b507c2624b4b8f3e20725a2c5cb170d2d062b8947296772d044d249af935e2cfc3b88b3a968727d431a89a4968318fc4fb4b359a060b4417249af8eee1e245a1499f935e267a595c4bf23a9189e313875b0a4a1a42577d5132c56210a550c64129a91d261de874921562cba515c467068a277610291428f1b0e4c1ca839107320e5c9f046d7a2ee0074aa8408f854200dc0478f750792094207ac05301e91ab6298853a86df119c1a084b6850b1b6c113836f27320a122cec34113b91146840866888170dbc356900886e31e1419c848483e704b42ce41e3a48e165a084d089112103f65d180fd16be2e6c084810b171503f65c58ba317362de43c6855d1456102c36b83bd01fa04141b88aa11016078c0f940fd97462de45cd855d1456102c36b83bd06e2202c41380fd03c6041455040fd96f21574515840b0f1a0ef4243845108aa114c5a58b6d06ce03f41e98aef05760ccc595440b88162a842ae8a2b020a2e2a599cc3704b52cc621f8b5094db0f341a384b08213157451540fd929215742ab8b8b14562e4487986ff024a14bc08480fd25aa0eb45369358965f11542424b21878a10cc257428586520a1258fd2d509c12c768f980ca876b0ed4a754b13840a40aa588c3c5086612c2139c68b04e61a4257ad62509712ae62f68625097e008a557c5650a2202542e9935d0f7219dc33a80b9298a165a528c5d51a6d291655c8aae933721b4522437d86fa35f24c1c98323c91b262dd945a8c5f1cec1bc82f728f90df685d81811af20b9c57a81811af22f645eb8b1106fa1ae4364862f1aee2c4c4cd86068c5f1284b07437d82da06046bc8af50c5e2c445ec8bd706fa17ec30086cf162635dc25080d7089634bc658835907ca0a5c5284b13830235e457a8b110c0635d42f882cf23510df601785f1098a20e43e78b1d163e0df4302935b162635d258fcbd917ae1b3c16f8606963b20e43e785eb0bfe35d4a5f94fd1aed2c4ea5f8d76962318bc3344aff836e084257dc3792bfa2a92317c73b1b0a2f645eb83170d4e35dc639862f07c2050a317d4fd18e6007400983e10c5d2bde2f8908c95eb06046bc8af51aea00b48fb8d5c95eb0de417b8af51b0a1ceca3e4af58d421a9c6c095fb1aed2bce16f947295e314442878e6e95c712946634adf8362341256cc2ef24e92b4637f86fd09b11e065dd8bbd0f022dfa567c39707260742563c65f0a092ae655c8b1f0ed22c7255cc7750ede2d02557cb4516421e045a14a9d8e760b9c3364a65878a0f3412b447f88ca119c164424d94ca17c423f8ddd049a13ec61d8c390cd6199c21d8aa9096a013c17785f51ce5299673d8a6508fe37741268c3b18722a545548e83096a1a840274a6588fe377401784c510721f3c27d92b70cd911fe1748195002a13ec055824d097e12f427f8c3b187211fc5548e83096a0d1473d866b0dce1b3c34d871b0d223a0223fcab91539093673d8021049a39d453282dd236e3a0427d84bd187630e434d8c5711023a0a126c24d0d4a39fa126c24d155e29947398031098a20e43e794bf1bba30ec61c8ac71cee11fc74184fb097a0ba44404ac7955e29947398031098a20e43e794bf1bba30ec61c8ac5952a0bec2c74aaf94ca39cc2fa85f1049a13ec61d8c390cd6199c54a8aa91cee3a0c23f8e75009e0bd46ee4a65955e2b141708ddd005e2992562caaf0c0639fc55c8e830d4239ea55cc4fb187630e4554866c955f093461c8c3b156e39dc55c82ef1cea2abc23f8e82957313ec3354ab7952a0bdc0644aaf987630e455482e301912a9617b8c14849b13ec27f8c3b187209344818aa51cea) (ReplayFast.packedGroup 6 0x3e224aac0c9125f00bc8d941db896a076a496d0b911a90dbe1e6836e8aaf25142ab893c920723842ae8944919f12f425d88d70aba155c45c9431119d03260ae80711c2a173c04f8071097a178c4a6853b0dd21bb4064409f85ce027a47cd01f107658c246fc6330c6a23f231bc8332a6509361358628813f027c165824d0c6e0b74172424d82ba01c4a018e14813f093468182cb11be027ca0c87c5107623e450e82e491f301c425d8f4d09fe035428a8d971ec223e47e9409f849a237c681817b0596027a47cc6092399027e04f87c9106600bc26285f1013e1f1c42787cb209613ec2e9928318a5237e038815d049a12ec70a8e4911be03549c38d5a91bf057412680711c2a340c17284b508fa17642f1892e8c6f340c0ae8071064e11f425a80e51191093668180711eaa0b2c0ae8e51005e05ec05087c9106605748f38e5082bb057417a819509f60084335866d0dce471439f415d85d20b940ae8d311a6601c47aa84fb09fe065468184b508fa240c1668bba83bf23e431f896282bb0574172801514c2034417a931b097609340ef8eb51ae200ac31b883310a250a20efc15d05ca4c6c17a801514c2034412684bb0a22077c6e4802b0c6e20bc41c8833203e1f0c4288bc483bf14440ae82e526360bd400a8a6101a2093452781df0c6e00ac0c48d8519de50a20efc04d24e2140c27f882f107220cc4ed901f0f8621446ea933d2842077c7ea463782ba0b9417a84fb24f5093603884fb1b2e0934015927b00e212ec7a6850309fe449c4ed8f5a877f24d446f855b125905760ae869f027e1a94193807100ea12ec5628d03096a0c3423e88c912520efc274800301060be4479833512050efe038832700ea1a7c09f8ac5096a340c352830d08fa24a417484fb0cd6240c328833511e50c365728f5e82bb0ba434f813f00e201d411284fb004212f462b866b0cda471485b413f89fe2ed2038c4fb00e20c3417283bf027e033c06c8ebd18be31846b886a51d8651945628e911a0609f4166815d045d04fe09f8c2f061a30c431b82e51ca21a9472d8603156e13ec27f929e8c6f04fc03884bb077e37bc0698d5b061a3944724850b05ca13fc71290370f7a20ec34f945d25b639721dfc30d05ca01c425d83bf0c5618dc06c84e912aa0acc4c2827f11e926163528f8892ab01c417c8fc7120a06140c981ff1a0624a41fb8411081224744a393a7122518de1df830d05ca04fc3528e50877f04fc1df89550c6e4d9c7124637897604fc4aa8e490c6e397472d80b1061a01c40718c31185e0a9427d8021002a13fc2eb8ab704ae3dcc850866692ab0efc18682e500e203644aa89851357281499d49859b4a51946eb4955877e0c34172813f09f600c44aa8985176d25564aa803100e203641df8637061a0b9427d8dd9130b0ba45464955806213ec27f94d1105e54021dfc637061a0b9409f807109fe12ec7ef8e511fee03646e8802b12aa3e2413e83be92ab01c409f8e5101b2374401584bb1fbe52a43e987d510621f0426292850be209e409f910f1ca118de18682e524560c34172813f00e21a7c6e880d91ca10c3609f807109f6037406f80d71ca2356c6f78c0d005631a209fc071097600bc09f80b1061a037c02789550a2218dc6e4804125a2574c9008f808c6f255425d8071061a037c09f80b1009e18ac274802f09fe1a5c4c286371bb25344417863b098918de31591fb059618dc62b4985897601c418680df027e02c4027862b09d212fc27f88f521720d0c4a1868f0c5a26146ec4955897601c418680df027e02c4027862b09d200bc27f8fdf1ba24b447c482ef0c6e4a1481a87bd29a23fda31bc62b005e008400a8279178e095484c85f1128a131431b95ea8c634c1c4d58631171d0c36186813f05ca00bc2619403105e0cb4517442fa08e3f7a186c4bb1fbe411c09fc4bb085e0c34172813f061a10bc27d895519963324a0182cb15562cd24aac07112aa034c18682e5005e006c95182cf1ba2142c34f90e11bb2441481f4955861a0b9421784fb18be318474882cf235217c43338a95143a340a186c42f013201c425d80df01ae35c41868eb51d22011c959442f80e2008400a84bb085e3f7c6988ebd01a6035c94d8dd105ca2eac1718baf0c0655c4950442f813201c421780d729e63094186442f89f610bc171926f235110be17282cb166a0084163842f0c060ffc16f84bd28e61a946a0442f89f6008400a842f04b1118e04d92cb0f8901c603882e509f6005498c8bed26be12ec2318bed1cb601c41728015003632fc14e8e25184654ca231cbed12aa01c41728015003612ec0178beb26be32fc06a8463053a309434b8ba11fd63e4c6818db9229d309634b8ec497d72fb4038845f05ca4d7c27f93ff097e005400d84bb197e4a1c85c8bea984712ec7248bed1cb601c4172801b105e20ec6118def01aa44546ad87b11cb9308e6068954982713ec1798aaa97db01c4172801500362fb45d94c0d8976392428184ff224e276c72b4bed85564b0a5f5c68f067a315a4aac4bb12aa2fa63158cb492ab12ec7ef89551ca201c417284bd003629f402784e7270256247f84bd79a0634cc27d84ff05a62eee94f8f8892ab01c417284fb002a4c62038c4fb00e2255483c8e5092ab13ec83c80710bf22edc25e84bb1776395c2a685bf0a8217744aa4bbb80e2))) (q (ReplayFast.packedGroup 6 0x15644a6412d8a0612f427f84bb0a9a154409685ae87831b6c3698918873f11b4a34438d84ce33a219ec021002a006c00f833c8213235c46383bd0de6114c1fd8108867b233c46840c9819201f449b428b89f60e7c130c2450cd908a6114826105562eca143c62b00fa1d9c25f84bb0caa18a433886aa84c34d7c25d84bf045242e446a829d04c218cc31688d7073e234a130c0d5045212ec25f90b909f6098419e866c84c3235400a84ff11861a3c33d804f14c23962114c327117e2364114822b91ae45fc31f889121aa08ac2fc828a845701f43b384bf09760e3412f82610782230c46a88db201a19c49d44229864e28bc5d9862b117e005400d80650116193432388d311aa1b64143822904562304462842d044a534a216c433085a232446383b908a620aa143d397050d0f0625f84bb04be0984461900f11a90a2e1e0828a8ff30ee43fc882910122044492828b8516429c8bf480987722022408c3b9071a09841b883fb12451fe644a87f922fe0a2c13089669013114c1fd8370900718ac03e8767097e12ec806867106be1d123fbc45307f612121cfc4bf121d0cfe1cf833e820f11ac08342e185c226b23d9c5072a411d7e2088b388e171de45e04687805e13122f2c0392a7d16361a18e2088731b7c5a5442f8a42204203ec72900f9102eaf495da8767145c7cc434789fa330202dc05b22b10cfe1cb95d0851b0a94adf428982e6458a142c5eb0d0d07f60bf94f883472b547e2415d93aa4a1a04fc4bf09763a3203ec0710efa05740388aad03fa0a34235807d0346243414484b5096e0fcc1ca83af079a0f1447f8919067e0d1c1428065120e027c17d80e8867f12fc25d862b11be18944b3428983fa235c0d1815d0393008419f41a383fa05740d1834511ad068e0fe815d00e22ab4146846b0df601f425a84b70722068c032809f158a03a20d1c1fd02ba01c4556828d08d601f425b83c512321b6c25d84bf201e259c1e688ff04c20f3c47288df075e12d41f98a8b003e0a2411389072986109c47589250e2e0ed44048819034623bc04f80bf03910d1e0fe815d00e22ab4146846b00fa12dc1e28919079e23941e688ff075e12d41f9832f04be0a2c3fb880b07690cfe1a582c2851b1df44b641fd82ba0f4437c807d155a12fc25d81fd085e12cc1cd83a108d6119454a914d1f96246c49386290da21b84200894920ce0a320fec15d07a201f4556802107e607f45d890670c8e19347e5870b0da21ad4146846b0b1a58243af428d920225a44b2891b076608ac20541fd955a252403e815d07a2163437c87b282bb0a34064815d12221b6c03889291762419c326862b0c8e23cc4988933076608ac13085e5272a1a7443d41db834a04720aecfcb051901f603e80c903b6200c495407d83b601f41018803003e0054104811080fb076c5568503097a13fc25d807d07460e6c235846908ca041c2488961124e23c42d786e50aaa246c4ac84011f7d01f60ae81db07a212c401081fd058e10a4010807d155507f60ae81db07a212c421c8b11155505760388aad156e12540ed83d102ba4ef43af415d92120cfc55f8071155a2adc25081db0a06008400a801b09fe007c25d9017102611c40d79053236e05941a5834703fa021c0ae864709d12ade3c1896083b7076c3be8070926b11941e284250961076e03880c9126a2b940ed4aad80e22ab455b4ae58416235a083c503074a11940834ab78ee21dac4b54aad80e2200c3b58950819311e403880c9156e2544401c4bd15591f9e3f3880295af1ba425e853a92ab12f425d8954956f1e140384aad8dc614ea555c071002a007c087811704120f5c0ed4aa3886e413a54ac4ff151b119cb244909804246da483c9090efa241a0efcaad03bd28be00a801b097632fc9af4387864a0b0a146c0c900e10a1e1468387050d288627d8666940b005400f811493b710fcb03498589f6193c333495d85ce163a46ec55b11b923fe4ae88fe92c71c7c851495d8efa23f24adc39520d925562cd854c92731bec38d914c8feb0ec43fa490f8dc2181a486c90d0efa243a3d9c32708be304a217c50307a22b5c25941db83b6256c3be895c83b71e0c3c4896a82bb24fc3c18946827f04fc3bc878b12d904fe49c8771126903260648aa3126d03263c5878512d5027e46b877d11b101c6064802f013e13ec33585f10f66032409f82e500e2027c27d866b0c0619b401794bf013a33246658a95166904fe03880c90c560084a7e804e80e310bc0ae80711ab600ac72d8c31185e12ec4aa809f09f612f427f866b0cda315c2f894730e362d7c5a68e5c80e304fc04f807109f6258c7af8d3f1a822aac0ed4963885e04fc172802f12aa027c27d866b0cda17c426288390f9e1f0ca0c9173166a2ffc5fe8a94827f0c9c22f8963085e027c017895509f619ac2f884c5105e20ec09f87b10d2e374209fc09f18ae13ec27f813e92c7255421780711fea3d7c5768dd6827f04fc609929e92ab12ec0ae8e49005e01c47a68d1d1a36027c4b18a951a0605ec9c48b8f14423f7a217c4bb02ba255472480711e9a10bc0ed8d1d1a36027c27d8aaa92c7027c2c7442f8976255406a8eb502ba10bc72441db966a0b9404f807103b6340a4aac09f097603244aa8d331a62258c17280d5009e18ac272890518262f5a4b1c9550192500c69882cf175e) (q (ReplayFast.packedGroup 6 0x12fc25d86710cf240344a142618eee01c43cf84bf097a13fc114873327fe337a114c0771456240a0e4c12d1292042c49f877700e213fc0a5890b0d2219fc66f8aa88297052c03b41698f2a24e403886df0f1225120a5c34502d104b64a3807d025a1e64085893f1206052c25d90f3127505a60e480768297251c03e812d0f32042c0a5412d8216140c27f812d0b5224f40b48943129224fc2c5807709fe1a2c33c8fef0ab2176447082051eb105a609684fb029608a432086668297155c49f410b829605a44a28261077a0f0c1db88e11226042c49d43bd928a25243b8807106e201dc1de8929069a082c3d083cd128e1b4c38986f31122224c86a885b21de242c23384af07e61cba1dec94512921dc4038847909161e9a1dac34323bd0d7e1fa83f712262cc44824261829605a44a2837106be1d9c3c9879b128e24a436983bd0de6224c44d880b213e104c13083c707a6244c470840d0769104e03b832706920d0c482890b08222cba1b8c4bf097618ac31990b9128509860b4894502960d7c3cd8929077a1e4c4a386d30ece24ec130862b0de62264442837102d225140a5835f0f26251c369879b12520ef43b3862b0de6224c42d84bf097a1bb4845891d0e2e0fec3974261928e1b4c27d84bf097642e44a186330de6224444c887910ce104c4a086ed04c2181a209c4bb097e42e44a187032012242c112959286e312fc25d862b0caa403c126890b0ce20cc4355435f80ee01c43c58929069a082c1e6909c82d305a44a4879700fa10cc4a3416982960f540b489470f3a40ca0b4c14b013e250c33c85b50e5201f43b5871305161e8c4a089290db218b422c93a9116222d442c885b110a402439786a90062104c667414b91ea05a44a2814b128e01f43b387a30f2e24a44a4833908b20dc411489430cf218d41af93a886e305a44a2814b128e01f43d189290f2e252422c871311ea0ce41dc8767090a0dc441290d521de1d1448586791006250a242c8f50296251c0b4894500fa1e8c49487971292116424289130e0a0fcc044448587721b6c206909506e1052e0b4894500ee00843ce8071086625243bc892904160f440a588a7059105a647a807700420054380863f090a19744a0853b128e05a4038878b0ee224a44a4820b08d62a8c48982571b6505a63b3879329e22524114889102d2250a29dc4fb25051216242807700e201f43c58771128e24a44a486e7041611ac49c839108be0c9c25b448591ea1d9c24289290f421e6c4a389490da645fc38988911126435442d90ef1216119c03b8345128e1cbc4a38077041613ec01080150036007c1f989dd166e02341e280e91226106433680a5015d121647a863f0672117c24289470f26252455484ff0dfa4ffcb208d3b0cf2250a245cad71275121623c8701097e12f4394917f0f4e226c84f8809123a422c376893a88ab12f4376853a88671b7c49c8391299110b61b286eb0d9d100638d86df24ed0f060968ad708590a1e22f8aa884e31ba449c407780ee12f455388cc845712fc25e83c103be1bf411486e7211d08a625f84bb0452188203bc28700ed05a643c86790ded01de03b822a811313ec33393330cd901de03b88bf02d201dc04483c509f60cd446084332666199a0b4c8d900fa1d9c14384550c56235c4628169090a01dc45f8335118209c446288d908020aec4634209841240aa242c287045701dc45f822b11b1115603b8a2e88a700bc98743c191be23ec31f8966850f01dc51082870dc2005400d808b010e1934570428794424d7c32688ca8453005400d84ff003e12ec1398ab90d15022645f8339119101de27d86670cda257403b83c7266501de14384fb0cda0aec46c84fb0cce0a2c1e08077050e01f43d384bb097e403c0444109897e12f41b295d48113235c46a863300fa1d9c08488c880ef0a1c133822908a60f34158862b0b3a119c46c807d0ece13ec00a801b0cce19b44c2865111ae022403b88c508aa0fcc2138fa70e2e231a22ac46700363aac257445391b201f43b384bf09760894510828b048a092446b88c1118a105c0e7862b0c6624b219ec6f90df61e9a143c4ff050e1a44126822911b2236c46188d500fa1dac87788b310fa225438188d305161e9c3d288d70da618cc37988ab0786231445c83650dde08242c7810716410a2e327828a850f0cf423580c90eaa114c3cb88d9050e2322229c6fb067a0e6c25f84bd08d603243a786cf0a9a236219ec8d900fa114c3cd87990679093625f84bb0499114e46c807d0452008400a801b09fe007c46488c30662122c2298287013e1e5c34788d511a219ec7d685c71f650a1e461833108aa01f43b384bf09fe12ec46b86d3077a1214347826b0c4a18ac32586450de650241434485877a1b4c03e876724fa231c1fd882b090a234c4149107112a235431986f288a72324198845f00fa1bec25f8015097a006c3a686cf0a9a167c45e84531766076404488bb020a2332245c8c311920cc422f88d900fa122c22988ca8a9b01f43d686e31199122e46188c90662115403e84ff003608a40108015003e122c3d688d1013e1a3c46a867b1f5a16e47d9448b80fa1d9c25d879711ae1b4c1de848b105222545f486f288a71bec00d801f097613942738453234a02142cf859b0261114e25d87ad0ca613921cbc397074e0ada216c8e31296) (ReplayFast.packedGroup 6 0xba48af816d08aa110478d856b087d1166ab08f1e888301d420c803305d2457c2208455802a4794a34821d22ee11b48c183250d7a0e9ca3d80ff279d110608e856b0066457c0b6843f0d3e3c9a21fc031084909b6163847304d9106689a841882b3005494885071f6a05648dc4419883210ee0ca8a888867005428390391b222c24427883103123f1c6c38031098510b62b285b90b0510962e593d688334c9c09a957d1b11030600a803b23ca51a410e8a87018202f44ef80230e4a105629b94728827405c82243f39e7a383a1efc6fd2c0907a629480d127fe07a21e1d1cf078317b4a7e43bf907a274c42143bdab6e04721dcc795273d0ede3a88b5e87374c3458e406580560194427884d106220ec262919b1fa50dc628392b886cf5444709435f908a381a09ad1bd02690a2e2f884c511f220ba143c603150d04e69b28b08826b04d4705828706be0a2c78f802928060b4c79c9179023a430c9e24135850e0d7c338832705163c7c0148c99192e0d9c73c85110082172ca85942f109a214409c8135203e1f0405a80b700d2118413d87fe86cf44d41af428786be3d2c1438b151cf10d7e1458f1f1e5a09f4032835f1c1603a42f392bf007e010473c869f25d63d2a1afc50705163c7c796827d0d4e3d346498f39059a08bc2f886670e52172c52f933a857b1a947a4428b857a53cc1458f4906971a5c7a5433d954a076481e428b857a0a2c70582ef0c560a7c8d888050c06013c93a82871e960c54348835108d61e5455142bd85160aee4228e0a85631cc4944428b85162c5489a8e78851701941588f490c060a2a158c6a51e590a2e8388a8701cd0a1e3389135177e009cad3427181aa31246ca426f8a4a58920f0c0d3239507661358645212d075e0eb81e103ba076450f42638dda45d20e8c01501e200e40b291fd03a20af491b42618ede1dd450b424d883210544de4233878e092453b422b9a0602a4353809084131e2c3a441df802a09bc13a8022839f190484b41c9802a519a0b4c3b5255504fe9e59097280904260be90ed0239032600b93d32375022692b8fb105060a047b4407d881a053203bc2c3210a4b7a038c2e30cdd00860d08aae803f16e4659401b8a1650849b684ce802b008427d8667097e005437684bd003e422c09f862b004201f406484bb0036073c27386510c9a190c03287ad12aa01c40848077011223f2084c07d077d01de19c87f880e300840e4401f827e008403e80c900e21e9a00ac02100fa032419e813f003619343d687a702d204243a6801b039e01dc00a801f022208042ef41698036073c502414b8a1e1444754413f8976139400d408991ba23da03ec07d004213ec22a866680fb0084044846b027e052c0b4879b0412255403e81c992ae25ac2ad88e682d3253c09fc08900421e6403e8950820f11ac1e887990965027e133868e811312ec00d84e5011201dc010801b039e082c27d8015003e199c33686010696041c59081148113006c03b81c9129e008400a801f022a1be428183650dca4534393842507a2005400f8089022901c6326801a8043006c03b84bb02d2008404f83c08043006c00a801f039e2b5c0888071049a0d9401083991551008603b824d2c320084052843f040201c4598836509764ccc0ef813f155108a65df8e4f0fc2390209fc2331956349c6898b05184d01c6126801b2c32008456b81cf013e01dc00a801f00e204441008229027d008600f80210036073c00a8ad702210086126810d00421e8449580210f3a093403b8201088205b41b2801b00ee13ec25d8aa90cd60e642f88a77171e180c12484e9045632ac67e85d708fa036c66d424d8036073c00a801f15ae0452114c43b285500860108076813f027c3f18270839f01dc0e4c4bb02d1027e00d80770976027c0b4c08109cd027e00f86fb0e36027c0b4418d87fe32e20b4c0150229053636d87f50f6e1cba096d19f0121042e0c68a84820f0e6c08340af85fe00bc676409f897e12f421640218402178a00dc12d1252042c49f807709fe1e3c038801b0f5225243d5845900420ce4198833711ea242c482809f076e0aec598868b123a244c2c6871906be0ec4476874503c2435a010c10b127e04b4494878f00e2006c3d495e9050d006e096810b127e24a43c780712bd213ec25f8021002a12f400d801f029a251c3d681c902d2199c14586e111ea422c36783b9123a1c441fd87f7104e216c39786db127615f4489810d015d05a60a6812d021624fc494878f00e21eb427d8168839304b4085893f12521e3c03887ad09f6117c0b4c33911ea0a2c333414d82d2117c193814c82d304b4494810b127e1e3c03895e915510536085893f025a24a43c780710f22251425f84bb06ca0d9c1c8839d08be244c48e833906620cdc1fa88f5121624141b8900f039e089415886610ca904b6085893f00ee008400a801b003e04b40a581c908d61e54038816906ce0e4422f891d096e12c435381f503fe248463c88ed029a02ba0e4c949029604b4085893f00ee1ddc038879f128a1cec0e4839b13ba157447041c9825a2524085893f0eee01c43cf894509fe0724114890b0d2219fc197832d11ea24141b8824d1662250c48982631156224443c90d50c221abc1ef4229825a042c49f877700e21cec3cf8228839304b44a4810b127e052c0e48261076f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38bc9c394951aad1156032828706e2007c6df85d708aa1a7cb0d93871a9911569c38d5886e31e7c1b88075078e4c6c7e382f9007606540c48454878f007c3a48d6c86e336fc838837101cd0a1e032828700ea175c3cf879b1b7e2f441e347b790d643a21e3c03d043a51a48f282e304b211b412a83c704b601642fc479785ee5122143c0750f3e0a1c30e87968f4700ac644479fa70e007a3cec17f294d1e6e61384331aad1e5e5fb80c120e11c4638882e5090202a23c7c3950c891dd601f835a8e9b05cc45b4727a7223da2380c5250b161c02267c74502c9019603284cf0e4e000c00f94290062439a393c727003d1d1600893568e4f0aac06a931b0a165584a14884d1076213c41885d31bbe01346599271101a4fc4a1284c10332387c6f986090a7a17c42b982dd2966195c93a8669080216ca267c01f00ca1d1426787268de320ec6ef90290de1133e03287450a16007ca1484e7099e55846a547458e8a0bc400147458a0e142c00f942909ce44d42678745144e1d32267c8510f82011c01591f1099d1d36a14803125151d264068a7f1b011d1e53f8d5c8e8b35844068a7f1ae9133e427884d106220ec262902d099d1cce292858d0e0107a628382f501a207a442a472f8aca15042c984cb0e82182434547278006292c6ab471d987e066c3eb87ed29051ba672c869f1c5d1b5e0bf8a5080cb142c00f80650ba650a4426883b0dae43a40008031003640a43048e1f0a4a5344347831f1bbd1b5e0ca8507003e50a4426883b109e20c489785d30a1643a400080310982550481486e902fe003c2be8eda80cb142c03286d3aac2000a032c0650a16007c36995611c461a7c70b46d3a852213c897850b0da655842e995410dad1b4e17893270da50196285801f00ca55849c38d9880cb007ca14850b00ca558434f8da280cb21443e08047005647c403247198bc612d45b9871188fa4892382c31f05851c0e3f794828e0314949ff90410a091b6601c86d88def1a7c6a646f39bbe013493886f1a9a2149470f46ef8dda160c2b1856b0a0a1494a928e6a8ddb05fc60146e98be257fc2d646e585ce512236dc17f02e635e236cc43b0bcb039c77b43c98bca45c41e494e48daf280476c46d38d3e3a3c4068a011dc51abe39495248ccb025c9b1434b8be204d6174946f24ea190200fc2bb069653cc00f8f1f0516007c705802d069604d46c682bb01aa39e428885cb2a16438442782d30f8e3ce45e6866486971abc00f834a8d5f007c1458e0b026a363453e82ba8d5714942c542bb8516007c15d467b8aca0d6a332d1790239194e17987350cd9193e0cc941c81eb14942824015802a03d2326c015158d192e00a92368c8f00544004645802a4f3a321c0150e8d04be00a812e8c8300544ef4635802a199208fc015023d18a600a8e928c4300547da4611802a49b22fcc015115116be00a93048b3b0054a67458f802a44222c6c0150e39162e00a91528afb005481c455d802a404a282c0150a09008e00a80228aaf05dc08e43e98ea2177a164c01505ce2a742948fb5063e3ddc16282c307d2088c2f686cf0d2615bc0e44161802a01442948fb5063e462c0b082c90aa317b4347454d9c221a94703401f925e007a281c2f3207a57942f685f10c0a2e3c0b686d70a0514ee2b986f08a071394386940489ff0c7ca3643f385ee5162138d44d171d007e138828b07e60bc400f8e0487e70a2c09a82f11c0a381c6a48379180e140a170c69f1c0d09c617083f3108a53cc1384441907a20c4343427184e229f444b86971e8109c6a79813504e23b946ca44198d3e11021f9c2e107e6007e09a828b1a9203546ee82ef09fe384c20c93c11c1e50846598565003e213c4268199023a534407884f90a0205940b68a5c89ff1a5c6df8e1087e70a2c70384ff1bba1a7c1f98e128a071a9470843f388320fca27fc13505163524604807508670054028821d05c647948bb88a888330ecc2928e1529a21744426942085c30a2c17082f1806246ca170ce051cc23c7215ed3d909810a2e15e803305163bda15ec28b083204d46c68d5f057a36541708d8905e213fc6c542e1832a362c15e8d9520e210cc6c3811d0d4a0b340bc82e11b250af634f8cf91b110a2e0ca82bd01b604d46c58507057a036c09a8d8d0832357c27f8d950d2e364c1b88d8724a600c414544ff8a0e0bd46af866b0be213fc262802514fe293c08e816d0ad6007c22c8d910766365a27fca3d224e364225fd2cb10990af60ca82bc897b213480f94a8857b280415e44bb909a542a242c5cb22d6542a21fc88710990af621f811d08320af47968e75015215ac0bc801f1e6211641d982e488b31cac2e8916928450af621f8419090a0af420c8e790a22519422c448581ce12ec01984bd22be05b4170807500660ba425f850b2ac2254a170c2e90a0e121417044fb8ade42da00fc1a5003d12f608e856b0a0e00cc03a82cb05da05b425e82cd05c2254c25fc21d09160c3635e8c9085c3047431582e1097e213458486a71e460ecc18644bf910e53442928f22897b01d464a848b1e3a00c433588630be216e452184c48977142c61d803300ea0ba424595611ce5122e00a91e5043a45dc18c9415100226a2242c0310cda19ac9c185f104324d2c262832f174910fe20c843f01cd110634b8f32887f0474019841900ea) (ReplayFast.packedGroup 6 0x232c18f82c5105e354ca3683d920364bb4aad8dfb0e9a3832469c391073a0adcb1d48cf80363ae46b48e89008e233a468c01b1bcd233e140870580564d0c26242c98a0e1884294831f24822a24ab78705059251b400c85ed0d721ad42bc918b0b461a4a466c3a1212e41aa465c02b244245ca464d4491ca1231e17b866a918b05dc1be47d1866a0cb48da87d12049230e29492330c41110631d8440917b20ec9f88609203e4cf40cc902505fa5344346850124ea32c437d871b06d6059200dc92f003522d639e8b6e9167180c62548b181ee16ba43ac3790322432a3f3c0df02824a023dbc1810c5b05dc3f3453f83222a941bc81412b15142e3528b68899b407ca68933d0a023e2a1a7c6a51d39058634b85d7292901d610e806581e2008a00dc0650992075403a850b26de213c41885d921d20004260862d0035029e177815d01be0a7435986bd27fe4decaec873f196101960b0806529e6029a0b0c1612a16213480f887502c322c48de80650c56132400f87b71b7e142c2e5852d109a20ec4278831225e01941128161179e2f2c6aa90e90982000426695150a7e351c2b58665069e15fa458c161014e019494d879a913716e4b014875a04a0bf48f280648f3737ac37bc6a51bc11bc601b848b85c6122a25dc3fb0b09029e264801f014e12ec0b08ded0de22c546ac46f18de236fc03246f182c2396461683ff00ca142c45e82ef0de2356465693ec8de30194264803701be0a74af88cbe814f029c8de80650c061bc414f95dd00c91bc60328dbf02c21bda053c4bb0992007c0b086f10d2e37ac0159185014d1bc6032816109921a5c2eb8d57006e1bc417780df053a1e6a378c69f0de11bce38f94688de30584374c6971c5d12ee8de84c9003e019425d86f11b7e1bc406a81610dd11bc60b08d5902c201946ab8d1f0ded12ee0b088b301aa22c2032c161125e22d4032850b0992226c3788e1f0de612ec43a801f195a50a225dc89b02c222d449784ba90eb4d8446046f39136058445a892f0a1613246a58875003e4dbc42686f300ca24bc0b088b51a960354460c6a51c2d21d644d8161116a24bc43a48bf8d423892415c1df15711bc6584884d1076544c45a892f02c2352c44d8b09109a22d449781611056377c02686f09057226c584884d108e15942dc850b1055226e0b0892f116a226c71148bd82c222c245ac0650b9622d245dc6a51a9922e6173946c916b2e44a9948b382c21a5c6ac48b18d2e1a94718474d83321d32455cd5901aa37b2454c6a11d210afeaeb82bf1785229e0d593da8fcf003ca8a8e6486030c043f381a691371a5c03248998302291a44ac0df0e470c2c16e91b7208a0d542f68495095a414c34685250e461d822a8c31f0aa21c1231bc6370f9121e625c94fc80cb46f403242f1947a4cea032c92f10f2058428582f11a9603546ef804d1e7a387c0328e2307661bc49e68e2480cb0bc443c892f02c2352c264806501aa377c79e8e1f009a142c9f685cb109e213400d901f2a2a40946f986830cc9030e16e80c291270c2c94748918ad61212442c1d90cd10a5e293829705520e6a063d56f254d030e06b8c7329fa0c2400c8355018e030c2508cb103564bc243ec40d13a121e643c892f02c20bc470b487ba462213a43cc1610a1624bc17888792a46352a43cc4c900ca058434f8e2310eb21d425dcddf009a1bc425d487582c24b9c3db8e1e90d71ed441d930a90cf1cc43d3485b8f8e4e2242cc6a71bdd21563e2884706b5210e29e9124905701441ad482783024502412c0231033015419248118bea3222405c02b173d20263538e90900b033c838480394c2004c17a8a0290030f6416247ff8ba6007a3fcc193150910fe21f8b088f3745bc65f474781b241c2377c21d1405187627489a4878f545400f430d85f241c4060821d06190dc61859045202e1a32145c03922be063c2f24161878e141c91684c9013201d41b884c90a0e48b498d828b0a164dbc427912f106254cc3a385d3032a4c6c28386970d4a05847e382f90c3a062474e866d0e521bba0b0d31b0a0e3a140b08f6c8e8f142c9b7884d1076013443a880d24e2527c0cc86a50d421e6c17283b31ed22c3c7764459ab4a4fe21dbc525076d0f1e04c84c9225601d400f84590072142c9b78cad0ff2298406883c70e8d1fe604c84c9225601d400f850b26de213c4189533195a174c1ff87f903121ffc83880e7078e2f6406047ff906254cc89795411ae91fe67e386a51b3111660ca84c9013202c4895801f00ea29fc22c474987661aac39f4459809a1a5c93885070a164dbc4068cad0e9235e46bf86db0a4a0ecc2828d850ac611623fbc53f069d1ede584884d1076142c3db47f589fa13e43ad81b90b650ab690f82ad1a291f8ea4295f686e300e404c84c90c56447403a43298a4e582a143c329168d01d6143801f00ca0dc403a8dbf2852213480f929b259237aa3f0c2f729751f5e2f184b50e22278a25fc4770d210a1e0328287003e12fca14428780ca0dc403a801f050e4e1c6a244bd8032014c51f8250878f142c9b7884f225e174caa04075803e01d428584bd26dd01d68d0801f00ea00eca328c5905f24e1c24583c68f3f52cc6f1479b9de24e447d947498ba60134659927103324e1c6c193911ba5115634f8de086e301941438371003e175c22a8e590d3e)) (q (ReplayFast.packedGroup 6 0x235436a88bd11be1bf41d583a50df232ec146849891bf237400d91e7112e20bc0bb883b11be415426696451e15237e3788e8891bb273c0c648db81e2060c917441f8302107a46ac03500d214a402893ff0b1e0ab445ed403112b4c0c2f34841908e02fa401c4830baa079a3fcc2e70f5e19ac2ba8577216d1ebe0c393be8e3b42dc09a40bf8a52066405f8a350b2d1b9e4538c471bcd18c60368e4a82b303340ac42c5979a4e2408e40d9a29e45e4048406980d202c406c82c50e3a013c373801b0f5e02440c093c30c622e3c3e285f10bea534456c8d9c8f5f00bc00d82f303221fe440181771afa2e7c3d78ede90070644017804d0036200c26687bd105e54cc34392111b39200e17984c3117a20ba3fcc02f0e9336e49e1471d858a036453e82c501b201a426488950dcf013400d86e7012206049e18b8f0f8a17c42fa94d109f2149493a92a505963c849078f828dcf0bcca0d901f29a24cf4280852524ea06642f89643171e200c2ab42c581b201a4058801b058a39342838039032a4c6c17a8fcf0cd619b45278f5114fe17c4373872902da1d2442042c581b201a438e87f91f9e006c6a9802b173e0b123fcc71d01b201a43fc850705ea3372420c01b10061f4c89788312a4a13140158dca9007013400d928d187e3c2a3fcc04d0036354c706802b05061ef4417955c8e3b0364034804d00364c6c38e8e0d014e3874a99882f203e534499e85010a4a0664725920d253a37ea38ec01b26360a0c4179533058b53cc70e4283809a006c80f94d1251a149472540dd8a0e33ac06e81851005064e0c98cea81b301a405880d900363eac1628dab00562e7c7b38503050618c40b6818101220bdc3d745039f8e2f7c83842c5803603647d58cd708be01a416282830a0602440c08b8f0bea1bc47b345038036140c7b385f52a662e3c417817702fa407c7758f2f173a4cf2281c02f00364c0c7978141098654f441c8eeb0f9e4f12162c04d0036141c9168f2f058a3d9ca99882f203e4a3461f8fa90afa3baa162ccd70de109568bc8e6880d3036400d84c900d23eac1e18eb880d301a400d84c904aa02440c082c529e60f0c00d8eff1d110b16034801b04aa02440c080d91d2e2e3c2fa801b01b24a6c7b3425580d2036400d871d0a061fe416282548ff301a400d84c901aa3a242fa88950715140e179801b0992140c19e91cf1ad200bc98187f91cf50cf62f6833c8a07132414e85028e3b117c00d8e970e3a3d9c2fa9533171e20e40bb817d0f863bac7979255114e36aa38ec02f00360bdc38e8dab26063cbc3fcc1910f5f49a4b16471d8036335c0a393031e5d1c6600d8f211dbe173c38e45518b6e1eba10fc7f901ce3d0a06cc5510036036410f80030062130c417883b20aa59147f6421f8992006c06c84e50aa2013419388db10823f1c4b9819502da3d4471385cf1fda0ecc38c40d98aa20c9c06c82830036430410f940305960b448f38897012220bc0bb901f2c7d087e8f282fd25ed036646a84c909ca154402683270036065404882e901b20acc0c78acd059a2e9c6ce40d991aa006c0ca82e90a0e1324272803305da3bdc06c8a01043e19b409a8a030e6e4b7a10fc091064e43342f1821f16322dcc16685cd1f11236e00d802f23ca0bf48128ced0fa60b443e38091278a517c78648d9830a1bba46ac2f90a0e19b47e3914922f60c74541455180d2006c26488d50aa23ae246ac069003623644688897143a05dc46a48d9899201a42a8d4030a520b2c2a848d785ee0de485248d58122517c73448d1a1823a221c5c38b1cf5233e84c9144919729d435c476d948a0ccc5c0876d170521b60ca924890830a0c03446b99e6e15e435c86068f27204ca3447338e361e4c39f451780ca065a164c793273d0a0e00d8e4d1c56145c3518e510766392c99a856520aa150482185b714de38344208dfb033221b490685930a021d047b94107a0aa392a034c0690e66141c17a866b0be24c6c16488cf00d20b2400d810680d31ccc164806905051efe4668b00850700e488e801b1d723a5c26487bf1ad213a40738283134a41c415947bf80363ae40ca8e970a0e1efc7448db704320ba45008a028f7f314462786f08e670b24468410785de041a21dce2700024caa1abc51314b50b2603484c9078610ec164421f843e02420c7c8d5031e3732164d29b003638ac70e801b1c9a09fc2fa88cb2b7254cc6a9800b043220bc01a80510046406c976955b01e238340cc9536843f1c44ac68f2e80b7087c01e805b2b82095c31480ff02021162162c4c90785063e46a8dab04fe3672034c18f00d20b2c00d810711a24c6c75c82559d1217d44674107807a379c98d850729ee43ec6278d69254a4fbc73d8a7f02da00ac30285ff0e6639a475b856b0b7a218a034c2cb01aa0c9c00d845f03d239346a9804700d2300470e406980360c9c22f81e901aa354c01580471c9a04ac70684c909d20c542948691239e17b401e833d012205fc083825504b219a413c87290e36428c0348c8d0f7e392c8979524820f00f42f681d9212e0d4412881df020e03fc1ab418f858a006c1658de7189e3a5c62885070072065487d80ab0122063c07382cd09163a22162c2cb09920b2416248d5a4ae3eac1408f66858b52f4162474da4ae0ad2162c2cb003638747158e4d059a00c42fa8091098a) (q (ReplayFast.packedGroup 6 0x204c704901d035e499246fc5210b12231c464c2dd208a204cb1248c781be231a44dc0df0942226a463c4ad11370c2c16e835490df1c647b282d11edd207e3538e488e4701a4391881f10de3de40348e411f3e0b3ca0c87cb209646a42f8889b0122231c7ef85cd1192543478048c980d234346848106918f01a47208f9f059e46a42f886e4913701a40c092271fb2226c6dd8fde913714940c080691a1a342439c85db114a1d4478082730ad61614394831d22b6199c0d9899490df01a4442802f10de01a4391888500d2411c449c6d51d2922166f293671c35207e0348723103e3e7c7bc8e4121823f6a40fc0690e461afc017881f10df47dc743481f805e01a440f91f71d61207e01785f524b643045c7883302ee21447748b092a2a3e82391c0df0e46037c44947f985ca1a947f4471985a61c623ebd0970d191f463528eb08e5f1a947b24719859e02a236cc6a501511afe72286a51c5112f614e8037097a4ec209dc03d06f2064409d8ba88d670c4c24a83548c63213c897889a8c3306041d943478a4a0d1c28244cd8302207c9a044c9aa2a39a2254c6b30d7d120e70f85cb1bfa00c45f743dfa37603dc01143b38bea114a1abc73b15c50bc617b8a78855b013c6a2428d8ad605dc7c84283806e05048ab8183293606b409e425d8ad610920f4c03518f5041e17380f5a2461fe2034c069032a041c03480f5064e117c98d81e914fe0ab2083c06901ea1324675818503a101a607a94f301ea0c9c22f801b020e0bcc034828d183e09746f383150a52473c34886190952006c07a8107051a09746f384c909050976146801b04ba38341418e1c84bb03d4083801b00d20a34193845f24ba031c6a98de705e2006c14680f5064e117c0838069018e379c92e8d5304ba37ec26695b284bb0a3400d80f5064e117c03480c704ba379a06cc0d9225a3c82146c0f5020e45e407a810700d218ac179832708be006c31883b3051a0c5429491cf01aa0f7c348861909520d5c07a46878162013a318c0f500d218ac193845f018e013a254c75b052e512c1cd43578e820bcc00d802f058a1f143e488470f8220cc1ab91b504f21a1c1a885f108d60d8c3344357990235f46c783571b95120e29483150d220bcc63987d12c2e204a083c01b055a120c70e801b00d203d4193845f020e10ec6f34107803601a40838e0d050700c41419410820f006c01880f5064e117c0638de7098620bc41d9645020d120e00d83b300d218ac15680f5064e117c146843b87ae070416e924e87af0c2c16e92bb07be411400c822110de462c40981bf055212a21d9c0b100d218ac02780f486e31724a7a42ad81ea13240e8c30b05ba0dc482290172c4a29540e89274851b013c6f3425d8036410c72541d1a55e07641a840f581ea0744a328068814700ec8388bfb014601cc2c741d181ea0a3400d8c1f183607441eb857300d2180c156825d03160de4b2187e107c62cca156c0f5051a006c15681d107ae0a3400d95151c1a173c05883b301ca1f5a1ebc28d003603d46fd843b1c1a0f5c1bc8069180e15ac0b993491aa510ee00d828d03a2306c60f80f5099201a430183d705ee1bf460a8191118e04ec00e821b15f6477486287f487af03d403486030793087417193830cd1074600d828d1c5603d472581d11c1a01a430183c91bf610ec04882f706ba062c1bc953d07e61e5c3f0946f119247f460385df07ae0a8c24184b706c603a48c3443b9c1a05fc21d43c9851a006c0e88e0d1c9616f42b280f500d2180c715819d02e60f2404882f707e6232439491a310050f26146801b03a238340b98e4b0b7a38ac07a8b8b05590bb60bc8dfa855b4a6c6f341d1851a006c0e88d5301ea392c01e84c900560ab46f380e309ce15048218aef13de37ec09994ff20bd0746146801b03a2392a156d29b01e9074607a8c1b183e051c4708de681eb074489580f50db2074607a828d003638ac70e8be31aa505665e4922281eb0a3400d81591c563d9c2838195006248b40488f2f02fe173c99593d71f52158c07a415980d20ab42838195245a18c40ac81890afa2d4c17681d10aee15d4a0090b70b5a2a9c1e44631855a141c0348631077f1494282856f077d1b9e01893468c63006c1568507245a0654048801b264e0ba40e586311cd239ec0a78eb68c63177c00d8719059a18c478582891e9d18c62db81db15810efe29293ff0a0e310c17483be8a2729743f542ad851a006c70e8031055a130c417883b108e1b9c70685cf0506379c29486310a261cba373c01b099a1b9a156c01b1c3a00c46fd856b055a55a470647d18a520c7c43782e70d1e3ddc1b18884855b006c6fd8e1d00d200c460d8c1f055a379c82184c3147a392a1dfc6ab216e19aa0edc1a103b50a3614683be8933006c4688eb8877f1f4400d83bf1e5e36ac0139308877f1f4400d8dab11be3d9c1df88972a2605dc24c48df8036500c44b91e7059605b40c088de91c3479482a82fd25891f4636a80690132006c26484e711c2038c3e888e31b391f4600d88e31d121f44a0148e38c060b8c62589b705a20242470c01b25360c7c44b8a1d280605dc04882cb28da3b7a46fc8391746024246ad01f259922f630186fd85ee21d400e8c14851b006c14691e7112e20bc0bb817d1dd63cbc26688a71d2d12667d483abaa2a3baa146c0690036) (ReplayFast.packedGroup 6 0x17d45c78031014a00049958e4a814b00040508fff035e328c64f8f2100621acc283931b0066476479785632526280405282e922be0d1c0b6902f1ea9029628391d91ea23c842fa8e7b1e9e072c24b88cb03b602440968a3b059a029456146b3835e02847ff80011ea23c842fa8e0d0ffa00040d780a11ffe3d4479085f51c1a015c35482190d663cbc2f3827f0fe11ace0508001035e3ffc7a88f211c1a45e42fbc4c5012100062fb80a10002141c8ec85631ffe06bc36986b3000600c437a8e6d02e6109237acfff000600c428391d90ac6042c753817f08491ace0d780a11ffe00042fb86d326361acc3528e851cc600c435746b3a636141c2be86a51d0a1acc74c46d3a63639fc3528e74892f141c24b45f7814217dc7ff86be8bef1b4c000931b0bee1a9437a449785f6125a37ac80d2a0a439476c46d38a2202847ff86d30142000428391d90ac64c6c0d785f7023a1a9478d8031084a05e437a8a148bef28040004497a3b2232ca374001892e1cbc24b80a10bee00047ff8deb1bbe00c42e99533106a412caa08ddb0ae6333c0bf879e892f02840008fff035e39cc6ee8e7f0062496c42285cb107226443e7811d22f2125a0f4c1e9075917de00080a11ffe06bc29d85f70e5f00bc99845f7835e02847ff80010a7637ac6ef86b31bd114ee7398e7f232a39f224bd1bf268239da209c50d26d1000624b80010bee174c7b1880d26ce104c29d8df28003125c05085f71ffe174c7b180010d7f4d9c0014001aa0a213480f884f106244bca9991f71c3200040bf941714a20bf44528e248d6700c440845f7892e174c7b185f68d5300d403245f7a6ce387c0d08412892f06bc24b45f3964a42043d34497a6ce411c70243bf8fd24f0a1c1c0311c1e3844185c38324b502860d7806901420c2c7bc8ead0be6141c1df806926363e7c24b81950121125e7a28fd90b7a06840bf94830fd644bc24b45f380d239047a285f3225a1f2c825817d0b9e45b4aa0856329663c022f9c0691c823d14315809105a644b43e5904b02fa01a46858d070ce245b48d48a510ad2159c2fb85f31046220c3544497a44e3f62185c1af00d2007c185931b0066125c74a86b31d5e171c8af816d0a0e0ba433687292a4a21943f7819514023a84aa58e668d67007c74380310a0e15f473386af8ba605cc6674497835e007c185850707fe028403481350be218042fd870126ce3dec9a68c8886170284315806906163a1c6f28a7d11250c2e0349367208e386a0bdc02d23ed02860d780690d663de40348fdb0142141c98d82e9032a01a47cf8091059a01a47a28f9f012211f46868d091d5a173c3518fdf068e3f642ef87b6814301a47a28fdb1d5a3904016830b1f3e039413f82cf014202441738496814301a423e817b01421f343e588070fda1a8c19d8fdf05fa22947ec81a1234d0c2e034830b05ba4aec0be93890bda1f2c829904b0a4a32c43578fd88d6701a435980030f361cba359c79b00d21acc3e88e948d671e6c0d7801f00d21acc7d186bf1c8a141c174889b19261a9c7f4489b803e01a42ec8fa31a260ffc7e082cd08fa1a9c7f483470bbe3f843dbcb1b0342460456046bf8bb2144451c46b3835e007c3cd80690d7e1a9450086b28d7f06bc00f879b00d203943db82e7092e226c16786be9137144400f80691c5200b49b447b78f6e21bc71482cd1c691ede35285111c521764991479b86160b7482292bb0bda088c829868d0a4a32c493a88130e6e181a059c47d0ba602cc782857d1fc20684a4192f928191c8e2f8889e821700cc08546b3901a3ba224bc4e5136d06be94b81ae88a70b948268fa884df3fd48268fec835f09bc3918fff035e1acc6278de71d123ae444d85f51d2e0b3c2298177092e39a2359c1af04de1c8c7ff86b31182231c3cd8cb91f1217343db479b9ffe1e6c4708fab1fea0b3c2e691512a1a3c32470c79b21820b942e6899122a23baa463ce4d1c561a8c72848c1913606ba359cfff06ae226c359879b19723e0c2db87b79322125c76f479b9ffe1e6c7d58d251fda0b3c2b285b7288a05dc24b8f0c8f3743043658fa90b6e264424b8eea8d671cec25283571c3a39347158e4b006209fc2b285b72a664f5c417816d20360b9c3cd844b118237ec1ec800b034a05520d7c26f01221c8c7ff8057118e1edc193845f0a424ffc06f830b05ba4114b12905311924aec1a986b3202e187c0d7801d1c12407493248c784de02443918fff00ae231c3dbce61046918661699402898b0b4c30c42359c3a393471580310bea09fc16684c5046a56e44178835006a002c10c901b209601946fd81790ad64f7c8e041759e2e23840ba8d0284df0ffc391826f0f6e23b444d8fff11de000c36a8e9a91df125c47788f18d4a3a12477c5f521823ee45c748eda08e09ba475ceef1f62239e0bb94412789125e0c380350282526c67b915701e24bcc0d681a906ea1b0489484970759239617e880091c70bf445c48e19e2e221c7fc47b784de411c8f3883310a2225c58487b691bf069452648c1aa6620dc3f985f5006256e411882cb06da113a3cdc2e722462a72137c26f0e463ffc3cd88c100051e6e9b3879a890700c46434413949a377a137c89b0e46237c470848304de0b7420944839606120a470c52127fe037c1ff830b05ba46dc822962506a61acc463801d0442)))) (q (q (ReplayFast.packedGroup 6 0x2c2442688470aca0c7c0d742bb908613820d7d3ab017f02fc863416f81d217844d3410980da028400080a50212281c3528e2c821300a402e8521062a4b9401f90c70d2218ac27794350a7a169470793c12afd029603680a1000202945fa8d56814b02840368001021235545038c8d01490426050806d000222ec063c5650b72143402e8315222a431c4cd80be80db02842908109018e00a403681af1bd6378430b868b190e37a43a8885880db1bdc14080290a220104942800b0d4a142c3de806d1c59042605080c702de04240d795cf1bd506be01491f6821300a45cf81091bd105be0638029190d04263508cd91bdd031e00093671a8902b60bc8886814b1a846ad40a180d2029405080ad018e1b540348fa102de545497e8ee8818f00b428685b916124384427886f059e1f1c18f88b9278a3ba2056c02d07fe01a40d780ad0212031c00f827f8ba64e240be825d8f961f1c5c7904b109e04e616e872282130c547f0810926c2174400f938902fa1f2c3e38b8f2096213c8c681390e4508d6179944a835f00b428685b926d2438400f82cb025502b68e7862b07810296050800100d2354405280ad1c8601a47149545103d02b600080691aa238a428685b90aca14b44268851108e1f043ba9222814b00a403480ad1c864d8400f85d3199e02940b98df8815b14a418a86910e820ffc2c4850d0b72159401f8e45018e007c296884d108e165c0ce83d71bf100fe2b285b90a1a0c54005803f1612445480a884110990286000806901421b5405641099fc222947f440ad9bca354428893ed26ca02b2050c00100d202840168109009e47dc74a413985e63f02084c109027201a4016925b0bea20e45c787cf030205dc16286a11dea3c0c1ab8f08827301a4286802d0b720c2c09c852d009e43844288cd11d2904e66bd90d91acd0426034810902723a547d09635078d04e6034804f0bea2e3c0be86a1003e04e49688eaf0e723ad209ccdc30e723722084c069021244e46d44109805a0c2c02740b98e5249aa050d3671bc901b680f92291149002e09c904880030004993800b03aa02840d7802f00da02e476f8c67071502e60d7800b0002028405c806d021252fc3e5904b1ffe05f411a93171e1908d60be82cf0765042601781d501aa3bac084838a80db06bc00580b90142000411a825d225a1f2c8258cb700da3e0a12ec0510d5208647ff82cf297e1f343e587f3209640c465b806d1fd908d60d7802f001602e47ff80a1000203547d58f6702fa0ecc995871928fe3ea20d7c00b0142387401881af2ad637ea0d7c0a1017238747ff8e4d00020354715827f00a21aa410c95b905960b3427f809080170284000800b25da3c82005c0b91ffe02840008051035e08d416792ed1ea209fc12e800b04321aa408e864f2ab509762fa87f0846b4bb470641af81aa4bb479740b9814201a47bc80011c8200b49768f45271205f43e5904b01724c5c78040b980d2390405c806d1fb102e6034802d25da4a547a240a180024c9c0508001017206bc7ff8952835f01a40508e1b005e06bc0858edc835f028403480011c360354453816f8e5e0aea05cc0d51c2e02e406a802f1db2042e0bb825c81730354453872f1e35028600093270002028405c810b046a3ffc06a86d5005a0d6c2fa8eef02de06ba1adc1d502122e3a11ac10b0002035411a92e7108908d6085802d000202e411a94bf059e1f24419925b1ffe4bb4ae48f56846b000405c8fff01aa4bb479891951e65042e05c8fff0142000406a810b006207542e982352a6620d482586a527e637d211ac269199d042e05c8fff00020354976854c817300c408580010172035499882ba835f174c667410b8062000406a80b90576028403486af1bf102e697680008143000403680a0814b174cb178cce814300c405080010172042c05285d3046a52fc3e287cb0fda06bc18f955b11720664a41800e835f211c2e98051035d08d67ff8031190e394a052cfff00a203547178fb10ba64e2428680a4821700c492d883910661f3c42886a527120354aab40b98142000402880b9021652fc3e287cb108e1fb418f955b117206642e99483001e06be286867a8217028400080b900d20144721850d0b8e159418f955b06b622e40cc88710e0638d205cc06901aa01447d09565017244b471440b98b8e02962b288548143000403688a7003e3ffc06a88450705000605c8033014a00040d7810b046a028476f82891d1108d60b68a850259028601880a10172141c8ec8563268e0292085c0b92636141c0528001021615f4048817f046a3a247b38f83034216f48ae87eb225e489a11ac0a5000202e4085809102fe141c05091d90ac61b9a05cc0b9014a00040508fff035e08d40018e4d1e1a09a401887d9271108d605c80a5000208d4017817d0d660e2c76f46b382fa3bfa1c5c56b268d08d605c80a5000238746fd80312ad502e6052800101423ffc05c93031c9902e6052800101720e2c11a8497912e38721c5c573000205b40bf93bf012108d62fa8b8f0bea02e42b980a1014a000402b85cf1de61aa411a94b3012108d605080011ffe148402b872b046a39443a88af50d1502e60528001017238749268f82817300040d785f501720e2c6f340b9814a000424b817d02fe392c04881a1017220bca9940b98a36407c47180b8892f) (q (ReplayFast.packedGroup 6 0x54c441c87cf05ba46dc10c932d05a64f1412a80908143001402780458062017497280452a6220e43e780d90589011602e92e526063d42021c155000e02ea002c001000a010c6a580691b36011401780a1190e367a050cd4b005e281c05040459a9600bc02280c7014102962f8946f241901166a5802f008a02868fb8d60808b367c6a5802f0149010e0028043008a2c546ef404580d200140218e1b035e001403480431c36000470f8a071c3e06ec64688bf0005010e0028069008a02840228005008601a401380b51ef614342dc8b0921c2213c165886f0f8e323c18f946d1db902d60348f650d4e55147c04043800a01a4022804301433a1c03dc02723ed010e022800500d214a418a86910e82009c03d8f7b0a1a16e42b28043271a06648aa801e80f732349b08f81003e17449c4817d0f961f1c5c7904b109e463439182f31edd01160138005008a321c013807b014202d400191f711e102d629080270c2e1a2c3a891f710123a12050c027014101ee0008bf50006281c3528f68808b009c0028045190e01ea022c005004e02948fb804519b222a2052c04500ba323418a92e5218e07041628c670f961f1c825884f0d423ca42e9810880f7009c03d80a1a3ee3a2a03dc02700ba4b9413f8f22808b000c0dd804e8087143485e852c80170d8c2274005800a00b4000800b008a010c03d830b01421a940528dac81431a946b1407b80860114002802d000201ec18580a0814b172c016851126d2508c870884f05a61f1c5e6809b014a0df2050c5f5171e58d40c0817706fa0284052c5732a2a52cc6c540a1a2f2003a03dc043008a002c002802d000201ec1858d6a80f7000401685f524b620e43e793891abe2e3c5e6806daa2a0df2021c04500160014000804302f61b546b1404580160004036804501c601ea044d4cd0bb901ee000862b05660a044d2862b09dd01160368005005a0c2c03682810c560014005802d01421484000867100f614440209307246a4a149c692bf0d4205b40c081990f7a0114165901f0b6a279417e868f0c3e0d840708d3d04224f8c1a8407b814214849ff806d050218ac002800b005a0ffca9885f5256620dc5c7822f00121fcc0b6817d030205dc16582310d420db403d862d26b61cec39e83eb1ce101ee29d8cd91d0501b6002800b005a0284290806d0a1a16e403d911b05fa4ffc20995cf01124e4c87a4089805a0ffc29690e1109e0b3c38c87c71cea2f340838e6280f701b42dc850d000a002c050807b011200b429690e110a20b3c6688e9a811316e42868589005a148458490e1109e213442882cb05a61f1c80f87c1179a02244f2928505fa09e41a884ad1191022675391791cd901ee03685b90a1a0014005804f005a43849c682cf1e6501b62e5800b0086001403681d50ce20114a018897059e1c640bb8e9922a2398a022c51114720112036c043000a225c0be8844808b00b42888041285e508c427884d10a21f1c80f87c1179a02d405b92850236118413d83008087002c0278004807f1df4505400b800a0284000806d001600fc06385b90a1a00b4870852d0d4a0b2c38c884f0f8e0c7ca368bcd1aed00fe2b285b901120004016803f0aca16e4286805d1b5e2154a5f403f8aca16e4286805d03764b9405f8d9310b621a2005c06d0aca16e428680a1000a00b40008671011201ec3528281001600fc2968043008a0acc42788510f8e1f045e69555063e02c49d590c701d207dc0fa81ab15a62b746358c6f07760c0a044c50d00ba148430b868b09c21d0429e93a10a5901ee050800500da031c000831f2756431c07481ab0b72143401690e10a5a0b3c4278ce51ddd01b6002802d01420004036807b0112281c36a8dac811301740dd92e504fe364a03dc06d0142001400080a5140e0c7c00093ab218e446c07481990356022403d8f12814b01740dd92e5014a174c2e88f57191a3d7a052c315218e066402e92e5037600b405281c104d20974162410982722e3a052c02d1eae4e240be87cb0fda0792036c0050142000403680a5140e1a946d640a580ba4b94052805d062a431c972802d038218dc16240a5805a36449c487c91066496a036c5cb00d901ee0bb856b0fb901b6002862b0142000403682b3063e0a049d590c724b203a40fb81ed035629240bb86a51dd901b629083150d22431c23b91cf0c3e017488a92e5050218ac1ff800109de23a4a1a8ae70b4a415c520834d06920f543d68b230e760b4c007400580f615942dc850d02120294050806d00ba14840008b09109a211c05f95c7000a185c15d868a800b2c2442887c1109a211c42787df225e16e428685211c5e1d341599223000a001c3dc831f0aca01749d590c724fe4ac4a388ad3033207d45248dff0b2e2b740bc81550afe1dbc34240bf80ba0c5405f911480f7172c050806d02120294000835b00ba148403d827d056a38b430b953526761384172883514be14f4425877d0abd01ee050806d02120294000835b00f62fd47178e53056613bc57386a70bb6396a03dc00101d222bc0cc805d00f609f47168e072c724cdc6fa407b800203a445791af00ba148403d89a5134e13bc2ef86170b3e1a2a03dc00101d2148415982af07a6185c34584e10b4a383c2ef807a86b7148418a81bb0d22431c72983578b4a2662084c06d014204240d7c50d0b72) (ReplayFast.packedGroup 6 0xfd678889911ca10fae2b8957687af27dc3b489fa8427177410943c7807a03c490195f687871e043b98bb90ede2dea1bfc6ff198906ae0d58d0286fb00f4960416f8bc203a40b789e3066626e215ac0f105690d5e43392890f4d01d603a80010a424ffc1ab836586ca1bc20eec1dd07fa509a0eec9cd0812276203ac1dd0a42011400085ef06fa01d41ab837f01fe0eec1e443c193ce1dc44f543bb86b64ffc1f6816a80eb0004022837d0a424ffc1ab837725aa0f2401e807484af0e5410d809f04ad0df61ce837c84df09bc726414998da05241fd840d13990ee63d6874b2511096610e82e304b10df61c882b71821077629093ff00020d5c1b286f103b90d8662a818102ee3bea0bac42d0d4e217472d81751d85083e44b8a471ca5083671788eb1d3507761be852106b60c8c000835706ee0dfc1b293ff008a17bc0ee80e306c203cc07d86cf041a083c56d866686c300042f7835706ca14849ff837d06b60dfc15a83c90001083e107820d0f421ccc1b041dd808a0df4535852106b600041ab837f06ca4ffc2f780e9077203c407980fb1bee1b3c4b7898912ee25d43ac863b0d22119c4c088ad03ba3cca1dcc365056a0f22176c2ed01210df6000835706ca14849ff86f100020d5c1bb83650a424ffc1be80ef07070eb4277842e86fb0d5c1b2800106ee14849ff92d5007a008c10e8000813f0e5c04f82b686c35644348414d92fa25fc4c68981122a1c5c0a6435b88ee11cc3484357800200f41a3943c869309dc681409fa032027a13bc18104ed0d1e171800085db0604176431f809e3932181c303215243f40d543038cd2492485240ab8a420c4c05584bf218d0c061ac835105770c5407042b5987a0592159c26303d90abe89481308503197c2c690a884ff00f4193845f018e043c277842f028509ee0ff8201184109de0bc8e0284d30c4c34887532141097655887711569095601e957504a9031e01e8017003a03bca8b825106ee0eb4b1b82768157000417780ab018e0a74070415f875a4b545ba84db02be13ba12ac03d21964ed41298117053a420c0f6c4ef09b504e609c8b170ebe2d641fe8b6683cb44a430941d194b2104454841cd953e295c2088a8e83773b8422d870b0efa2e0a0d7c29b25aa15720d5c1ab035e2d842048b7c835f105c2088b5683572c3459e840d1635031e18980c682ab50fca3c913e827311e45aa8b16820f03c401e9103022d031e348846b06a102feaf985ae81570c4c348846b06a9029652092d50c250116a798000800b0c5486385210d220004177812b01aa0d5c01e847705de07343258c37047e08dc33483b906a100060028195000a000402282e9015605540028195000a029462180be814b00140ca8005018e00140ca8005064e117c283852105ea19b42c6866b23b2029409c86b8817f041c05f418f89de13620c6c4ef0c25029628385250a0a1aac17a93ff014905ee3188b0882ab074409cc00502370bd404e40bf8a0e47642908617017e1a2c00c901727b9041e28391d90aea15dc29093ff0e39031e0228001051502ae01c850721f62f7c05540a5868e029205fc5210c2e1a2c27087210b41029633590a92629027601c818921f5011654480048017174cabd4005800a002c70e8001014a027465d818d008a3a2405f889702fa05dc79081071dbd02fe6ce80411ece2e9c0014045800a002c0348f7917ea00140058e1d0002367405280691ef214840c780bf27861f143e4901b0f82444c003831f218e01140cc90eb1dbd02fe002800b1c3a01a47bc805d02fa05dc7908edf0356462a052c00b000a02fc74480011b3a02741798e1d004e031c0be81771e423b7c25095151f06146c052827906a20bf497a90f4814b010491a870503320292063c0050016125a05fc09d05e6002c0028e1d02564c0c790409d8016001470e8e610121002e002800100d2002c04e8e411b8204647cf409d800a002c04e80bf00d2135472040bf80160014034809d1a1a342472080011b824a9c7a2817d27161f1480d82dd208a493c1ec8199116e10ec780409d800a002c00080bf00d23f6c7208dc11f3e0b3c014809d0f9220cca9840bf800a0004034800b1c8201a46e08fdb07864b44756400b800a00040058d53017e379c02080c702b238aa005c0bf0236148400593ff000a0004ae794031f2e0b3c6d58e9725fa3bac083857b1e5d046e00286190121042661e91d881b34cec6d540c7ab9e002a05ac0b5136102fe5fa800a816b26cc1fa89b4808b01749d592b101d1002e0188005000201146a98e4d0bea54c4140882f1072406c3e1800b250a379c02e831f25d6405492c80e9033206ac1178705190237ec165800710020552005c005000201146a98e4d2a6220d4825882f203620dc3f982810bea00c40058b9f1bcd002e60f8c1b0062148402e91cf062a4b9480a861f0d2238340cc8477045e1c141658009000e08c488b836d1bf607040df8e4b016a024424d818b001502d60bf84172a4901160028001008a373405a90c11b5502d60228001000a37342fa8bf1171e06040be81770122363cb008d7c808b00140008045031e02d405f92d111a23a5a05fc0311f563ae4a5f87c90f824a1205ac045000a02d4a9888390f9e453ca0c94bf01220b2c9e2831f28da3baa05ac1191f55028683f9120808b001402280a125a2))) (q (ReplayFast.packedGroup 6 0x1a4a0aac5bb0ba23ea2052c0a5133d04964d18335133d031ea6a87a68157174c160403f80ea00fa040c9e30ef2283a03ac7890eee286200bca0b0c7e269a002c05f000a06440008379007a0bdc2f7852127fe005c39e87350cbe1f84a4b93b50d9e0634297906111ad005e277800100be0bdc334852127fe00140c884fd00ea0de401e842f0102234c00b8a8d0aea40f400c84db015650fc1e78125075902ae290800100be0bdc27e8075000a06443348081007a234c00b8575207a006426d86052251029619a832d134100fe01f8a0c802f017c0028191000213f403a82f70cd2020421783790a42111c051839721e241ec052801701e647a2052c0010a4215742ef87ad10261a2c26b8a248147017caa68000810310bc00086050a424ffc01e850705ee0c9c055845f018e06bc81e801909b6020424d80a5075a049415784f48103583415d8358800b000402f82f706f2020422684fd00ea00f42f785210cd200143028273240603cc845408180be00041bc82f70a421cf432f8c1504aa00740f240058a424ffc02f800106f20bdc6228669089e181400285750021001602f800105ee0de4227844d08ca311401e852104fe126c00281cb02bd01d61bc803d0a4254f4078818b2c860d748fe920309de310461b908315a202948ee9435159d017e03a805f000241c45b2850705f24b74336852100ae0dfc8ec858d021251cc11f83f90a660204309405f800201d417c850723b23f1c02f8185042a45ea02fc00102aa01d4838805f0146039c28380012276476417c85210cda1634a3985331331017e00081550c0a01d428385ef0a420c9c9f7845f27fe163436790a901e6017c1bb85af04d24b5202fc0010c0a141c29093ef0b1a0c9c22f85ef27fe1b3c8ec853303da14849ff803b05f241c400c805f04a2545c1a187530d21055609a80748213148402b837f006e110c011841523b102fe01b914480eb02fc0aa8109000201d4022852100ae0dfc54682b5231e091492086f0856b00dc257914314c5055605f800102aa042429080bf000201d43028045151a277411e81ff07a508f601b8b6e8213042405f800102ab015c290837f06c9042600080bf00ae04242f780750c0a0c0c11e947b02aa065c8c7823927060c0c05f80570212000403a823d0a420dfc15a41558a42015c1bf80370d5203c422182390776021c0828154847b00dc122823d231e145a181c10907d2060c000834700ea0c0c32f86ee87f300dc079840902290c0e05f83470a42015c1bf830287d3000402283d3a5360392140c6050bde1c02084c00100ea02fc290805706fe042417182810607000415ac0370cda442c2454109800202fc01b80750c0a17bc5b78ae102820acc330810885671eb41f487a68213197c377852100ae0dfc2218108849b2acc20240118022079210ac72514f5079601e811709de432c217907b04a200640f2411f8a9204c205fc001023e0d1c2908045042a00f44698575017e03fe07f8010817f0d1c0228001007a234c10a8521151a4ffc03a80bf000201142908215068e00f44698575228908562398347023e14849ff800100ea011401e88d3049a15c408680ff020600041bb852127fe01d430285ef0cda4c542d792d520d60d6c1dd84d7032e1fd4969821528e653543ac87a70bb9098e19a89a4849b0d1c0228001007a234c29093ff00ea15c41a38045000200f44698473023e01d429082b3027213fc1268183202e47948a2846d013e0f543d383c1166a175c2858e50849b0d1c1598139262a0114000803d11a6047c29093ff00ea18142f7819701e2055c12683bb07de451404f83d3022a098c2f185ab06050ace1a38045000200f446980750c0a148411581dd0a9a0936000803d11a617bc29080f1077647948a2809f07aa0f4c3d381150ea21a2427791da829b053412689d7083626c20a6c97d12f2105c4c640118022552208fc3470a424ffc03a8045000200f4469814d06ee047c54692d50b5e47940779414823f000403a814d04920d1c022803d11a60ad4239811f274e0acc1fd83f9081e100c4ec43f993660fe44da43fb92fe25e41fb8980823f01d4000814d047e09241bb8347008a00f446982b508e614849ff83fb202e4794139846d282a191c96a80ef023e2dd409843fb85662acc4bf898107f62632159c091015214ec456414d868e0114000803d11a614849ff80750bde05342ba8251003257f483282b28aeb29ac1e6809e829b000403a8347008a00f4469852127fe05342b8c65f253d157e0798117081314c4326414d868e0114239814d04562c2c27f8981081225f20a6c045068e11cc0008075007a234c15a8521044a1d9c0a6854da02e47948a2868b0f4e11b41cb83d520310536529814c856b00f429093ff0c0a17bc61e82b501e247f490187e3043a4794325941506ee432c2d89144829b053404880a90a771a941b043c187821e2c3bc8a1889ff26d4aef89bc882326044c6841112f10776a348000816b077405a40a5885e0292229c4531c5513660179454897f24d4a344497800211e601b92c088ef0b8c33443238a420d6c191447380020114230d29b01c5116e22d8bb90f162df222dc7850f061df45bd443b8ed61e0c5bf442d953e29c454742619436098460589e6869307341a48a450836103c5bb43fda53600020d5c3c30355) (q (ReplayFast.packedGroup 6 0x28c002804500d2073410a41559c8a3f848268fc08293177487e81aa8147001427690990002028c002804500d209540aa8813035e0bdc857814904b5055612a80010146001402282250ce209fc1e8881d0da21adc0aa82f720de256cac8862513e618744e1825f2ae627d213fc25500024264112807d93f227444fd89e10e261dbc03e41afa13206bc12986b514d61d8212dcfc10db2024212ac0450002028c3d98460814700040c680a281fb03f40e487730ef507361eb89f883932e6c5cc8769172d06161a482010309047e7ef8dc916da3f92081cc171a1a01e468740a380d2001402285f10002059c05184e9047a14a44668b5f0392198c0818575027e256c08f91ae82cf3f6c6e28b6d1fc1047e0748b131119040e0028cb1119a2d7c3b086c510264c540348045000213a4051823d0bfe17c408191af0c4a550c1158139049250147228dc51f460b44933410389d208f42f880e904aa08fc12784450112047c0b38103040228920b3c167039a0bb4285836084ab111c09c8088847b038c4fc89f70efa08563fc8fde8147011400080a3031b141c17c866c81470004302881d2132001484d84e90be201a405182f70cc6230c0afc0e313f2278443e808881470004302881d213200142f8806919622d7c40980a302bd05be00082ef000a0d1425e415f888e022208fc12f0aa904260278e448147426440e81388113024471a800f00f300bc1c440058002001403c89ed0a42185c345871b20d64ffc30185ef01120cfc3a8825b0cae3f2c36f92ff133a1b3a044c5210c2e41ac34593ff0c06446c2f7939f059222843ca95ab07720a8c12d8549163d01e6002800100bf0b8ca2c40058002148402f800502121e5c14080a300f202243f0829d04a901e600087970bc600dc17b94970a42015c1bf85ef023e1d6c13f80790d9e1514a5b407985ee0dec39e844708de01e208fc001023e0a8401b82f7292e0e04290805706fe17bc1d686690e7a1cd410a86ce823f1f8400040a38502000402f81090f2e028c3f0836f23c9028e000805f02121e5c14081ed0bc200140b7811f0746028c0af8a0b031a0214a8d854f0a5e27f20c6c00100be04243cb828103da1784002811f014627c40afc00105ee020c03f8057000219ac191850725d1047e0b7800100be04243cb828103da1784002803705ee525c290805706fe17bc051829d2ab2057c40a953b09b60214334873d0e6a0d8c36780f7023e192c11b8c212a7a08f4172816d0319057e000803705ee525c290805706fe55642f780830c2615240af42818002001402f81090a7d09fe39a83e507d509a64f1878b141505be0028001006e017c0848797024b426412c410982de0004002812500be0bdca6685210212028c14e82a104ab2a3425b41ed84aa33342dd85d51e9d042602f8125000a028c00082390212000417b81ec842b03dc45141098e6a04220f6c2490472111c8ec8725021105be000805f05ee0494002866d0e6a05bc11c810883cb0cdc172416f80be000400b8004824b0004002803700ae442c290837f0915005e0a0888c800b005c000805f000a0114277842f0249057e9ff86690e7a265a092c2b70fc1005e000805f000a1e5c00b85e30002017c0028045072a0bc483d86fc800b13bc000805f000a01140af81250a422b440b7415f8002005c022800500be148432f812527fe0794546821502be07b210ac05f002e127424f85e283cb14849ff800100be0114092865f09fa005c00281e502be08540f6d2d503d908561ad875b0b65057e29093ff0002166c2a2815f0d2251cc23683ea83cb000402f8045072a197c0f28215056643c4aa6421583ca178c00b420f841e1e143c58a16841f279c3be89e883cb017c32f800105ee0dcc0c7c191089d005e000805f05ee005c335800100be005c0228005024a0a04000416fa3b2027e2b78b4081130f341784017808a000402f82f7002e0494002911f09fa17bc29086690e7a1cd436785450b560d6c044809f0fc102260028521223e000402f8045024a005c17b86690e7a17bc39a86cf0a8a02220afc54b0705055684c906904a502261b993b503d9005e02f8001000a01140928017223e1d5ca3985450a424794344818e802f447c27e85210b5215145794011885651a2002c089002e000402f82f7000a53342908125002219bc39a84370c46057c12940118002017c17b8005299a005c3028089024a14840aa91d9101e0de4008815f879a057a0aac01700be000421494688113005c000805f000a17bc29083270ca64a949f7845f27fe181401e843d086e157c3674017802e000402f82f7000a022200bc0050002017c17b866b008a000402f82f7000a53340aa80170a42181410782150e6a00f42bc92330a6e14cc298861f02de266410f416f85ca0de40f28115032241ec0b78255999a31347aa42158002017c17b80050cd9083e00291d882ab0004a2f805e824b0bdc1b48391073a0adc81e40178002017c17b80050cd60114000805f05ee0014a668521041e4764919929b000200f417b821f002e426462d9144802f038c1e0939f0d1229ac092820d02aa005a107c001008a017c17b819506f2113c0c880e909de27e44f8878713c106be84c90d304a506361fa86a5041d061652283c3080e05543b683330ee61dfc5c2415f94d60e5c15b901904ce) (ReplayFast.packedGroup 6 0x81e2f081ed042a06540fac0e504d1047e00284e5023d073e30286f30e7d047e000800500d2108c0298661007a0114467811f0742081a08fc001000a01a421180530cc200f402288cf00c6047c0e7418585a246a208fcb51027e0e540c24063800a01a421180530cbe07ec0228001007a19842f881f5212629ac1cb823903b24e7c3468267056e018c1cc94690aba1c7c1b58c91043e047c07183c083eb000400284e900d2108c029865f03f6011401e86610be2233c0fa80e71676027a0fac001000a01a421180530cc200f402288cf0cbe07d40fdc5290c421efc5af41f58be21e4c27481f520e23f1c13d811e83eb038c59d81f187823fa20e4cd0d1a1e326c60b802f191106be2f081ed16e62e545cb863302631e2c7f4409f9fb637147f087a31e9101c64fb863313e9014e002800100a614940e48001013e01c40008b79013f000423b80010262027c0298005035e198c37d875b0eae51cc04780bf011e00dc11f864309ca01fa098c001026201c409881f500a504c60008131036e0014276809f0e1e014c292806903e24f2c0e741b785de19a2098c507000a13b404f870f00d207ec098821501d227e43be89f6826307ec098800100a600140d787570df651cc292809f03e21d6c27e84ed0e1e01a40db8395040f04fc0e741b7836e149471c8b1d0416518419041fb826200040028053013e06bc3ad86630256473c84b8395067a12ca098c00129e604c20fac0010bfe181438041318002001404f805300d217fc30284e9103a04c411e41f18aea0bbc1a0828f23da19a204fc0530a4a0014000809f03931d445af8476813f000423b800509ca000494d80010c0a17fc0e480530a4a00149ff8b5f119a1d5ca398131011e027a098c5070e01027e04f80530a4a001446693ff0002072409880e505c6022a098c001000a01a41778351061e416407bc13f0211027e00080530a4a4ffc0028b5f0eae51cc46681c9013e0a84148955916b646ec80e854701ee04c204fc00503920004029852527fe027c0f886630a0907c629293ff16be1d5ca39809f119a02fc0458377006e46ec9fb85af040e07c429a85aa83bb007c7a241cf9fd207360928fa28393000494d800509d20724000800500a6149403481cd0f6619a41778243048229ac11e825721e107360e48001000a01a41228c5b0cda141ca79823c83930004002806903921ecc33482ef0119072600086050bfe014c0e486630e01072600081c9119e19b4283800500d208f40848351061e04fa0e4c03d000106160a093f682bf0e8423584670fad014e00082e300a5023607189f313c2269431d83391f45014e0298005000219a43368cb1035e4ffc466874b28e601140af8037011e07240468185095e0f148a24185835e1d2ca39808f0956061405f408d8002014c334866d19624ffc00288cd035e1d2ca39815f011e0734272808c839b000402986690cda32c49ff8005119a06bc3a5947302be023c28385f100d2073405f818f0f5a139401b808b027e081c1ca93f68393000402986690cda32c49ff8005119a06bc3a5947302be023c0e441cd9fb6391403c8fe0811f00dc150823907be5562046c00102be00dc022805319624ffc33480050cda2334283808b01ca014404682b300021814570408b806e022c04791ba839300040af803700a632c49ff8669000a19b40d7874b28e623348a2823f06e646ec01180f7075a0c648f241ab971e38a20afc045000a014c334866d035e17c4658800100d213a40b3815f0f3215d40e4415f839a001402286690be20004274866d0a0e057c12481cd00d2001402280530cd217c4000816709d232c49ff866d035e1d2ca398507039232c49ff86690be20004002815f049e0f2c0d580f30d1e077c0e7415f800a0004034929b02bd07360348005008a014c33485f102ce13a433681af0a0e32c40e687990aea12940748b3a839b001427480450cda141c33485f100d2073407489e1136e0cdc7cf8fa11b521e8c79641cd80a618bc00041c9a80a1a248f241ab8d122d0c07180bd11620c820c7c3cb030b03cc8dd85ae82ab13a408480e11675049635186a71fb5014e000818d00a5028e7cf91931c51014e000929b00a6028c022800102aa1e4c0008037024a12fc12c412580d200140008037042a0494130415580021e4c0aa416b8ba22824720904d1fb105560348001000a0114051805301ca085401b815504164b040418259213206aa0aac0a3000200dc02981250bba43f41e14125824a0002029c0010f2601a4002804500a6416410a84e5039903f64dd89bd0ed226fa029c0010f26014a03fc03727ee02341e2887280a70014272800500020114034905900fe0ff4029407f85960bdc122821502aa06ec4ad813e80a701140728001000a028c82c86050be200dc0348053049201fc07e81ff16dd03f60c78089042a2c2c07e82010859014e03480050be2000402280e50206028c82c86050bfe00dc0ee818503fe07d41058205078a24d43a2808d27ee05ac0298a3f092208ec10a82ed160617140e4418580d200142f88001008a039408180a320b218142ff81fb011208540c280fd187a07dc1008207099d07ee00080a3008a416407281dd047e40f20eec03704a20064046820503f6113c0a441af89f22d7a051c00509d2028c40981dc835743f40e440a384aa))))) (q (q (q (ReplayFast.packedGroup 6 0x114044808d000201cc96e80e309d22784a4e8fa31c8a0cdca01408d94d60e5c3c883d521e24064133868c81130004039847900d20014000807325ba011494d808c80e7011403480050846014c01d87310e760004330865f011241c405381d9016602d404f8073040e157205ad0710a521a3c10380bd0ab902ce07d8d12813f3f1c04f9070814f0224002803b076e01a421180530cbe000401e86610be21cc439d80a70a52492c5af84e902ce100404540a780020224002803b00d2108c029803d008a1cc439d80a7016a02cc272808a81f7334c3528d0c816700040448069000a108c029803b0e76011405387470cbe19847ed8fa31d623f047a4847d01660cbc1968aca816b00142728005007601a4211805300021cc437c9473007a198439b80b507261c3205ac6f9031e094438680192231029e7e390710cbe198404fc8d901cd0226000929b000a027c0ec8001049200ec1db80690846014c33085f1008a1cc439d810301124204041808f0ea61eac346846d016a294c10080e48107038c041409f800a139403480050846014c394803b00020edc2f8873b0112027c01e8731011601a4002842300a600ec00083b70be21cc40819473014e1e4407d803d0cc2108c0c7914481f70e8484b831d0d19029e002803b076e0004034842300a600f433085f1008a1cc439d84e902ce029c294808b0f222d7a053c4e901c6028c04489e104c6103c0d5409f9fb63f84722807f8aca00bc2dc80638302515201dc069000a108c0298001007610e4031850720e23f1c21e81ff219a4c6c952834d09d217c40af807f0966027c1ca813e814713a407189b681172d4409f940528e603cc0ef406387fa00ec03480050846014c00080630146029c01b807f011601fc23c40a780d2001405180630a4a108c029803b0872000427480e3042a27dc03f89f3014e15d44d240a78c7a0732051c0630a4a00ec03480050846014c00082ef151a4ffc0518037053a029c0b78aa30d1e17b412840a380c601a4002842300a600ec21c800109d2042403f93cb069a527203fc5ff0c0a197c380406380d200142118053000200ec03180a3006e01fc0ae806900020014031842300a600ec051807f006e10dc12c408b879a022c17b8d3914da11ac092868c8117096493a8437151a12c203fc0690002001421180530076018c05185f102be040c03f83cd011e1cd4258407f80d2001421180530076057c03185f10206198400080a309ca022c589807e814710e427480e313ee020c4f980a30c3a004483740a38c7a3f6c6e28eb100f63912041c4e90be2059c03881d91675018e01d8069000a108c029800105de018c14e80a7010649d41298a8d1545020e000829d006e0bbc01d8069000a108c02985f102be4e7c55182510bda1a340e4816e80c70004177803b00d20014211805309d20424031927501462a341a095f480c700ec03480050846014c0af939f00c607641a0868c80c70014034842300a600ec000803d0c0a042427482ef0872055409f940509420e9c10d8275061e20ac39f8251268a03ec362810110ed00ee041811f0a0e149403480050846014c2c580010076018c7e387bb04b1047e000929b00020b8c08f4125a1721adc361873e823f001427280630002001408f812b02d600dc12c80690846014c0418131024a000411b86eb28de14949ff8069000a00dc21180e500e62d6c01181290b5616cc4ed873282d700040318479025504c684c9093145104ae08f806300d20014211805300024a6c0954125824a2782095c4e901c627840469093024b27dca4e8130823f018c034800500020bbc08f80d5053a34a412985ed21321a04084411f810614949ff800105de01a40028423023e04ac18a91cf060209ac313829b0735047e00284e900020bbc03180690846014c08480a32126264c85c86b70d860cf439f40a384a642649e540838002020c03192dc810701a40028001023e020c16582f7042a05ac09280a28107000494d808282bb51a44b182588107047c041806300d200142118053000249d40ae8037052209640d786eb0e7e1b0c38d86250d1506be0008083046e01a4002842313b6014a0aed09309d229ac071939f293a07c208fc069000a108c02980832126018c000832705de0a7493a84e9023e04ac18a85e103da2d243488b23172e2e4c5b9881304120fdc5b5411f800a020c000829d09d2018c034842300a6424c08485dd21fa2e5c31c8b9281ef0cac1438adc8107000494d800100c64b740418069000a11e4046c4e90119020e0318069000a108c029800105de4a941a8927504a64b3c8b7850706260c549ff9099273e020c3458301006e20aa031c069000a108c02980010bfe181432f870100c5020e002800100d20d440ae830f09d203da031c069000a108c029865f000217c402281fb00c6047c84981d9039e07d411d9071010606ba0fac1cf000a047c0ec80690846014c84980630cbe07ec02285e103da06bc041881503ea08520e7c005000201a42118053043e073a0c2ccd319ce061460b421f80d2001421180530002018c3a3811f04721cd410f863510e9087e21185f10206081e0799472811f023ca39411f800a01a421180530cbe07ec0228001007a198430288cf023e081c10f423b8f2603941e08d0305ca0614724421f8e7e178438d8c210429) (ReplayFast.packedGroup 6 0x53149f3405f807618ac000869b00bd01ee169904c80bf013c6ac91391ca900ee193845f0ece00fc00880010076024402f807384de000c1698e4c80bf1a546e78ebb10163e1a01dc001007500fe000803f2162128402f803f0e7a1c1a01fc03f05f632c498a864080a701d403e80731f5500fe008807b00020224041820f2b0e00fc02981f905ce42fc04280fc8113004403d800101060b9c334931514ea1ebc3ae81bb041626bc042c07500fa39342a9820c8107004403d82e7000219a437086070e1217ac1ca8393070d01ee00082f3094219a453a875d20b206ea039c69d1fe500460398001002251a48f2846d1f7651a438f807b2a9a42a203dc03d18960572039c2ef002201cc10e94690e3e428c8548c2880e70044a34843128be4794183821d094200f403d8073042501e612e87890eee2af2038c5bb1fdd017e2ee8c2080771a8434d804f1cb1004602f8010802f41347f740118076004483881ff1f8d004600b803b0022256c0008ce923c90046000803b2b0e004400b82ef0cd21814a48881d00e20bbc33485f10106340c03c8fdf1fea3af4728802f03021d2203cc01b1c9201e47f240838bba0012038c34d01be13a4a0280708077063401d407d8d2a1a8c7d640758d4e142c34d8fb680770b8c008801700ea000401d91e5008b0e7c7dd403b800219a4302803b24fa4b8201dc011002e01d402280370076000433494910376340c172807d047e51a48f2846d064a0e9c1d4839500aa191435480ff020209dc50881d11fea05d47fc407d80ea02fc02240758cd20894000947509d201d41ac8355046611d403e40758cd251d4274803b0002524403883b5280901c6084801b063d00ee334909918b652c2008c18d05c6004401b80570002005c01d8cb10cd218140388d11231e441c119808509c242cc894811480e3015c06f81ff040a256c93c84e1216644a4088401185c6005c01d870f002201c435e93150002561ca3493ad241a07e40028c311a6634d444c8d0280e30e641d280710961004633485ff196200ec00b800100ea41bc24a801080eb000400b803b0e1e561c03a895b01c633a405282e50152014c1268935029901d633485ff1962000401d84a7092a4b5427784dd27760d4c038c34523c900ee000803b0df21bec0dd8d331a821a5c6a1403b85c600ea034c4f90ccd00ee00b8001196219a42ff860500d200ec02b80712016434c11984e110fe0522038c70721fa177422d82e500e203dc58d8331160d01c602b93bb2b2a228a01dc0690002260c334806901c6181401d8707041d00ee00b806901c608ac00082e5014a0e7c01d832508220e9c1e3827680d319a430285ff1962005c00080690472434c119801100e206ec93e81391412177422d40719a0604e423692ba80d30d441838351262a005c01d9469060a050c3f195a908b100ee01e80ff043a4514af98022802f000401d801701064792029c1ff040600fa01dc2f70d9a00ecaf180450cd2000400b82490522111c8eb91e4802f0bdc366803b2bc6005c022c6690002524430284e901c6028c4fc804513c22074ac3823d00e2247c00d8ff2808b1e140f2403b8d9a578c17b86690bfe32c400090fd0bba00ec02b8017201656542ae403b81c613bc4f8401184720a6c8059517049604bc58f400187fa0002002c075141e1dc45054001807600040348005008a014c21186030112004410e94690792023c17191e508fe51bc07d87950d160df41519019095e06a490640fb926a34e412940f9a2765712060c2d1083d02f6621830c816b167421940b398860302053c17d1e81027e3c2843a811f13e494c408d80a20782045c51f067d020e1a0838c80e70b64533405b8b96333a029c001007636fc01d80530a4a4ffc02d80010bfa180c0348005084601cc452875109ce020c32e87a706ae0a8c2b7821d05c64e0ca0a81bd0a8e16ca039c03b00a6149402d800128ca01140718069000a180c047808b013e01cc04691e4813f1a2c32483c0811f016c000803b0c06023c03995ab23c9023e02d80010076519402280e300d2001404183c10117392459a940280a7022402987310e6e016c000803b00d200142fe86030846022c1518293043a0b8c8f2938328de49d49ff86cf282a023c07c82470c8e04bc0b2810d0a71023e01d80010c0600f412c408d8d12139c32a408b8106000401d8603000a139c32e405380d20014000803b28ca011404180e300a50226000805f0075020e02d807380020b8c039407b8c96074a039c0010076180ca2c927508021a2c3248253043a1f6a02dc001116600ea029c0530f260f02029cfdf1c923ad403d8dc88077000403480050076108c029873b008a01cc21c87a100b6139404192dd011a038ca4e89f10b963f6a041c069000a016c272803b0846014c0398439008a1cc439d8729000200f41db815f010602240458fdb02f63f8202dc03b00d20014211805300e61e54022873b000214a444793ff16be1a2c2f6805b006e051c53284ae80b7001401d80690846014c03987950a5209cc345862500022d7c9ff888f008a15d402d408d814e125a044c5f108460f3404784af0e8e0612041c65f0cc2027c0414073800201a4002842300a600ec39d807301120234053c037043a0b8c8f2938324ea0c7400a93ff2ab10236000929b00d2001421180530076)) (q (ReplayFast.packedGroup 6 0x1602f85c9000a005c3b380010bc201fc048848100f612d40bf872b00fa45045be850710ba2194858883b0fde2dfc61087430dbe1cfc2c6850901023aec2918fdd01124c9c6e74089a78e16441b8408183420dc203ec4810b921d9c2b2872b16fa42c45bf874300fa393a03dc05f000a01fc00b87670bc201ec17a87670002141c2ca8091090217242b2817f2282217404087430a32257c5bf87b50cee2d3c1a28a0e810305fc98d80011b9e020489a8eba80f7017c002807f0122005c04485190e861724000856502fe450442e8865108e1f3c2cb81990342027c03d961d045101ee06a817f228221943e7807b271647446ce409f82fe4f0c6f340898b920004727856502fe1cac26c40818342549c97c837080ff0654002805f002e01fc3b385e1010214643a185c90d3a0b9c715856502fa000448b88690b26165c29e8199033a3bac0c59477146d02062e480011f5a15940ca8e4f02fa01f489687290f961fb49fd880315d23c3c0cc8133031603c4b2181d702c6109c98a407f832a005c3b385e100be1724002800100fe020434a8089013e330cadb8c730ec637ec0b98070813f17243b3800102fa330c639876300e301c455a4089864e117c17987670bc217240008cc30ec6013c60f8e4d1bce068456481cb0107062c16a4081800201fc17985c91c9e1594017817d01023aec06a8dcf271651543e587290f0a1fb498a81e703320674b218f0e8103146c0d094b5278501fe2e487430ed6393c2b2807d805e515a038c4290862027c5de405f802e00140008f5300be1a74797405f8ece07b402f931b19f203446c78e7b00023d4c03e8a7f0239017e2b2876703da3834017805f1c1a024c0008f530aca1d9c0f6874300fe02040388785005e51540bb83bc81033d4c28a81dd0a4615942f081ed1946327cac3848f09360c2428c8b4f163a19dc0cc81e280ff38340008f530d2a013a038c5e103da018e00080a316fd014e89d8d18800b1a9c00b87670bc2018c2e280010d36014c0028e311e6a141c0ca80a9096a1c443958b7d2162308436f873f0b1a148c00d8fa4800b1a6c0588071000a44d445540058b8a14349f587670a5a1e8c42785f1225e01fc28380d105ea13442ca800506225854040407f970e38f2038c0b12272065445540538d3601c47188e9d1e6a06840ca8053015101c634d876700e21a6c2e2807f0112020c98d8ded1c7a0684029c17f00a607f2044c50d0b8a14b4427884d225e407ca938b871d51020e2e28dbd1ab235bc240817f0a0e0bd42b281a10a26079a03fc08300fe4c6c9aa8dec81071434296884d203e549c0ca8dec80ff06546ac40719c264c6c89c8cd480c71a6c00b8001005e018c2098f3480c714342e2800100c6029c86f93c280c71714179802f0a1a14b41c4884f0be21f1ca3794b30589014e42f9140807705f40c58986802f005c01d805300023fbc061808880a71a9c00b803b00021a6c0618fb2802f005c34e805280bf018c048405380be00ec06c805f00fe00ec22f805f0ece014c0618cd70106017c01d801700e2030c2b28f9f0b8236aa038c03b0ece000405f80710ec611d40da90c6817f017c01d80bf01b3030c0a98e2a817f017c03fc09100761d9c04c80530186114c16988271ece21846df883301b1014e3b380010186014a038c0170d2a117c02f803b150216ec03f8e2b00e2393203fc03b2276117c02f80170e861d9c8f1803f1dd605dc0c885dd156901c606b8bd305e634ba02fc69b002f00ec000805f00fe01c405f8f87002e054c727401781220b340008016817f017c03f80710122000401d88051c9e0b4400b407180fe000401d8a811c9e017c0388f87059e34b46958767017e373c0418ff3076605dc01f8f0e817f000454081191c9d01c603f800100e201fc01d805f0aca0bdc0008a811c9e0c9c3b380530c060fcca378729005e51540bb92a91e1d01fe353805f8076000402f80c31f59017e01d805f000201fc06180a900f6054c718407f8002030c0548f6d00fe2014718407f8e5601fa02fc48300bd020e0698d150322050456f921680bf00ec22f800100be2a046718e3080bf000435082f301ae017c001801b1a5e2f4c7bf405f81ae491468f8bd300363f9a01dc0010076017c04180a59fde022634e8fa8810744ac041869d0111028e3b184751eed023e4738ede811300ec02f876708be00447b38e2b1d2e01ec0488cd708be00fc4738eea8107017c01d8767000234ac7d68ebb1c9e00440418f86810b138c01a81411116236a041c001297e1f141678d2d1a56005c048803f27463c3a039c0010d361a9c7d9405f80761d9c1ff80110d36000402f93670d4e3a7202fc6a71ed900fe17380f519f500ee7e78767064e117c008803b00be00fc70e8e4b006201cc92e80910e561b22039c03f00be000472786951c9900fe02f803b0ece0c9c22f801100e63e0c01f925d012243f43958181084100fe02f8767064e117c00880731f063fb401f85f680e7017c3b3832708be0044041803f012213543b3869500e5018e39580628107017c3b3832708be00440008f8700f600fc048405f8ece0c9c22f80110002017c34d8e2326ce37b202fc00119c61a6c8238ebe807f00ec193845f0ece497401f403b80be00ec00084d51aa6379c7278e4b0aca0104ad9851d203e5284752407da2c2) (q (ReplayFast.packedGroup 6 0x3a548238e2880f3004403983ff000203dc06c808500f1036602b851f06fe176c06c40fb873e531a042c0f700ae004428f837f00e60ffc0008035028203ec27187651466222ca49854b0a8a0a64042901881f74b9c823869f0d4a3b0207bc0730036000407b869f1c8d03de039801100024b9c823801b0d3e3aca039d297002201cc04640d989c61d9407d9492811b38ac0698896810b185432480f680e700440428e5100e6031439d85db094a1ea43aa87ad02da307c60d81011c8212942ed92e71bce050431782111c3a168c2d38031145a504203dc133010501ce00880851ca2023428f80570bb6307c60d80350282036427187651466222ca49854b0a8a137c32480730e6e01ea056c3dd105d023672080011c9e4b9c6f3851d18323074a8a808d1bf618ac800856b0fa61f5489788310cca20fc2c284c30982509401887f6811b379c7208001015a393a042c89700220314042817701190216062873b0bb612943d487550f5a05b41c28abb010a040628f8035028208440d98cf529aa044c3718b6e810b4b9c8a88001010a0b3c31780fc810b05dc04240fd82ee3b7a052c177014903ee2a585450c2a186c88682b1081503de886875506ad034e0bb83aa818b545417640a5aa2a3c3a04bc141291502368a88f10810b3c3c78080af1cd1004694b801080f31a9442b40698036391a01fc5bf00d10046000801100f200fc7158e31262638b42df8c0f0d9605040468de101a603dc8c893c91c520a642798085014a025c6fa408d8aca16fc04688df1be902360a08035181e1b2c4448199035a06a453791a5146638a2034c54109e6029201fc011000200fc07e8011007e01e4000931307fe050407d80d317ce464404686510b7e1a7c02880d3185a388c56f856500620314a2d872900d103ee0a080350b7e14b4426883b0d3e37b482a91f71c8e00c40418e22807f01e400880011c9603ec60d80f700a2034c60f803e81f7393c6f38035028203ec6fd81a5208639040418e1d00624b5c8fc40fb828200d42db8565183e306c4448199035a06a453791a51466390203cc011000201e471580d19c5e1a5c718407981f60004068801101f6000403c80fd8d3e395203cc01101f6000434f8ded149a01e40d28e0081f7004406cc0011c9e1a6472640a58aca1ee441e8869099619e42c9403f828243dc8c840118022029401f802f07fe03dc00080d881ef014406984e32276566a06cc82d21d100fe05280110002036401f82e481b30004068c03f175902fe288905c814b004400080a519c62f747d94085828200d404240a580220004052802f0d3e47dc75f40a599c60042042c88919ee06b40d4848880f322240cc869f0d4a29347604011810a01e400880bf1fe2348469180d302822f9c8c8865115be222405240bf80f2004405f90fd083a0fd205fc41d00a2034c01a814117ce46442c784e30ca202940cc8adf0e2a3432052c051018a49d403482cb0e760bb47c24079802202fc000803f80a2034c01a814117ce46442c784e52276148c9d588af17e6099c0d88489221a28c40f7811300f23a7c80584e08023000401f82e51fee3fc46988ebd05fe00447c494bf0f8a407c8fc92fb03322224788403f807e02160428fa8811f17c4a2440858b6e159401793d71322516c0c080d91dd500fe052803f1b7e020636a8e88807f36fc01f86d51f0500fe01f8c810b6e0204167808e810346a4a2285f10dca0bb201fc03f0d82455a01fc5b701a223740408057007e0212068c565059e46a4a2285f103021b9404840a58002034405286991fd9029600080a500ae03dc01b88a328d20b8c10e91e5216647bc23692c1298e17c427091a919620b4439d809081ef159436a802f0b6e500c4c8945b05a23b7c06cc72913160242068cfef1fe616dc86089911f0e0a0c78740a5800203440528ead1d723adc8f3925f1f91029600080d10daa02947ec8e3f1fd9029604082830c5e0292040c0811ef1034675d8fdd1fde0206017807c80e70a648d2910d00e642dc04086ce819b00bc8fb8e9c817f00045d540a585da029474b8de71d5a12645c785f1079102960528e2b1c9e3904056ce3f1c9902969e187c5203e221c7758f0120023c3a051c01b1c51027e206822c81275544af040899abe06746ae4083854a28ca040c6150ca901fe056817910ba489a03ed26120a901ee3d6846b0f4901e685981172106043a039c74f0f5501c62718cf280c700cc27180cd1139017e793817d1c45001602f80050002029402f800500e5017e00280170ece00040f6806305ea017c038809d2636372c0008fef19023c2c0b981950072003c530872b01a2160c75b885d0a3a124a038c2f5013a4c6c01c8a6101a21a6c78a8dd326ea3afa031c00500c6017c0388e4b225a1f2c82580790dae003a03cc0011fde01e434a8fec80f30bcc691832708be020a038c05f000a000403e405f802e0014000805e80c7005c3b385e103da0014000805f00c6003c581819709022a4cac38079156a0f44259846714d219fc03d8fee80c7000400b800500be1d9c2f081ed05e601f47f78e4b190205f4049802f00c6561c34a807f1fda2ad40388b3f2c9610d47c18b63044e0f6c57c406382fa00047f787670102018c3c294548103024c0be807f8ed619d433e84f680fb1a6c03dc72f1ca9017e7ac869b1e9d) (ReplayFast.packedGroup 6 0x41c07081cb12ea02246c88d7f033635aa083c01d000231cc1ec8106826b35241df8d90820f041c427813180162c24ad0852c820f1f1c3ef93c31a8e355463b8d48803b041c36d8d8a802702a400e850705b6494c9358a030be21ca40098a4f02da172c779401d807e02a405381970002007406bc14d019635144068d4881973b946b796351b29007616e8527061231cca7e8317003a006400980cb038e07141f8909120ca593201fc0a901ba029c05480d708be000409a814702aa01cc0ae8d4f1aaa055c16e80f10306351404a80011ab22f4401f8d51026200940188d4b23be0874901830725b20192098cd45012a15942dc80011ab2130ca2d882f0d361a5c394841b2622356c09886690ce64dec8838651164d055e0ab8d4482bb00bc000807321d105569028134828f545409ac1470002030c09a4147828e353c6a38bdb1a8a15ac0bc8484828f231444b40d7814e02a40a380d70002545403981551aaa2c24427883102b743a42608025006217c40b48d4a82af35542b2848482ab000402781550d2e06046de4155a7863b943e3959d1ba504d60a6813502aa351421f8d5482ab4f0c77287c51ade4e8c6e941478152029c06b8001028e05366a38ee51b05051e0008135028e05266ac802f00b5051e06b8ee51122351209ac17702f2353a098c04f1aad02ce018805a81571a5c8fb82ac8153029c0008db10a1e02a45f290e90062366483880b30a0502a605380011b62143c87f8d4c814f029c0988147015202ac0158001026a14b442788312a0502a60a38131014e00e42f28195015200aca8e810700b5050e0678a810285051e89581308287148c09ec611115d04c60538131027a029c0158001025d04f6015933106bd04c60538131027904fe01e91e504b20ddc2fc413d8002548c09ac50f0a1a3eca098c001014e00ac0978001014e00ac874850f2a2a225c0bb8ef0825f569c718412b8302016a07fc50f0a1a3fea053c0a7226a00040538b150d8e141c17a8fcf1d02174c53f819501fe1bb42b5802b10c504a6015805a824f141c2c5813509f61902053c001014d03e66438e0e81b305e421240a78252117c09580a70d8e03e406c801b003e1ffc7f3817d27164e345c787cb09e217c42fa904b0b063dfc39481b681f31b1c053801b005603e48f18fe71fc60c2c8e88f7e81f3543ca8a889702ee3c1a053c0c3014e4c0c00f40a781f2030c0158127000a41fc9e1912d014e3d647b08af70711049e07c80c30036014c09740f9803602c4287938d0186007c4c7812f000a04c4184961d18e653f416e831701f2055c0938013055246b41a841318a1e4e3400f802b058a04743e38177109e2e3c58485f11eb6587463982dd211a04c2097c3092c3a31cc16e83170382071c9868297046a37dc9788270825704a409586c71c2600ac097806f80de016a098d2f10cd104be98990e88257030c094c02b0d8e04a40278b1502563a3c177812f01ee174c0be938d171e13c42f884eb0cd104be015952300e654540858e6e825700ac2fa830b171e3afc0bb817d01fe545407b4129805604962f490e8823f2c2472a4117816641c208ac6971d35044e2868dd2822304243d4410f821e1a5c86e410f800a396a084d27d28ee1cec225410782fe05e408e41038036371a044c1db01110406b0081012965031e179873b018e113a080c50115a101be0b6817300de380207fc0011cdd03f60008eb281ef000474040f58e5246c206cc879089103461bc82f706ba062c068813d1d3e30f41f1873d0899034e1f380f1031653ec9e981be81a30de408340cd8a0e0ba409a866d0be21ca49f484c6818b01440e082bf0d51030628f933f0ec902960bf85bd0149001e024800708f6535c3f281a70ad612ec8e040bf88ca11a4a834015843a51a401b83ef002a0dacaac92c0815f0be47e3803723ca0874022839f01fe209203bc5070066457c17481350cda1cdc303807725c211b432d832502b6015459540a58342170c89b408d8a3e162a03cc0372ab2021a021c56d034a010a039c50d017d005e97986ad0221004694b8079002201cc00080170d3638c200bc0790022005c973807300021a6c0664079802201cc00b85cd1c56034c5c793c30be21f2c825808d0b0e0b9ca1d407380221a9c039869d002101ce008801700e600043a3807880e700040398011002e3e1c94b80570a3e0dfc0008e4f297e1f2c82590c11fe60b3c2e691a90be202340008d2b05ce03d43348b291e1d023604880c51a6d01ce03980010022023400d869b1f490236008801700e64a5c046407380221a9c03940818be24b02039c0730022005c973808109924b9c3a392fd1bcd02060398747000202047208e4f009a40043ea883f1b7e46ac72640818022005ca8a814100e64b9c0408001014a3c049e291e528d21f3402283d9104222340608090814b00bc02680af20020b443e987d501221f1c41f88bd179a46ac786408180023f74052802f08c501ce94b8011002e4b9c00080812a2a01cc03c40818102379a039c0731c3a39040188085a5ae4002039c0730f8a1f2c80f904b20023c040bb856b0b9a160203cce4f014a225a039d3c3297e03f2008d29700e6004403c82e50002021434f8e5c810b000417292e7208e1a7c762407980f201cc1ff800100224b9c04280d901a22f7406640858036)))) (q (q (ReplayFast.packedGroup 6 0x388a001c07500061a7c002802126ce3da203ac005260616249b380030d3e00142888e1727da2934677807480071a5c058804f00164c6c28880032ac200140108e1e8007002c98d93670162001405e800b00ae147c1bf86970a220ffc00193ed19de031a03bc0012ac23db203aced903321c9a002d047000901b60588ee4800b0014000806d26ce3c9a036c00b00da4c6c002869f1e3600c4005803322be05b402d406d80da0014702803101f101b60058005003e01b402b851107fe147c1bf81272ac23812036c00501620004005806d263601dc000850b00ea3d7a036c00106cd001606c800b00224c6c06f83ff00020b742e580a9021e12b49bd8355054e0a5418380050d2e388c72a8c2d00621594704901d00fa1094a2d8e4702da1ca490a8cb10cd212340369002800b02a4005801105ba001498d80f501d102a6005801126360b7400280df05564a3c697937b0bba30c405440f58016004498d85cb05ba037c1ff8001021e394c61384ad26f615940188355084a516c183816d0e5238240449315290a0d8206cc00b00224c6c00080e11c4600c42618835209600040058011263630b406f83ff05ba03d472e86a11cb249749478d2f1c7a0c1c18280d9171a0eb4700816d0ae6521207ac00b00220b7406f83ff2425038634b869b01c102a6005801101be0ffc01a80a881c3002c008931b01be0ffc16e80f505564dec1ac8c3101c103d6005801105ba4c6c06f83ff184e484c72d40e981be389400182ab26f5024e02b851f06fe00dc0c4939101e215cc8fe81bd012503662b580d881c347248c740cf819e002a06bd6331d1d033e14e80df019732a400540c980f61582009c54b0025031e0608df2817b006c44240b380ae4b8a054c1411ed64872053c0df094245f40c88141037203249d2407381121772030c21d00c101b625c92ef24f101863148250802733d40e3831b218d003e2a28b1e8017000400780130206002c0ca806080171a7c00540618026003c000908700d9004e009819500160c9c030828b0025018600981950026280400980610002003c05e8da3006236f40558d951b0605c402d40618d3e004c0ca800a8027000400780131ab201846ca817d029101860008013001e35640178061190e374a030c013001e00046ac95151b0605dc0a440198032018416391d7058501be8f280a9027d004e34f8012801f01bc053800f00e6065400d80010d3e346405981171efd02ce000801b1f8609f4166834b045d01ce00780a7064e0a2a007c06f001e006c01580012b4e391a037c00f00de01cc0ca802b00020492054c60320b61122039c06f0152029c193807301ce00040078f3b1c2615ec6f640738002548c0a58073025205e4a8a8af080df031c05980a9001e00ac0009523032a384c0379312818f02cc054800f014e2a0401580010d4a1a9c72c8e5d094a1cec1f98e2321d2016c99d827d262605b441c85db0f86523c57f40b3816602a400780a70056000406395230a5613c4283802b05d23df443140c7864e03a471e8e13115e174c0bf819922ba1fb40378853023d02ce054800f0056050c0008e3d21d2016c98981792a2a3802055c523019e04f2007c00f014e006c000869f28060b441678fc31efe517c6258a231e0d00ee171946923ca4b0412c831708da1222007c0a7001e1a7ca0188950002500c167803b00561a9c00091f71d1e18bc762403ba8060b444d58ea8801f02a4055800f0132029c1939403018e03a42f385cb0bbe00ec05940c7a8060b3c01586a7000243a428680ff0c5e3e32055c05d0132029c19380ab01d258e4059c02b20fe0b12055c0a9014e003c0009403059e172c35389912a2a3c643178ee281531a7c053400f801e02640538327015203a402e96391bee225a054c0a9001f00ac6438e61001d02a6053951500021a7c77e91f4802702ac009800b0152029c2ef80b31aaa00046ac82f30d3605ec5238d5b0e5205b42518110816700bc00080b3005e4da40be850f029102cead38d948157029c00980a908be002c65380ab0002035c17980010a3e44ec02e93ab115e30145f991d30936490c277844909b64eec2a281f31d3e2d12055c0e128fe02ac85d8d4902e6351a055c0010292143c070961d18e606641ec85cb26fe1f1c3ef93c3116e351a009c00b0152064c009401da00a4dea009c0a70026007467f806c81130bcc084873b0be64232036c01b21fe354200ec01b1aa200bc2e5805b132201b2009c00b0152064c00580a9014e004c000801d17a2580200ed023030e545417984a1021201cc027862b018e21ec00e403f85d64d4481e401d8d2e14b46e985c51bb1004e00080a90016029c22f80131986478c00e814d1dca368c0bb940f189500765e88d4b18962dc47eb4013814e004c0188d590216360a009c0310152478c05380aa801702a4005811b001600fc05480a7002600746c58d4f2c6a359200ec001003a05fc009808901963562044c8972c7a143c0598d4b01ea3eba00ecd49005e04aa009c0010026006c0448d4f1b7a36d40be850f0039022618494fd00320ca4044850f02250226009817f0036007444b8d50803b004c8f085d30a5a213c3e388312786056a009cd491b16007c0c0961d038204d2005c0a7007e02a40098089003a141c000800b219204c4427912f0172160a044c01d032e) (q (ReplayFast.packedGroup 6 0x4cec41a904b05e60644250812b00aa19c4a8a810b0ad6330c405805b001e04242e6857f0e524d6c2258fcb08e206ea007c51f05e60644250908d0e76176c2fd860126b6112c3d487ad06ea422c550800e8273044499d882f0a3a0254044958f01ee5454085856b10d5007600281110256015428e8091267620d482582dd0272060ca8a80f70aca16dc91385510afe106c39580b9021213f4256920d290a47f458c8b1b03ee0074277413985ba4cec41a904b105e024402080030216489c2b580f72b6a02ec2c087290e5602e40cc85b50212265425690170f5a534c09c40bba03e406c05d88e502a1001609580550ce200d40a080df000a0b740188141006a04ac02a814700b6130c417883b293e022402b878d11b6000c085856b0285051e06f82ab17aa463a0a1c03101be016c2fa93d7057a16d42e68729021212b49bd84510f59018e338806d00c6004403c80770286009c3e987c722422f3416582d10192024407888b907ce3f3422e832480c7398404880632c024bf40644005894206440538004828701e490c8076827b0b7416192ef2411022e04583ac826b087416b917723be0c1c18281e8802b228ca3483ed0029048e09181108007000c176412d800604b2098c00317e104be0018c7c8123000c048412b8006306a094c003183104960018e4e823f000c60e411b80063d4a08ac0031939044e0018ca08223000c6a9410f80063832085c0031bf504260018e50820f000c69641038006328a07fc00318a103f60018fac81f3000c66b40f78006392a07ac0031e9d03ae0018dca81d3000c6e740e180063ea206cc0031e5d035e0018f54819f000c73440cb80063c3a064c0031dbd031e0018d7c817b000c77540a980063eaa051c0031ea1024e0018dc08113000c720408380063e7a040c0031b1d01ee0018daa80f3000c7b340778006367203ac0031e4101b60018e1c80d3000c7c34063800632ea02fc0031c55016e0018e4c80ab000c60f4053800639ea019c0031d6d00960018e888043000c627401f80063ab200dc0031ad1004e0018de680173a5c001c003005e002c02a801126622112001c06903aa008400f80010016000c01284e300c650d401a80130bbe4c4c72a8b4521d2291c84180310106017a009c0010042000c012801b00a6004a012c01b0016000c010800100d9000e01080690bb2007c0018001001637b40128033003603f40ca8ea902fe11f402d910100621fbc06b807b03d501a601080030002002c0348ded252e03da02ac01f0c5629f400540258042000c000800b1bda4c6c74e402197ba0154010869f0016015406a8011004a177c00f8e2d006a01d427185230eca2d1485990832252291c0b692f2804b0154287869f0a4e002c06a85cb003e000400d812f27da38a4012803110a21d9470b88490a7a0322009c01f0016148c3b283ff002501d6005805501aa028a02ac50f00aa01dc03c80750bb2143c34f852d109e44bc00195411402398a03cc01f0006002c98d8de921d205ec01887292362377a03bc05500ee01d4287869f00061764296884f225e006c1ff800b1d2a43a4aa080311cc6024c7424077800601542ec850f003e002c98d82ab00364dbc8748de510a2009428f8a3310921d94099853d0ac1015602a8077003e000c005931b0152377203bc07700ab1a7c02a40778006002c98d80e11bb901d6001845480ab000c00580111ce9007e00180010016007c02a8ec101aa00447ae80750e5e396203ac01f00aa000400180211d81015600f805500ea002c06a93030016004400086a51e6901d602a801f000600bc03a933101ed01d600f800300020154005801100ea015c03b92e31d1d01de0018001005e496c41a904b0016004406f85cb132239bca8a8ebf0d42489c762816d030212b40448ea880eb015400f8003001600440008c5d09ca172c4c881a31cdd01c614e87e680db4c9c72340558d4a0152034c00b01aa004400093271c250156005805501aa007c00093271c61015600f80030002002c6f6931b069d007e34f801e80470b1c0758022803f143c87f800b00aa4c9c00f86e880ab007c001811480434c9c005401f8006002c98d869704c9001603982168007411c0058005064e000c0588001015e002c0028327002202c402a40058042001400185110002002c00f931b0e8e0be479a9505109e213404e87df203e5374778401f80020014001800b1c62396414e82ef003e015c0348e132a0a20344278e0110621aa426084b90be2094ca6a868080d3033c001401f800a0004034400580e202c400f800503aa0156072806d0016000c01b80b107fe00048f2821d008a0e7c1288325074e0ea402a862900f101c6001801f00ee002a036c2e30005007e036801e8043000c6df800a803f002c98d8161000500160028021003e026400180b1001601d40728071083101d603680048043000c005801101be0082002c00b016201d4008800501ca002c00180778162000405740058016001403ac00b000600dc288829d27da213c4188081098100866df829d01950016008800320e20b82001c00526aa0084001800126ce3e32010c5112ac21444002800300ea002c02b851f06fe00841ff8001101a0304771407580360004ab08f7e80431444010800300ee1a9435f402180424c0c002402180164c6c001800126ce) (ReplayFast.packedGroup 6 0x46a003c001000e001414480ca800f2804000800526060492002c0050032040c64f800f0102001c01c803f001a19c40588507032a0ba45008091015e047403a82cd00fe00c407a808503ba147c0468641003a15bc10c82230d9e01146db80a2808b147c320856f0a0e02341748103193e18043b288810b5a166406b886d1659001e00c80b1000e00f4007800d000a19c410e82e328d24794920808102060394236804522ee46ec030921c807f0064006800501b1006628e85cf00320ba49a7816d00ca00e477b803f001a001433880b101ce02bc064804b8062033201fca010031009e17383e7117209b485f4019a606009c01f85cf0032012c02a812b021600d406880f1031601b49e98031010a022402b86a9002f062c07894b3117242fc1108016804f009c01f85cf00324c0c0854027807e4c0c2e782ff001a001433880b101ca012c02a812b012200d423e80a502fe03dc01389c5139227044bd8105017e206c4b884af13960f342ad9301010e134c4e340178ff6005a032c19b0ad65504033885c807f003401bd30300bd009e07881c3064a0e9c3c7401d85863244792881900c900660cd9541264247e200ac17302fa042a007c57b001a001491580d8801b0034981800d001e009c04c80b1000e14748f282fd25ae43d2007c00f0d0e0032007c00d013202c400380050102040c14e800f05de0874451917701de01ca007c005001a0264058800705de18ac01e867103ba139415c860b293e1104575400d801a15ec0068005267620d4825800f0a0e0bd40ca809d023a04b42b580b90b09003e058800d008214740568006801b003400280b1001e005498d803e802b0c9c22f80050206020406d8018801f00340888dbf001a0bbc0888037000a043c02a832708be0a2408580d101220054002810f02fe016c2e786710112139415c949f0c16003c810883d171244bc0868587082e2d72006c0050162003400e85cf263601dc0188a7f032a04b4066401da6360202006c01d064e117c28e80b1000e04442e7800d01220bcc02a804d021615ac0cd954110ba05cc033d01b290e02ea026c18b012d0036058800702fe01b42e78035006204a408f8055064e117c04a84c305124cac9a3882f106a20e408580f70ad2159c80f883b209603040e1858701121cb402693f1284a150c307860d0d6203b4006821900ca4aec8dd82fd075e502c0cf8816803b0014058801d0222020401fc28914fe031a00ed31b0ce202c4003806d00b600c4261882f1076527c0448057006a0a240858065097203c402a832708be088416e801d012252cc0c5946d27a6005c3fd90be803b0b7401a805700ca0884036803100b6130c41a904b0bea173c02a832708be05fc9138ef301ee1ca40e18669011605141424019853a04d2007c60b15350016002802f003207540588099000e003c28e801101c6007401f816d03020244033933b106218bc2ee807080cf0604048945f118900fe93192268033001400c8027008207540588099000e00f499d8897107205b40c087c30122019caf18379026622d200cc1d50162001404c8007001e01240758131005e15942db807d012600bc193845f23ca0874183803f012206049eb4005803202c400880050a060064008804b00bd0016058912b0009006600c80410a3a029c056d33b11aa20ba053c0b11f9e001200cc1d5016200640038111009336fc0244019864e4c6c0c9801880e3009c8e1401d81c248ac075401981ba01ea007d12b03aa02c40078007003a19c40538327245601c4049851f043a479417191ef01f6006426e84ef0c06471a053c1d50162003c01791e710721f3c0538bcd2a2a02f2053c1d501620074007845f000e479c417883b203e1474027949f014e330c10e91e505fa43d4098803f0125029e0ea80b1001e026e8f388390f9e02440c093c2803b02c40ea92970039025e17382d480e729cc09e4061807a0182038c0ad23cd018e0bb8f8480933214008400f801e0124025d22b022101261938010801f001c00e800f00be545416b95fb240e46c2007c00f00be13bc088933b105e407c02086710a3e526428e8cf0801f147404a923d0092012c7148d4d267620bc80f883b2a2a4fc46fa856b001e1ed2025c29f09ce0224088933b105e20ec9f886090c061962024c08900b60444868949e803b001c00e80b3002100760038dbf00e20042007c683016d001e007807502260454087802d003a036407282ff059e1a64a5f80a30f9a1f143e588070fe6407c80d904b243240ec8fc900101020024025804903ba00d4a518279067608b434e845707620e3c414848703021544003401d801e043c03a804f003a4b44040401d805a00d42fa84c110721f3c8a780911986026c0b68177023a03c41f394b3217e2bf40908016801f14740318005001e004407186d5002200b403d933b112e500c418816d02ee0b2c38c91c3017a448c54e937c801f018c002832708be013c00e92d10c56003c25486c1026217d406f89fe801f06443158671008613bc2fa800f153254bc54b40438322128401a80df014e01cc04b401d898a0242007d6011189001603180050022048c02f400580aa018c28e800502220074250819105e64cec4178835203e406c423904b001e03dc2b285b71d4a15fc39496010896042c1ec81a529b6010a007c1390222))) (q (ReplayFast.packedGroup 5 0x30c06a8007021e044408580150ad64d22003c0c3000e225a004c11b0a2a0772001c003001a002406c8195006d0036004800d001e4c0c0ca8055006a01442c782e7016a0c5c03680d30062042c00a838a801f002400685cf032a4c0c0958055022204dc99d88351072412c3e195412332042c026805a801b0024006803500a206540878c9f0206179c017800f051a04740c580f10d524f4c00b400f832a043c2f385b701ea51fc031811c801b065408785e701420202004c009001a017c993800d01b2002402f80fd00f6003c041813701f21b2c0488a01022e02f403c814f20c603840548527024d003e06c852300f602440bf86410ac64d22006c00f264e003c006800900aa02440bf80b500da00c4995934701ee15ac062810a801f00340048091001e0444048817f0b9e04c408b804b00ed003e3ce916526750036004810f264e3df40488081001e0774023802b267600340ac8ba7107201d405187c305f2180c509400f8102024402e800d8072040c015933b106e20bc41a87f32036412c91380f52a3a04742b5800f0e5216b408b82e90be201d4011827d059a47fa004c00926060362004ca1d0121000e001800d00122a043178109024a312c34a85d680132a04092806d0022044499d88370fe60b9c02f827d0052056400480190d3a042200cc73b28fa0db40478230801b000c0068191007a1aec97e819102760bdca34945f05be312c18b83e1025e51cc07991dc801b000c00c8079005a00345fc80bc801b003499d8ce1107100660018011003201dc008801d17f2031a00ec2cf00c5006697e8bf902320322001c003013600444028055022204ac092933b105e20ec00e801901121ec42eb401d807a2f8489d805d00dd000e04880031cc2054c0924003803a000c0a9806c800700ec00881530222017c044802904fa054c023933b2b1e20bc41c80f710761f0ca8a8caf00d6042c001855917dd00ee01d80ab00d900ee008803b0156044201dc09102a6017c13e82cd0a46017499d8837106a201c825803b02164ac4a8a82fd01ee154419d403ba67620d482588370fe6201c02f827d059a00a40088179001e489c07b925905fa056419d8009013d00760488619143a01e200cc03d027e016401d400782fa155a002c001000a00640748041000e03f400e815900d1007600280010032001c07e80b10a060494a01889705a205dc048945f0195001e0028001003203a4015800701623f3c092804f101601a499d8897107205dc0c087c301960244b0990f880330014000800700224c6c09286dd020e012403480430c320242007c56b02f256d2006c01100f5001e00380050002) (q (ReplayFast.packedGroup 3 0x24001800700164c6c00d400ba67620d482582f51f9e027402993f3019d00260058003002600340048012801b000c003802101fe5454019800d0092010c01284cd01210036a8a80330aca16dc017801b009e563c31593d7003e13bc0c081010121002e001801300064bf406740078006001c0058a01019d002e00180072256014c0b9856b2692006c2e780af00960092003c003000d00269818052800f004c0059403112e0b440b681770122009c0674003800644d400180c3000e00349818008800f001c061800f021e57e4adb809102fe035408880f70aca4d22007c007112e0604adb8090801b049428a8088800f) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37600 : (runProg 6 (evenMask 217) (s37600,get4 s37600 0) p37600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h56 h74 h85 h98 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u110 := (R u46 Z2329 46)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s37600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z818,(R (R Z4871 u8 8) u42 42),Z818,Z818⟩,⟨Z1507,Z6030,Z1507,Z1507⟩,⟨(R u118 Z2578 118),Z6930,(R u118 Z2578 118),(R u118 Z2578 118)⟩⟩,⟨⟨Z185,Z3827,Z185,Z185⟩,⟨Z1005,(R Z5129 u42 42),Z1005,Z1005⟩,⟨Z1622,Z6277,Z1622,Z1622⟩,⟨Z2817,Z7080,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z495 74),Z4312,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1170 u21 21),Z5415,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1895 101),Z6526,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z3052,(R Z7362 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u46 Z691 46),(R Z4757 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1355,Z5750,Z1355,Z1355⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z6775,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,⟨Z3277,Z7538,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4982 u42 42),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1525,Z6082,Z1525,Z1525⟩,⟨Z2641,Z6955,Z2641,Z2641⟩⟩,⟨⟨(R Z272 u38 38),Z3873,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1029,(R Z5156 u36 36),Z1029,Z1029⟩,⟨Z1646,(R Z6319 u104 104),Z1646,Z1646⟩,⟨(R u56 Z2876 56),Z7119,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4488,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1193,Z5463,Z1193,Z1193⟩,⟨(R u101 Z1996 101),(R Z6610 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z3143 121),(R Z7403 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z733,(R Z4785 u8 8),Z733,Z733⟩,⟨(R u91 Z1387 91),(R Z5780 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,Z6802,Z2420,Z2420⟩,⟨Z3306,Z7655,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z5075,Z920,Z920⟩,⟨Z1545,Z6121,Z1545,Z1545⟩,⟨Z2675,(R Z7001 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z336,(R Z3992 u8 8),Z336,Z336⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5215,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6386,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u121 Z2937 121),Z7168,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4568 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1232,Z5506,Z1232,Z1232⟩,⟨(R u44 Z2175 44),Z6700,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩,⟨⟨Z765,(R Z4815 u8 8),Z765,Z765⟩,⟨(R u27 Z1403 27),Z5872,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2441 44),(R Z6848 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3353,Z7701,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),Z5101,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1570 27),Z6168,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u118 Z2797 118),Z7054,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4084 u36 36),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1127 85),Z5372,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1817,Z6490,Z1817,Z1817⟩,⟨(R u121 Z2974 121),Z7316,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z660,Z4672,Z660,Z660⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5636,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z6734,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,⟨Z3260,Z7488,Z3260,Z3260⟩⟩,⟨⟨Z787,(R (R Z4849 u8 8) u36 36),Z787,Z787⟩,⟨(R u85 Z1475 85),Z5976,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z2485 u104 104) u110 110),Z6889,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3446,Z7787,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z822,(R Z4882 u8 8),Z822,Z822⟩,⟨Z1511,Z6044,Z1511,Z1511⟩,⟨Z2594,Z6935,Z2594,Z2594⟩⟩,⟨⟨Z189,Z3837,Z189,Z189⟩,⟨Z1013,Z5135,Z1013,Z1013⟩,⟨Z1630,Z6293,Z1630,Z1630⟩,⟨Z2850,(R Z7087 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z500 74),Z4364,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1177 85),Z5431,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1958,(R Z6570 u104 104),Z1958,Z1958⟩,⟨Z3100,Z7369,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z702 74),(R Z4762 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1368 27),(R (R Z5756 u36 36) u42 42),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2382,Z6781,Z2382,Z2382⟩,⟨(R u56 Z3281 56),(R Z7545 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z896,(R Z5018 u36 36),Z896,Z896⟩,⟨Z1529,Z6093,Z1529,Z1529⟩,⟨Z2646,Z6973,Z2646,Z2646⟩⟩,⟨⟨(R Z295 u69 69),Z3877,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1033,(R Z5163 u42 42),Z1033,Z1033⟩,⟨Z1650,Z6335,Z1650,Z1650⟩,⟨(R u56 (R Z2880 u54 54) 56),Z7126,(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4516 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1202,(R Z5470 u36 36),Z1202,Z1202⟩,⟨(R u101 Z2000 101),(R Z6621 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z3158,Z7410,Z3158,Z3158⟩⟩,⟨⟨Z751,(R Z4793 u8 8),Z751,Z751⟩,⟨(R u91 Z1391 91),(R Z5799 u42 42),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2429,Z6820,Z2429,Z2429⟩,⟨(R Z3314 u120 120),(R Z7662 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,Z5081,Z924,Z924⟩,⟨Z1549,Z6128,Z1549,Z1549⟩,⟨Z2682,Z7008,Z2682,Z2682⟩⟩,⟨⟨(R Z350 u69 69),(R Z4008 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5297,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨(R u121 Z2942 121),Z7295,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4588 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1239,(R Z5544 u36 36),Z1239,Z1239⟩,⟨Z2211,Z6716,Z2211,Z2211⟩,⟨Z3236,Z7457,Z3236,Z3236⟩⟩,⟨⟨Z771,(R Z4819 u8 8),Z771,Z771⟩,⟨(R u91 Z1423 91),(R Z5922 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2445,Z6855,Z2445,Z2445⟩,⟨Z3375,(R Z7708 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3752,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z970 91),Z5108,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1585 91),Z6239,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),(R Z7060 u104 104),(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4152 u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z5376 u36 36),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6501 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u121 Z2978 121),Z7334,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4708,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5663 u36 36) u42 42),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6740 u104 104),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3265,Z7507,Z3265,Z3265⟩⟩,⟨⟨(R Z802 u8 8),(R Z4857 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1482 85),Z5986,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2516 121),Z6896,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3469,Z7793,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z826,(R Z4889 u8 8),Z826,Z826⟩,⟨Z1515,Z6058,Z1515,Z1515⟩,⟨Z2616,Z6942,Z2616,Z2616⟩⟩,⟨⟨Z193,Z3858,Z193,Z193⟩,⟨Z1018,(R Z5139 u42 42),Z1018,Z1018⟩,⟨Z1635,Z6305,Z1635,Z1635⟩,⟨(R (R Z2856 u117 117) u120 120),Z7094,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z507 74),Z4428,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1182,Z5443,Z1182,Z1182⟩,⟨(R u37 Z1962 37),Z6586,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z3105,(R Z7376 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z709 74),(R Z4773 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1378 91),(R Z5767 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2401,Z6788,Z2401,Z2401⟩,⟨Z3291,Z7563,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3633,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z907,(R Z5026 u42 42),Z907,Z907⟩,⟨Z1536,Z6100,Z1536,Z1536⟩,⟨Z2651,Z6980,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1037,Z5175,Z1037,Z1037⟩,⟨Z1654,Z6357,Z1654,Z1654⟩,⟨(R u57 Z2929 57),Z7141,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,Z4532,Z560,Z560⟩,⟨(R u56 Z1210 56),(R Z5478 u42 42),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2096 121),(R Z6626 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u118 Z3186 118),Z7429,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z755,(R Z4800 u8 8),Z755,Z755⟩,⟨(R u27 Z1395 27),(R Z5815 u42 42),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2433,Z6827,Z2433,Z2433⟩,⟨Z3321,Z7678,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,Z5089,Z930,Z930⟩,⟨Z1553,(R Z6140 u104 104),Z1553,Z1553⟩,⟨Z2689,(R Z7015 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z382,(R Z4024 u8 8),Z382,Z382⟩,⟨Z1109,(R Z5331 u42 42),Z1109,Z1109⟩,⟨Z1797,Z6458,Z1797,Z1797⟩,⟨Z2946,Z7302,Z2946,Z2946⟩⟩,⟨⟨Z642,(R Z4616 u42 42),Z642,Z642⟩,⟨(R Z1249 u120 120),Z5587,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2220 u108 108),Z6722,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3245,(R Z7464 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z775,(R (R Z4828 u8 8) u36 36),Z775,Z775⟩,⟨(R u91 Z1427 91),Z5956,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2449 46),(R Z6862 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3382,Z7725,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z172,Z3757,Z172,Z172⟩,⟨(R u91 Z979 91),(R Z5117 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),Z6248,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,Z7067,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4252,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1135,(R Z5385 u42 42),Z1135,Z1135⟩,⟨(R u37 Z1879 37),Z6514,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2982 121),Z7341,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,(R Z4737 u8 8),Z674,Z674⟩,⟨(R Z1330 u10 10),(R Z5678 u42 42),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),Z6747,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u56 Z3269 56),(R Z7514 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z808,(R (R Z4861 u8 8) u36 36),Z808,Z808⟩,⟨Z1496,(R Z6000 u104 104),Z1496,Z1496⟩,⟨Z2541,Z6917,Z2541,Z2541⟩,⟨Z3491,(R Z7811 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,(R Z4902 u8 8),Z830,Z830⟩,⟨Z1519,(R Z6069 u104 104),Z1519,Z1519⟩,⟨Z2627,Z6948,Z2627,Z2627⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1025,(R Z5151 u36 36),Z1025,Z1025⟩,⟨Z1642,Z6315,Z1642,Z1642⟩,⟨(R u56 Z2866 56),Z7113,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z511 74),Z4460,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1187 85),(R Z5454 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1972 37),Z6596,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z3118 57),Z7397,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,(R Z4781 u8 8),Z724,Z724⟩,⟨(R u91 Z1382 91),(R Z5772 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2409,Z6794,Z2409,Z2409⟩,⟨Z3297,Z7638,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3641,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z913,Z5066,Z913,Z913⟩,⟨Z1540,Z6110,Z1540,Z1540⟩,⟨(R u56 Z2658 56),Z6987,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z324 u8 8),(R Z3976 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1041,Z5184,Z1041,Z1041⟩,⟨Z1658,(R Z6370 u104 104),Z1658,Z1658⟩,⟨(R u121 Z2933 121),(R Z7148 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4552,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u56 Z1219 56),Z5487,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2112,Z6694,Z2112,Z2112⟩,⟨Z3197,Z7435,Z3197,Z3197⟩⟩,⟨⟨Z760,(R Z4806 u8 8),Z760,Z760⟩,⟨(R u27 Z1399 27),Z5850,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2437 46),Z6834,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3340,Z7684,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3727,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,(R Z5093 u42 42),Z934,Z934⟩,⟨(R u27 Z1560 27),Z6156,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2696 u120 120),Z7032,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z390,(R Z4044 u8 8),Z390,Z390⟩,⟨(R u85 Z1123 85),(R Z5354 u42 42),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1812,Z6478,Z1812,Z1812⟩,⟨(R u57 Z2951 57),Z7308,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z648,Z4648,Z648,Z648⟩,⟨(R Z1253 u120 120),Z5606,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u44 Z2230 44),Z6729,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3252,Z7481,Z3252,Z3252⟩⟩,⟨⟨Z780,(R Z4838 u8 8),Z780,Z780⟩,⟨Z1447,Z5968,Z1447,Z1447⟩,⟨(R u44 Z2453 44),Z6883,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3390,(R Z7771 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z176,Z3784,Z176,Z176⟩,⟨Z989,Z5125,Z989,Z989⟩,⟨Z1606,(R Z6262 u104 104),Z1606,Z1606⟩,⟨(R u56 Z2811 56),Z7073,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4292,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u118 Z1140 118),Z5402,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z1889 101),Z6518,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7348,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u46 Z681 46),(R Z4753 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u74 Z1350 74),(R Z5716 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2325 u110 110),Z6768,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u56 Z3273 56),(R Z7531 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z813,(R (R Z4866 u8 8) u36 36),Z813,Z813⟩,⟨Z1503,Z6021,Z1503,Z1503⟩,⟨(R Z2563 u54 54),Z6923,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3510,Z7845,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z819,(R (R Z4874 u8 8) u42 42),Z819,Z819⟩,⟨Z1508,Z6038,Z1508,Z1508⟩,⟨(R u118 Z2580 118),Z6931,(R u118 Z2580 118),(R u118 Z2580 118)⟩⟩,⟨⟨Z186,Z3828,Z186,Z186⟩,⟨Z1008,Z5130,Z1008,Z1008⟩,⟨Z1626,Z6280,Z1626,Z1626⟩,⟨Z2819,Z7081,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z497 74),Z4328,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1173,Z5417,Z1173,Z1173⟩,⟨(R u101 Z1898 101),Z6530,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3074,Z7365,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4758 u8 8) u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1362 27),Z5751,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6777,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u56 Z3278 56),(R Z7541 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5005,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1526,Z6084,Z1526,Z1526⟩,⟨Z2642,Z6957,Z2642,Z2642⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨Z1030,(R Z5158 u42 42),Z1030,Z1030⟩,⟨Z1647,(R Z6320 u104 104),Z1647,Z1647⟩,⟨(R u56 Z2877 56),(R Z7120 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4496,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1194,(R Z5466 u36 36),Z1194,Z1194⟩,⟨(R u101 Z1997 101),(R Z6612 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3144 121),Z7406,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z737,(R Z4788 u8 8),Z737,Z737⟩,⟨(R u91 Z1388 91),(R Z5787 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,Z6804,Z2424,Z2424⟩,⟨Z3309,Z7656,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z921,Z5076,Z921,Z921⟩,⟨Z1546,Z6122,Z1546,Z1546⟩,⟨Z2676,Z7004,Z2676,Z2676⟩⟩,⟨⟨(R Z347 u69 69),(R Z3996 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5216,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6388,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u121 Z2939 121),Z7169,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4572 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1233,Z5507,Z1233,Z1233⟩,⟨(R u44 Z2179 44),Z6712,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z3219,Z7443,Z3219,Z3219⟩⟩,⟨⟨Z766,(R (R Z4816 u8 8) u36 36),Z766,Z766⟩,⟨(R u27 Z1404 27),Z5874,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2442 44),Z6851,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3359,Z7703,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,⟨(R u27 Z954 27),Z5102,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1571 27),Z6233,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u118 Z2798 118),Z7056,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4088 u42 42),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R (R Z5373 u36 36) u42 42),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1854,Z6492,Z1854,Z1854⟩,⟨(R u121 Z2975 121),Z7318,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4684,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5637,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,Z6736,Z2276,Z2276⟩,⟨Z3262,Z7501,Z3262,Z3262⟩⟩,⟨⟨Z793,(R Z4852 u8 8),Z793,Z793⟩,⟨Z1476,Z5982,Z1476,Z1476⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z6890,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3449,Z7789,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z823,(R Z4886 u8 8),Z823,Z823⟩,⟨Z1512,Z6046,Z1512,Z1512⟩,⟨Z2600,Z6937,Z2600,Z2600⟩⟩,⟨⟨Z190,Z3839,Z190,Z190⟩,⟨Z1014,Z5136,Z1014,Z1014⟩,⟨Z1631,Z6296,Z1631,Z1631⟩,⟨(R (R Z2853 u117 117) u120 120),Z7090,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4384 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1178 85),Z5432,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1959 37),(R Z6571 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z3101 u108 108),(R Z7372 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4765 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1369 27),(R (R Z5760 u36 36) u42 42),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2388,Z6782,Z2388,Z2388⟩,⟨(R u56 Z3282 56),Z7557,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3619,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z898,(R Z5020 u36 36),Z898,Z898⟩,⟨Z1530,Z6094,Z1530,Z1530⟩,⟨Z2647,(R Z6974 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1034,Z5165,Z1034,Z1034⟩,⟨Z1651,Z6336,Z1651,Z1651⟩,⟨(R u56 (R Z2881 u54 54) 56),Z7127,(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4520 u42 42),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1203,(R Z5472 u36 36),Z1203,Z1203⟩,⟨(R u56 Z2019 56),(R Z6622 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u46 Z3174 46),Z7423,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z752,(R Z4794 u8 8),Z752,Z752⟩,⟨(R u91 Z1392 91),(R Z5808 u42 42),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2430,(R Z6821 u104 104),Z2430,Z2430⟩,⟨(R Z3315 u120 120),(R Z7663 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z925,Z5083,Z925,Z925⟩,⟨Z1550,Z6133,Z1550,Z1550⟩,⟨Z2683,(R Z7011 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z4012 u8 8) u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨(R (R Z1786 u33 33) u36 36),Z6400,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u121 Z2943 121),Z7296,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z4592 u42 42),Z618,Z618⟩,⟨Z1241,(R Z5550 u36 36),Z1241,Z1241⟩,⟨Z2214,Z6717,Z2214,Z2214⟩,⟨Z3239,Z7459,Z3239,Z3239⟩⟩,⟨⟨Z772,(R Z4823 u8 8),Z772,Z772⟩,⟨(R u91 Z1424 91),Z5953,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R u44 Z2446 44) 46),(R Z6858 u104 104),(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨Z3376,(R Z7710 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3753,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z971 91),Z5112,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1586 91),Z6245,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),Z7063,(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨Z406,Z4180,Z406,Z406⟩,⟨Z1132,(R Z5377 u36 36),Z1132,Z1132⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6502 u104 104),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),(R Z7335 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4724,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5665 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6743,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u56 Z3266 56),Z7508,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4858 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1483,Z5988,Z1483,Z1483⟩,⟨(R u121 Z2523 121),Z6897,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3470,Z7796,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z827,(R Z4891 u8 8),Z827,Z827⟩,⟨Z1516,Z6060,Z1516,Z1516⟩,⟨Z2621,Z6944,Z2621,Z2621⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3859,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1019,Z5141,Z1019,Z1019⟩,⟨Z1636,Z6306,Z1636,Z1636⟩,⟨(R Z2858 u117 117),Z7107,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4432 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1183,(R Z5445 u42 42),Z1183,Z1183⟩,⟨(R u37 Z1969 37),Z6588,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3106 57),Z7388,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z711,(R (R Z4775 u8 8) u42 42),Z711,Z711⟩,⟨(R u91 Z1379 91),(R Z5768 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2403,Z6789,Z2403,Z2403⟩,⟨Z3293,Z7566,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z5061,Z908,Z908⟩,⟨Z1537,Z6105,Z1537,Z1537⟩,⟨(R u56 Z2652 56),Z6981,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3883,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1038,Z5176,Z1038,Z1038⟩,⟨Z1655,Z6358,Z1655,Z1655⟩,⟨(R u121 Z2930 121),Z7143,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨Z1212,(R Z5479 u42 42),Z1212,Z1212⟩,⟨(R u121 Z2102 121),(R Z6628 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3188,Z7430,Z3188,Z3188⟩⟩,⟨⟨Z757,(R Z4801 u8 8),Z757,Z757⟩,⟨(R u27 Z1396 27),(R Z5816 u42 42),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2434,Z6828,Z2434,Z2434⟩,⟨Z3322,Z7680,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3692,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,Z5090,Z931,Z931⟩,⟨(R u27 Z1554 27),Z6149,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2693,Z7027,Z2693,Z2693⟩⟩,⟨⟨Z384,(R Z4028 u8 8),Z384,Z384⟩,⟨Z1112,Z5333,Z1112,Z1112⟩,⟨Z1800,Z6460,Z1800,Z1800⟩,⟨(R u57 Z2947 57),Z7303,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z643,Z4621,Z643,Z643⟩,⟨(R Z1250 u120 120),Z5591,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2221 u108 108),(R Z6723 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3246,(R Z7466 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z776,(R (R Z4829 u8 8) u42 42),Z776,Z776⟩,⟨(R u91 Z1428 91),Z5958,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2450 46),Z6876,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3384,Z7726,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨(R u91 Z980 91),Z5120,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),Z6249,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2807 56),Z7068,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4272,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u118 Z1136 118),(R Z5388 u42 42),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u37 Z1880 37),Z6515,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7342,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u46 Z675 46),(R Z4744 u8 8),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1344,(R Z5710 u36 36),Z1344,Z1344⟩,⟨(R u101 Z2317 101),Z6764,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3270,Z7517,Z3270,Z3270⟩⟩,⟨⟨Z809,(R (R Z4862 u8 8) u36 36),Z809,Z809⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨(R u34 Z2551 34),Z6918,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3495,(R Z7813 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z859 65),(R Z4903 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1520,(R Z6070 u104 104),Z1520,Z1520⟩,⟨Z2630,Z6950,Z2630,Z2630⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3864,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1026,(R Z5152 u36 36),Z1026,Z1026⟩,⟨Z1643,Z6316,Z1643,Z1643⟩,⟨(R u56 Z2867 56),Z7114,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4468,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1188 85),Z5457,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1973 37),Z6598,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3132 121),Z7399,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z726,(R Z4782 u8 8),Z726,Z726⟩,⟨(R u91 Z1383 91),(R Z5773 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,Z6797,Z2414,Z2414⟩,⟨Z3300,Z7641,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,Z5067,Z914,Z914⟩,⟨Z1541,Z6112,Z1541,Z1541⟩,⟨(R u56 Z2660 56),Z6988,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z326,(R Z3980 u8 8),Z326,Z326⟩,⟨(R u85 Z1070 85),Z5190,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6372 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2934 121),(R Z7150 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4556 u36 36) u42 42),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1222 u8 8),Z5491,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6696,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u118 Z3199 118),(R Z7436 u104 104),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z761,(R Z4810 u8 8),Z761,Z761⟩,⟨(R u27 Z1400 27),Z5851,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2438 46),Z6835,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3341,Z7687,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,Z5097,Z935,Z935⟩,⟨(R u27 Z1564 27),Z6161,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2698 u120 120),Z7033,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z391,(R Z4048 u8 8),Z391,Z391⟩,⟨(R u85 Z1124 85),(R Z5363 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1813,Z6480,Z1813,Z1813⟩,⟨(R u57 Z2953 57),Z7309,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z650,Z4664,Z650,Z650⟩,⟨Z1254,(R (R Z5608 u36 36) u42 42),Z1254,Z1254⟩,⟨(R u44 Z2233 44),Z6730,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3257,Z7482,Z3257,Z3257⟩⟩,⟨⟨Z781,(R Z4842 u8 8),Z781,Z781⟩,⟨(R Z1469 u21 21),Z5969,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2471,Z6885,Z2471,Z2471⟩,⟨Z3410,(R Z7772 u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z180,Z3786,Z180,Z180⟩,⟨Z992,Z5126,Z992,Z992⟩,⟨Z1608,(R Z6263 u104 104),Z1608,Z1608⟩,⟨(R u56 Z2813 56),(R Z7074 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z488 74),Z4296,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u118 Z1141 118),Z5403,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1890 101),Z6519,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7349,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z685,(R Z4754 u8 8),Z685,Z685⟩,⟨Z1351,Z5735,Z1351,Z1351⟩,⟨(R u46 Z2333 46),Z6770,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3274,Z7534,Z3274,Z3274⟩⟩,⟨⟨Z814,(R (R Z4867 u8 8) u36 36),Z814,Z814⟩,⟨Z1504,Z6022,Z1504,Z1504⟩,⟨(R u118 Z2568 118),(R Z6924 u104 104),(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3512,Z7848,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z820,(R (R Z4875 u8 8) u42 42),Z820,Z820⟩,⟨Z1509,Z6040,Z1509,Z1509⟩,⟨(R u118 Z2585 118),Z6932,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z187,Z3829,Z187,Z187⟩,⟨Z1011,Z5131,Z1011,Z1011⟩,⟨Z1628,Z6285,Z1628,Z1628⟩,⟨Z2821,Z7083,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z498 74),(R Z4332 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1175 85),(R Z5421 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6532,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨Z3096,Z7366,Z3096,Z3096⟩⟩,⟨⟨Z699,(R (R Z4759 u8 8) u42 42),Z699,Z699⟩,⟨(R u27 Z1363 27),Z5752,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z6778,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,⟨(R u56 Z3279 56),(R Z7542 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z883,(R Z5013 u36 36),Z883,Z883⟩,⟨Z1527,Z6086,Z1527,Z1527⟩,⟨Z2644,Z6958,Z2644,Z2644⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1031,(R Z5159 u42 42),Z1031,Z1031⟩,⟨Z1648,Z6332,Z1648,Z1648⟩,⟨(R u56 Z2878 56),Z7123,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4504,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1199,(R Z5467 u36 36),Z1199,Z1199⟩,⟨(R u101 Z1998 101),(R Z6614 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z3150 121),Z7407,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z739,(R (R Z4789 u8 8) u36 36),Z739,Z739⟩,⟨(R u91 Z1389 91),(R Z5789 u42 42),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,Z6805,Z2427,Z2427⟩,⟨(R Z3311 u120 120),Z7658,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,(R Z5078 u36 36),Z922,Z922⟩,⟨Z1547,Z6125,Z1547,Z1547⟩,⟨Z2677,Z7005,Z2677,Z2677⟩⟩,⟨⟨(R Z348 u69 69),(R Z4000 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5221,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6393,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2940 121),Z7172,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4580 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1235,Z5508,Z1235,Z1235⟩,⟨Z2207,Z6713,Z2207,Z2207⟩,⟨Z3233,(R Z7453 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z768,(R (R Z4817 u8 8) u42 42),Z768,Z768⟩,⟨(R u91 Z1421 91),Z5882,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,Z6852,Z2443,Z2443⟩,⟨Z3372,Z7704,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨(R u91 Z964 91),(R Z5105 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1580 91),Z6235,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u118 Z2799 118),Z7057,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨(R Z403 u104 104),Z4112,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1129 85),(R Z5374 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6498,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2976 121),Z7319,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4692,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5656,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6737,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3263,Z7503,Z3263,Z3263⟩⟩,⟨⟨(R Z799 u8 8),(R Z4853 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1477,Z5984,Z1477,Z1477⟩,⟨(R u57 Z2490 57),Z6892,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3463,Z7790,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3566,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z824,(R Z4887 u8 8),Z824,Z824⟩,⟨Z1513,Z6054,Z1513,Z1513⟩,⟨Z2606,(R Z6938 u104 104),Z2606,Z2606⟩⟩,⟨⟨Z191,Z3841,Z191,Z191⟩,⟨Z1015,Z5137,Z1015,Z1015⟩,⟨Z1632,Z6301,Z1632,Z1632⟩,⟨(R (R Z2854 u117 117) u120 120),Z7091,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z504 74),Z4412,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1180,Z5436,Z1180,Z1180⟩,⟨(R u37 Z1960 37),(R Z6572 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z3102 u108 108),(R Z7373 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z705,(R Z4766 u8 8),Z705,Z705⟩,⟨(R u27 Z1371 27),(R Z5761 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2389,Z6784,Z2389,Z2389⟩,⟨Z3283,Z7559,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,(R Z5021 u42 42),Z904,Z904⟩,⟨Z1531,Z6096,Z1531,Z1531⟩,⟨(R u56 Z2648 56),Z6977,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1035,Z5171,Z1035,Z1035⟩,⟨Z1652,Z6341,Z1652,Z1652⟩,⟨(R u57 Z2915 57),(R Z7137 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4524,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1205 56),(R Z5474 u42 42),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6624 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u46 Z3177 46),Z7425,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z753,(R Z4796 u8 8),Z753,Z753⟩,⟨(R u91 Z1393 91),(R Z5809 u42 42),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2431,Z6824,Z2431,Z2431⟩,⟨(R Z3316 u120 120),(R Z7665 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z5085,Z927,Z927⟩,⟨Z1551,(R Z6137 u104 104),Z1551,Z1551⟩,⟨Z2687,(R Z7012 u104 104),Z2687,Z2687⟩⟩,⟨⟨Z380,(R (R Z4016 u8 8) u42 42),Z380,Z380⟩,⟨Z1106,(R Z5317 u36 36),Z1106,Z1106⟩,⟨(R (R Z1787 u33 33) u36 36),Z6449,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 Z2944 121),Z7298,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,(R Z4596 u42 42),Z621,Z621⟩,⟨Z1244,(R Z5556 u42 42),Z1244,Z1244⟩,⟨(R Z2217 u108 108),Z6719,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3240,Z7460,Z3240,Z3240⟩⟩,⟨⟨Z773,(R Z4826 u8 8),Z773,Z773⟩,⟨(R u91 Z1425 91),Z5954,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),(R Z6859 u104 104),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3378,(R Z7711 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3754,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z973 91),Z5115,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1590 91),Z6246,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),Z7064,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4216 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1133,(R Z5379 u36 36),Z1133,Z1133⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6504 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2980 121),Z7338,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,Z4728,Z671,Z671⟩,⟨Z1307,(R Z5671 u36 36),Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z6744,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3267,Z7510,Z3267,Z3267⟩⟩,⟨⟨Z805,(R (R (R Z4859 u8 8) u36 36) u42 42),Z805,Z805⟩,⟨(R u85 Z1487 85),Z5994,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2529 121),Z6899,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3472,(R Z7808 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z828,(R Z4895 u8 8),Z828,Z828⟩,⟨Z1517,Z6066,Z1517,Z1517⟩,⟨Z2623,Z6945,Z2623,Z2623⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3860,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1021,Z5146,Z1021,Z1021⟩,⟨Z1640,Z6308,Z1640,Z1640⟩,⟨(R u56 Z2864 56),Z7109,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4436 u42 42),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1184,Z5447,Z1184,Z1184⟩,⟨(R u37 Z1970 37),Z6593,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3110 57),Z7390,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4776 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1380 91),(R Z5769 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2404,Z6791,Z2404,Z2404⟩,⟨Z3294,Z7634,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3637,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z909,(R Z5063 u36 36),Z909,Z909⟩,⟨Z1538,Z6108,Z1538,Z1538⟩,⟨(R u56 Z2654 56),Z6983,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3884,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1039,Z5177,Z1039,Z1039⟩,⟨Z1656,Z6366,Z1656,Z1656⟩,⟨(R u121 Z2931 121),Z7144,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4544,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u56 Z1214 56),(R Z5480 u42 42),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2106 121),Z6688,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u118 Z3193 118),Z7432,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z758,(R Z4802 u8 8),Z758,Z758⟩,⟨(R u27 Z1397 27),Z5818,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z6830,Z2435,Z2435⟩,⟨Z3327,Z7681,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,Z5091,Z932,Z932⟩,⟨(R u27 Z1558 27),Z6152,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2694 u120 120),Z7029,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z385,(R Z4032 u8 8),Z385,Z385⟩,⟨(R (R Z1117 u21 21) u54 54),(R Z5342 u36 36),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1801,(R Z6461 u104 104),Z1801,Z1801⟩,⟨(R u57 Z2948 57),Z7305,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4624,Z644,Z644⟩,⟨(R Z1251 u120 120),Z5596,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2222,Z6726,Z2222,Z2222⟩,⟨Z3247,(R Z7467 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z777,(R Z4831 u8 8),Z777,Z777⟩,⟨(R u91 Z1429 91),Z5960,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2451 46),Z6877,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3385,Z7729,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z174,Z3776,Z174,Z174⟩,⟨(R u91 Z982 91),Z5121,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),Z6252,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2808 56),Z7070,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4276 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u118 Z1137 118),(R Z5389 u42 42),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1885 37),Z6516,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7344,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,(R Z4751 u8 8),Z679,Z679⟩,⟨(R u74 Z1345 74),(R Z5714 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2320 101),Z6765,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3271,Z7518,Z3271,Z3271⟩⟩,⟨⟨Z811,(R (R Z4863 u8 8) u36 36),Z811,Z811⟩,⟨Z1501,Z6014,Z1501,Z1501⟩,⟨(R u34 Z2557 34),Z6920,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3508,(R Z7814 u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4910,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1521,(R Z6071 u104 104),Z1521,Z1521⟩,⟨Z2632,(R Z6951 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3866,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1027,(R Z5154 u36 36),Z1027,Z1027⟩,⟨Z1644,(R Z6317 u104 104),Z1644,Z1644⟩,⟨(R u56 Z2868 56),Z7116,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4476 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1189 85),Z5461,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1974 37),Z6600,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3137 121),Z7400,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z728,(R Z4783 u8 8),Z728,Z728⟩,⟨(R u91 Z1384 91),(R Z5774 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,(R Z6798 u104 104),Z2415,Z2415⟩,⟨Z3302,Z7642,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3644,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z916,Z5070,Z916,Z916⟩,⟨Z1542,Z6113,Z1542,Z1542⟩,⟨Z2662,Z6990,Z2662,Z2662⟩⟩,⟨⟨Z332,(R Z3984 u8 8),Z332,Z332⟩,⟨(R u85 Z1073 85),Z5191,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6382,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2935 121),(R Z7151 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4560 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1228,Z5492,Z1228,Z1228⟩,⟨Z2170,Z6697,Z2170,Z2170⟩,⟨(R u118 Z3202 118),Z7439,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z763,(R Z4811 u8 8),Z763,Z763⟩,⟨(R u27 Z1401 27),Z5852,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2439 46),Z6837,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3351,(R Z7697 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z5099,Z936,Z936⟩,⟨(R u27 Z1565 27),Z6164,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2699 u120 120),Z7036,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z393,Z4060,Z393,Z393⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5366,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1814,Z6485,Z1814,Z1814⟩,⟨(R u57 Z2955 57),Z7311,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,Z4668,Z654,Z654⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5612 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),Z6732,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3258,Z7484,Z3258,Z3258⟩⟩,⟨⟨Z783,(R Z4846 u8 8),Z783,Z783⟩,⟨Z1470,Z5973,Z1470,Z1470⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),Z6886,(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3441,(R Z7774 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z181,Z3787,Z181,Z181⟩,⟨Z1001,Z5127,Z1001,Z1001⟩,⟨Z1620,(R Z6264 u104 104),Z1620,Z1620⟩,⟨(R u56 Z2814 56),Z7077,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R u74 Z489 74),Z4304,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1148,Z5405,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z6520,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7351,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u46 Z686 46),(R Z4755 u8 8),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u74 Z1352 74),Z5736,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 Z2345 46),(R Z6771 u104 104),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u56 Z3275 56),Z7535,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z815,(R (R Z4869 u8 8) u42 42),Z815,Z815⟩,⟨Z1505,Z6026,Z1505,Z1505⟩,⟨Z2571,Z6927,Z2571,Z2571⟩,⟨Z3528,Z7851,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z821,(R Z4876 u8 8),Z821,Z821⟩,⟨Z1510,Z6042,Z1510,Z1510⟩,⟨(R Z2591 u98 98),Z6934,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z188,Z3830,Z188,Z188⟩,⟨Z1012,Z5132,Z1012,Z1012⟩,⟨Z1629,Z6289,Z1629,Z1629⟩,⟨Z2824,Z7086,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z499 74),Z4360,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1176 85),Z5424,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u118 (R u101 Z1941 101) 118),(R Z6569 u104 104),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R Z3099 u108 108),Z7368,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z700,(R Z4761 u8 8),Z700,Z700⟩,⟨(R u27 Z1364 27),(R (R Z5754 u36 36) u42 42),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z6779,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,⟨Z3280,(R Z7544 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R Z5014 u36 36),Z894,Z894⟩,⟨Z1528,Z6088,Z1528,Z1528⟩,⟨Z2645,Z6971,Z2645,Z2645⟩⟩,⟨⟨(R Z294 u69 69),Z3876,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1032,(R Z5162 u42 42),Z1032,Z1032⟩,⟨Z1649,Z6333,Z1649,Z1649⟩,⟨(R u56 Z2879 56),Z7124,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4512,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,(R Z5468 u36 36),Z1201,Z1201⟩,⟨(R u101 Z1999 101),(R Z6616 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z3155 u117 117),Z7409,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z747,(R Z4792 u8 8),Z747,Z747⟩,⟨(R u91 Z1390 91),(R Z5793 u42 42),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2428,Z6818,Z2428,Z2428⟩,⟨(R Z3312 u120 120),Z7659,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,(R Z5079 u42 42),Z923,Z923⟩,⟨Z1548,Z6126,Z1548,Z1548⟩,⟨Z2681,Z7007,Z2681,Z2681⟩⟩,⟨⟨(R Z349 u69 69),(R Z4004 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5283 u42 42),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6394,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u121 Z2941 121),Z7293,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,(R Z4584 u36 36),Z608,Z608⟩,⟨Z1238,Z5535,Z1238,Z1238⟩,⟨Z2209,Z6715,Z2209,Z2209⟩,⟨Z3234,Z7456,Z3234,Z3234⟩⟩,⟨⟨Z770,(R Z4818 u8 8),Z770,Z770⟩,⟨(R u91 Z1422 91),Z5894,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,Z6854,Z2444,Z2444⟩,⟨Z3373,(R Z7707 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3750,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z967 91),(R Z5106 u42 42),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),Z6237,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7059,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z404 u104 104),Z4116,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z5375 u36 36),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6500,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2977 121),Z7332,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4700,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5661,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6739,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3264,(R Z7504 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z801 u8 8),(R Z4856 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1481 85),Z5985,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2493 57),(R Z6893 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3465,Z7792,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z825,(R Z4888 u8 8),Z825,Z825⟩,⟨Z1514,Z6056,Z1514,Z1514⟩,⟨Z2613,Z6941,Z2613,Z2613⟩⟩,⟨⟨Z192,Z3854,Z192,Z192⟩,⟨Z1016,(R Z5138 u36 36),Z1016,Z1016⟩,⟨Z1634,Z6302,Z1634,Z1634⟩,⟨(R (R Z2855 u117 117) u120 120),Z7093,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z506 74),Z4416,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1181,Z5441,Z1181,Z1181⟩,⟨(R u37 Z1961 37),Z6584,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z3103 u108 108),(R Z7375 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4767 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1377 27),(R Z5765 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,(R Z6785 u104 104),Z2392,Z2392⟩,⟨(R u56 Z3284 56),Z7562,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3632,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z906,(R Z5022 u42 42),Z906,Z906⟩,⟨Z1533,Z6098,Z1533,Z1533⟩,⟨Z2649,Z6978,Z2649,Z2649⟩⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1036,Z5172,Z1036,Z1036⟩,⟨Z1653,Z6345,Z1653,Z1653⟩,⟨(R u57 Z2923 57),Z7140,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4528,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1208 56),(R Z5476 u42 42),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2093 121),(R Z6625 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3180 u54 54),(R Z7426 u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z754,(R Z4799 u8 8),Z754,Z754⟩,⟨Z1394,(R Z5814 u42 42),Z1394,Z1394⟩,⟨Z2432,Z6825,Z2432,Z2432⟩,⟨Z3317,(R Z7666 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z113,Z3690,Z113,Z113⟩,⟨Z929,Z5087,Z929,Z929⟩,⟨Z1552,(R Z6138 u104 104),Z1552,Z1552⟩,⟨Z2688,(R Z7014 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z381,(R Z4020 u8 8),Z381,Z381⟩,⟨Z1107,(R Z5318 u42 42),Z1107,Z1107⟩,⟨(R (R Z1788 u33 33) u36 36),Z6450,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 Z2945 121),(R Z7299 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z640,(R Z4612 u42 42),Z640,Z640⟩,⟨Z1248,Z5571,Z1248,Z1248⟩,⟨(R Z2219 u108 108),Z6720,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3241,(R Z7463 u104 104),Z3241,Z3241⟩⟩,⟨⟨Z774,(R Z4827 u8 8),Z774,Z774⟩,⟨(R u91 Z1426 91),Z5955,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z6861 u104 104),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3380,Z7723,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3756,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z977 91),Z5116,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1591 91),Z6247,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u118 (R Z2804 u117 117) 118),Z7066,(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4244,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u118 Z1134 118),(R Z5381 u36 36),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6513,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2981 121),Z7339,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,(R Z4733 u8 8),Z673,Z673⟩,⟨Z1329,(R Z5677 u42 42),Z1329,Z1329⟩,⟨(R u101 Z2313 101),Z6746,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3268,Z7513,Z3268,Z3268⟩⟩,⟨⟨Z807,(R (R Z4860 u8 8) u36 36),Z807,Z807⟩,⟨(R u85 Z1493 85),(R Z5997 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2537 u117 117),Z6900,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3475,(R Z7810 u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z829,(R Z4901 u8 8),Z829,Z829⟩,⟨Z1518,Z6068,Z1518,Z1518⟩,⟨Z2626,Z6947,Z2626,Z2626⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3861,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1022,(R (R Z5148 u36 36) u42 42),Z1022,Z1022⟩,⟨Z1641,Z6313,Z1641,Z1641⟩,⟨(R u56 Z2865 56),(R Z7110 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z510 74),Z4444,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1186 85),Z5452,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1971 37),Z6594,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3112 57),Z7394,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4777 u8 8),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1381 91),(R Z5771 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,Z6792,Z2406,Z2406⟩,⟨Z3296,(R Z7635 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z5065,Z911,Z911⟩,⟨Z1539,Z6109,Z1539,Z1539⟩,⟨Z2656,(R Z6984 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R Z323 u8 8),Z3886,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1040,Z5180,Z1040,Z1040⟩,⟨Z1657,(R Z6369 u104 104),Z1657,Z1657⟩,⟨(R u121 Z2932 121),(R Z7147 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4548,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u56 Z1216 56),Z5481,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2109 121),Z6693,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u118 Z3195 118),Z7433,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z759,(R (R Z4803 u8 8) u36 36),Z759,Z759⟩,⟨(R u27 Z1398 27),Z5822,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z6831 u104 104),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3339,Z7683,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,(R Z5092 u36 36),Z933,Z933⟩,⟨(R u27 Z1559 27),Z6153,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2695 u120 120),Z7030,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z387,(R Z4040 u8 8),Z387,Z387⟩,⟨(R u85 Z1122 85),(R Z5353 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1811,(R Z6464 u104 104),Z1811,Z1811⟩,⟨(R u57 Z2950 57),Z7306,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z647,Z4644,Z647,Z647⟩,⟨(R Z1252 u120 120),Z5601,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 Z2229 44),Z6727,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3251,Z7479,Z3251,Z3251⟩⟩,⟨⟨Z778,(R Z4836 u8 8),Z778,Z778⟩,⟨(R u91 Z1430 91),Z5966,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2452 44),Z6880,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3386,Z7732,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z175,Z3780,Z175,Z175⟩,⟨Z985,Z5124,Z985,Z985⟩,⟨(R u91 Z1598 91),(R Z6261 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2810 56),Z7071,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4284,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u118 Z1139 118),Z5401,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6517,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7345 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u46 Z680 46),(R Z4752 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u74 Z1347 74),(R Z5715 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2322 101),Z6767,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u56 Z3272 56),Z7521,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z812,(R (R Z4865 u8 8) u36 36),Z812,Z812⟩,⟨Z1502,Z6016,Z1502,Z1502⟩,⟨(R u34 Z2561 34),Z6921,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3509,(R Z7817 u104 104),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4914,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1524,(R Z6072 u104 104),Z1524,Z1524⟩,⟨Z2639,Z6954,Z2639,Z2639⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3868,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1028,(R Z5155 u36 36),Z1028,Z1028⟩,⟨Z1645,(R Z6318 u104 104),Z1645,Z1645⟩,⟨(R u56 Z2869 56),Z7117,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4480 u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1190 85),Z5462,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1995 101),(R Z6609 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z3138 121),Z7402,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z732,(R Z4784 u8 8),Z732,Z732⟩,⟨(R u91 Z1385 91),(R Z5776 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2418,Z6801,Z2418,Z2418⟩,⟨Z3303,(R Z7652 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z918,Z5072,Z918,Z918⟩,⟨Z1544,Z6114,Z1544,Z1544⟩,⟨(R u56 Z2665 56),Z6991,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z334,(R Z3988 u8 8),Z334,Z334⟩,⟨(R u85 Z1079 85),Z5214,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6385,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2936 121),Z7165,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z596,(R Z4564 u36 36),Z596,Z596⟩,⟨Z1229,Z5493,Z1229,Z1229⟩,⟨(R u44 Z2172 44),Z6698,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z3207 u110 110),Z7440,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z764,(R Z4812 u8 8),Z764,Z764⟩,⟨(R u27 Z1402 27),Z5854,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2440 44),Z6838,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3352,Z7700,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),Z5100,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1566 27),Z6166,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u118 Z2796 118),Z7053,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨Z396,Z4080,Z396,Z396⟩,⟨(R u85 Z1126 85),Z5370,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1815,Z6488,Z1815,Z1815⟩,⟨(R u121 Z2973 121),(R Z7312 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z656,Z4669,Z656,Z656⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5616 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z6733,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,⟨Z3259,Z7485,Z3259,Z3259⟩⟩,⟨⟨Z784,(R Z4847 u8 8),Z784,Z784⟩,⟨(R Z1473 u21 21),Z5974,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z6887,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨Z3443,(R Z7775 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨Z1002,(R Z5128 u36 36),Z1002,Z1002⟩,⟨Z1621,Z6276,Z1621,Z1621⟩,⟨(R u56 Z2815 56),Z7078,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 Z491 74),Z4308,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1158,Z5409,Z1158,Z1158⟩,⟨(R u101 Z1894 101),Z6525,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7352,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u46 Z687 46),(R Z4756 u8 8),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u74 Z1353 74),Z5737,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z6774,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,⟨Z3276,Z7537,Z3276,Z3276⟩⟩,⟨⟨Z817,(R (R Z4870 u8 8) u42 42),Z817,Z817⟩,⟨Z1506,Z6028,Z1506,Z1506⟩,⟨(R u118 Z2574 118),Z6928,(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37600 ok37600)
