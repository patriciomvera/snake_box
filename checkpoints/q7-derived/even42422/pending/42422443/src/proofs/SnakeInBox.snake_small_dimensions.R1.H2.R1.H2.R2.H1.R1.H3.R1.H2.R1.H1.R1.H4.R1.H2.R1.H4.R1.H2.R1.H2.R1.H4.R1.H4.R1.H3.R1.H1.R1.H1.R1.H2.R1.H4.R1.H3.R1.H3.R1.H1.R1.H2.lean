import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s39219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1135001673426501676) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 6641602571436743295004) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 1112519962998456388) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 110512261111943) (lf 3293521) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189365801) (lf 1116998270033264704) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832771277) (lf 9150368781461153497132) (lf 14832771277) (lf 14832771277)) (node (lf 131407411994799) (lf 103363622961166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429659287) (lf 13087473688) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 1135043458626453624) (lf 8120705081) (lf 8120705081)) (node (lf 14967038163) (lf 8412580087702768582708) (lf 14967038163) (lf 14967038163)) (node (lf 974935) (lf 140751448047696) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 878297595318222876) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 105565196386356) (lf 139100905971869) (lf 139100905971869)) (node (lf 1826911) (lf 12013748250) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 7305793462074738245692) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 828759099802173576) (lf 1116988373153112110) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 118210990497927) (lf 9298023790048298139676) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 78074452492296) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105864873598982) (lf 3342687) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953460905) (lf 1135017065582231619) (lf 12953460905) (lf 12953460905)) (node (lf 53331750412361) (lf 963864884700430380) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857723101360) (lf 122055723565076) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10268876937) (lf 13087752250) (lf 10268876937) (lf 10268876937)) (node (lf 4094124059) (lf 116558702215196) (lf 4094124059) (lf 4094124059)) (node (lf 16711852185) (lf 9298194943326812946490) (lf 16711852185) (lf 16711852185)) (node (lf 17114833147) (lf 7674737325460087685134) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076311) (lf 1135014318951071772) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228243487) (lf 125357211287616) (lf 4228243487) (lf 4228243487)) (node (lf 140202699612375) (lf 13288529990) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808577) (lf 8781587035567761784900) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122437) (lf 3522875) (lf 1122437) (lf 1122437)) (node (lf 4094042157) (lf 1035926879670681652) (lf 4094042157) (lf 4094042157)) (node (lf 4899512329) (lf 8412490009113151242280) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443187381) (lf 1026938375871692886) (lf 16443187381) (lf 16443187381)) (node (lf 8043744303020015894674) (lf 8486313017503677579310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 108863462883376) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426366930962) (lf 16644595832) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 139648580960286) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255135771) (lf 1144024264971386952) (lf 8255135771) (lf 8255135771)) (node (lf 68726792364093) (lf 9445624759837960749076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368227) (lf 1116999920575774750) (lf 1368227) (lf 1368227)) (node (lf 70922862567473) (lf 126458199326806) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 15972810803) (lf 6913040483) (lf 6913040483)) (node (lf 17249018049) (lf 8781650092559614853200) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (node (lf 4228243471) (lf 1144016569262653498) (lf 4228243471) (lf 4228243471)) (node (lf 876623) (lf 8412616109902717845544) (lf 876623) (lf 876623)) (node (lf 15906480301) (lf 8191246156226359771144) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466535) (lf 138551552344160) (lf 1466535) (lf 1466535)) (node (lf 14832804037) (lf 8486529190285791756334) (lf 14832804037) (lf 14832804037)) (node (lf 7852564533) (lf 114362363281476) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025429) (lf 954870333587488792) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 105564659515436) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767837) (lf 9127780360) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 8117414165925346115632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 810742502202294404) (lf 1135014319756378152) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 17248559281) (lf 138555109113976) (lf 17248559281) (lf 17248559281)) (node (lf 134706081079493) (lf 936847139119169562) (lf 134706081079493) (lf 134706081079493)) (lf 3326217)))) (node (node (node (node (lf 155655) (lf 3326235) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 810743599766863918) (lf 2751782921) (lf 2751782921)) (node (lf 7822338331541218279556) (lf 9297933718055750565916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040425) (lf 1153030368271532102) (lf 6913040425) (lf 6913040425))) (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11215908654132681343016) (lf 1144019867797536832) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906611405) (lf 7084387488397454164012) (lf 15906611405) (lf 15906611405)) (node (lf 17248936173) (lf 120955809267726) (lf 17248936173) (lf 17248936173))) (node (node (lf 14429708439) (lf 13087522846) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 14430036119) (lf 864793389479493690) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 140752253354076) (lf 2023639) (lf 2023639))) (node (node (lf 52231030431759) (lf 878304192388087836) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697948) (lf 139650057355316) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825498701911) (lf 11812134960) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204578824383) (lf 8117459208518689669180) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1204363) (lf 1204363)) (node (lf 3959791651) (lf 1144009972192886830) (lf 3959791651) (lf 3959791651)) (node (lf 1035937878814244998) (lf 9371909845535072895004) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893035) (lf 103363220307976) (lf 893035) (lf 893035))) (node (node (lf 95668115988618) (lf 3490145) (lf 95668115988618) (lf 95668115988618)) (node (lf 483379) (lf 963886877818667092) (lf 483379) (lf 483379)) (node (lf 184724396580942) (lf 1135001672419639340) (lf 184724396580942) (lf 184724396580942)) (node (lf 958547) (lf 96767358402586) (lf 958547) (lf 958547))) (node (node (lf 10268876937) (lf 13422362691) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559963) (lf 136349911810076) (lf 105016045559963) (lf 105016045559963)) (node (lf 136353804877976) (lf 9298059838636526469184) (lf 136353804877976) (lf 136353804877976)) (node (lf 17114816747) (lf 8191345238716696985614) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 878297595452440606) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 139650862661696) (lf 12953575599) (lf 12953575599)) (node (lf 122610177982622) (lf 13959618640) (lf 122610177982622) (lf 122610177982622)) (node (lf 70926889394241) (lf 8781641078763290329156) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 1144013270727770164) (lf 12685025453) (lf 12685025453)) (node (lf 13490512069) (lf 8486285992607378423848) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399517284) (lf 8191020976244990836744) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154581) (lf 1135024763170685014) (lf 16443154581) (lf 16443154581)) (node (lf 46734814781461) (lf 864786792409727022) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 129754184122416) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 17047249022) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064438813) (lf 105564391079976) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853147) (lf 9372062992111659581512) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792886373586534460) (lf 7674638252865355120666) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15369314467) (lf 774711504212951080) (lf 15369314467) (lf 15369314467)) (node (lf 11806492703664705568816) (lf 15301640288) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15504007331) (lf 17181335680) (lf 15504007331) (lf 15504007331)) (node (lf 3227907) (lf 8781713150650979549278) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155279) (lf 900827140743299136) (lf 105015240155279) (lf 105015240155279)) (node (lf 1486246157188972610) (lf 1116985074618466344) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 1035953267949748324) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 9150620984139798331438) (lf 14295802005) (lf 14295802005)) (node (lf 16712114389) (lf 130855037943876) (lf 16712114389) (lf 16712114389))) (node (node (lf 10478164998020038606868) (lf 107212585041944) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557187765) (lf 125355869110316) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839366271999406669852) (lf 891811141637423112) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131196) (lf 8191237171017337569328) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1026919682631024772) (lf 837764093187670060) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 680003) (lf 6862999526919656341528) (lf 680003) (lf 680003)) (node (lf 1099008066820260036) (lf 936847140595564592) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3506473) (lf 548883) (lf 548883)) (node (lf 10920724719606218145800) (lf 954858787842981934) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 7084360458003596869660) (lf 1630279) (lf 1630279)) (node (lf 8121000009) (lf 1062963873282097232) (lf 8121000009) (lf 8121000009))) (node (node (lf 900812294652502148) (lf 3539287) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369129474381414440) (lf 109960491696200) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465167) (lf 864785692898099244) (lf 5436465167) (lf 5436465167)) (node (lf 17248936113) (lf 140747018862606) (lf 17248936113) (lf 17248936113))) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526441) (lf 86871887822876) (lf 12953526441) (lf 12953526441)) (node (lf 14430150857) (lf 8412616119798322495546) (lf 14430150857) (lf 14430150857)) (node (lf 17249018101) (lf 130857722298476) (lf 17249018101) (lf 17249018101))) (node (node (lf 12819095707) (lf 954870333855924252) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 12483035194) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 12617441340) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099733975230) (lf 9445624781828193304636) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 7181131823) (lf 878307492533633076) (lf 7181131823) (lf 7181131823)) (node (lf 44535120453701) (lf 9150620974244193681436) (lf 44535120453701) (lf 44535120453701)) (node (lf 876643) (lf 120955406614536) (lf 876643) (lf 876643))) (node (node (lf 1812111379) (lf 3211625) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 1035944471856726100) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 9150620983040286703660) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 114359544709146) (lf 2056437) (lf 2056437))) (node (node (lf 1515673) (lf 1138784) (lf 1515673) (lf 1515673)) (node (lf 1126004373065261234) (lf 94568603549726) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1794139) (lf 9298185939426093072448) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 9445732842930482954254) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953313433) (lf 864777999202385950) (lf 12953313433) (lf 12953313433)) (node (lf 12819325087) (lf 125357748158536) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 14764925020) (lf 53332690051153) (lf 53332690051153)) (node (lf 17249067261) (lf 8781587036667273412678) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 129754989985965) (lf 954865384912748602) (lf 129754989985965) (lf 129754989985965)) (node (lf 13490512009) (lf 7822257249148155150376) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399468076) (lf 8707556831907562078216) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516119) (lf 125353654517856) (lf 516119) (lf 516119)) (node (lf 64327135043605) (lf 900815589428756526) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 108864268189756) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407194820755) (lf 878297595049787416) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738221977629) (lf 125355600674856) (lf 35738221977629) (lf 35738221977629)) (node (lf 14698569883) (lf 1144050653250650208) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 8191201130125690634266) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11611218053) (lf 864783496760524840) (lf 11611218053) (lf 11611218053)) (node (lf 17248559295) (lf 17046683744) (lf 17248559295) (lf 17248559295)) (node (lf 6778806341) (lf 1112492471583473678) (lf 6778806341) (lf 6778806341)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458745999) (lf 963877535526600768) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679499) (lf 9150611973642008690728) (lf 1679499) (lf 1679499)) (node (lf 13503584176538449985582) (lf 9445723832432693313544) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 1135032463510175844) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134704470204565) (lf 7379535397975390371892) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 122059079008326) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186389) (lf 1116999920173121560) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 139649520484396) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 9529876494) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 8117459201921619902512) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6912548903) (lf 963877534184423468) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 711654509474201628) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 891816092325429308) (lf 6912794663) (lf 6912794663)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 95663954616366) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 9150422815860589019164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843396968520) (lf 1071986465699643500) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 1215997190170861574) (lf 3293533) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953460911) (lf 1035937874786959432) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 8412616112101741101100) (lf 7449862223) (lf 7449862223)) (node (lf 15906513073) (lf 107762072190996) (lf 15906513073) (lf 15906513073))) (node (node (lf 1261038683667218440) (lf 12080734260) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622825) (lf 98966515908636) (lf 16711622825) (lf 16711622825)) (node (lf 14430052505) (lf 8486457139288823463994) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 7231970431693979353102) (lf 2056315) (lf 2056315))) (node (node (lf 12819095695) (lf 1026927927893983260) (lf 12819095695) (lf 12819095695)) (node (lf 8523358271) (lf 138550948364346) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 13154312260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841401) (lf 8707755023276515573828) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965370924) (lf 963877534721294388) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535120453641) (lf 9371720695450234617886) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 140746616209416) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741530132) (lf 1144030862913814612) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14295916691) (lf 9372080991117006307372) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 130852219371546) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 15302418532) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 10603986974) (lf 1548349) (lf 1548349)) (node (lf 6241869851) (lf 9372081002112122585152) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 7305703368091958116372) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105563720745112) (lf 963877533244899358) (lf 105563720745112) (lf 105563720745112)) (node (lf 17114325151) (lf 139651399532616) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 15838576691) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249067201) (lf 8781650087062056714310) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 4764917767) (lf 4764917767)) (node (lf 3288719375) (lf 102263910301754) (lf 3288719375) (lf 3288719375)) (node (lf 14027399305) (lf 9150449844055423057960) (lf 14027399305) (lf 14027399305)) (node (lf 15906676941) (lf 7305793433487435923464) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515687) (lf 136348770959456) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 9298059828740921819182) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 129754989428796) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539944263818) (lf 864774700667502616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311901) (lf 139649252048936) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057755) (lf 9372081021903331885156) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 8117504225823265783834) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369314437) (lf 92368305651752) (lf 15369314437) (lf 15369314437)) (node (lf 141300197728433) (lf 139653278580836) (lf 141300197728433) (lf 141300197728433)) (node (lf 13134604257418382426180) (lf 1062947927880466446) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178761))) (node (node (node (lf 9740205152083657170950) (lf 3178833) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176731410574) (lf 1026926277485690944) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794187) (lf 9372080988917983051816) (lf 1794187) (lf 1794187)) (node (lf 16040943791) (lf 9445804897225986129928) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838659603) (lf 3441023) (lf 5838659603) (lf 5838659603)) (node (lf 3825639449) (lf 1135033559263707238) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 9297996781644673400884) (lf 52232641372183) (lf 52232641372183)) (node (lf 9298276040562678857908) (lf 120960238452816) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832345237) (lf 1144021517937393688) (lf 14832345237) (lf 14832345237)) (node (lf 106115557073053) (lf 11677728814) (lf 106115557073053) (lf 106115557073053)) (node (lf 1135028616763703452) (lf 9932529684) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634747998) (lf 8781587024572645507120) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15503532199) (lf 1035922481624170540) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910847266882) (lf 8412471988117571960860) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407143297191) (lf 1112497972765573188) (lf 131407143297191) (lf 131407143297191)) (lf 3424537))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 1135001672419401772) (lf 15503515783) (lf 15503515783)) (node (lf 112713432342661) (lf 6862963500321660567580) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 936857586157355078) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 92919001325701) (lf 3342673) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416622125) (lf 1116999922857476160) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513101) (lf 6862999537914772619308) (lf 15906513101) (lf 15906513101)) (node (lf 140203773485231) (lf 107761669537806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 10470121500) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 1144050654123114616) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 8486367063997741006900) (lf 14430134471) (lf 14430134471)) (node (lf 2040055) (lf 122060555403356) (lf 2040055) (lf 2040055))) (node (node (lf 17044242358287) (lf 810733704162213916) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905906333) (lf 109963242962996) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690034775) (lf 16577151002) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358887615) (lf 8117450201319434911804) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 3154485283) (lf 1116999921649516590) (lf 3154485283) (lf 3154485283)) (node (lf 127007083520135) (lf 9371810766343270563868) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 3375457) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 1135017070347386952) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513262256791076936) (lf 9371909854331165917228) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140753461969072) (lf 129752305074196) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 12416393365) (lf 12886040640) (lf 12416393365) (lf 12416393365)) (node (lf 4228341787) (lf 117658213859356) (lf 4228341787) (lf 4228341787)) (node (lf 16711753881) (lf 900825485033406528) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 8191246159524894654478) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014032031887) (lf 1144021518205829148) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 126456722931776) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612319) (lf 16577511494) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023611969) (lf 9445669822222513602628) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 7315267629) (lf 1116991672963498036) (lf 7315267629) (lf 7315267629)) (node (lf 5436416009) (lf 9150359772062875484200) (lf 5436416009) (lf 5436416009)) (node (lf 59930565189677) (lf 7305577260705321746440) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (node (lf 12685058197) (lf 1035945571368353878) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 9297969756748374245422) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 114361021104176) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 16912572540) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064504365) (lf 94569274638376) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967087323) (lf 8486529204579442917448) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419772) (lf 9445723839029763080212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1859747) (lf 1134993976845107230) (lf 1859747) (lf 1859747)) (node (lf 11806208975238779568176) (lf 136353804124246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504023779) (lf 15973376110) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410560) (lf 8707863122861712195676) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 1144021520219095098) (lf 7449468943) (lf 7449468943)) (node (lf 745539) (lf 8486403086197690269736) (lf 745539) (lf 745539)) (node (lf 139104127590605) (lf 8781541966586139164680) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 139647305891936) (lf 1466519) (lf 1466519)) (node (lf 16443482325) (lf 9150611976940543574062) (lf 16443482325) (lf 16443482325)) (node (lf 7852433461) (lf 120959433146436) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069845) (lf 963853892469833752) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714830349899919687724) (lf 109962706092076) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 68725987057693) (lf 16577003528) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 7305793455477668479024) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1026919682631073954) (lf 1144021519011135528) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 9445602264933595545776) (lf 139654620758136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443613413) (lf 1112511164086730778) (lf 16443613413) (lf 16443613413)) (lf 3162383)))) (node (node (node (node (lf 286727) (lf 3490077) (lf 286727) (lf 286727)) (node (lf 3825606697) (lf 864786790463569966) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 7084333436405832597532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016393) (lf 1153057307581481030) (lf 8121016393) (lf 8121016393))) (node (node (lf 900812293645844612) (lf 3408215) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369121227842879528) (lf 1144021520621748288) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5436465223) (lf 837764095133827116) (lf 5436465223) (lf 5436465223)) (node (lf 16040960209) (lf 122055320911886) (lf 16040960209) (lf 16040960209))) (node (node (lf 14429642887) (lf 11275427880) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 109961363914776) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 8486367067296275890234) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 129757271130206) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 878307490923020316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401632412) (lf 105565599039546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690001951) (lf 16577331248) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 8191246184813662093372) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3391797) (lf 1335435) (lf 1335435)) (node (lf 7181131821) (lf 1144009971319988270) (lf 7181131821) (lf 7181131821)) (node (lf 8486466154191170060422) (lf 1144000075715575836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960547) (lf 107761266884616) (lf 7449960547) (lf 7449960547))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482931) (lf 116557561462868) (lf 1482931) (lf 1482931)) (node (lf 184724396580936) (lf 1144008871808598060) (lf 184724396580936) (lf 184724396580936)) (node (lf 1007699) (lf 103364428267546) (lf 1007699) (lf 1007699))) (node (node (lf 12416393365) (lf 13423370312) (lf 12416393365) (lf 12416393365)) (node (lf 138001528627387) (lf 138548935098396) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117010369560772760) (lf 1116998268757999680) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816731) (lf 8781641049076476379150) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 810734803673841694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 116561655005256) (lf 12953575583) (lf 12953575583)) (node (lf 139652943790238) (lf 16577593424) (lf 139652943790238) (lf 139652943790238)) (node (lf 70926620958785) (lf 9445732872617296904260) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 1144021519816441908) (lf 15906250925) (lf 15906250925)) (node (lf 110514274869385) (lf 9150368779262130241576) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639370194860933164) (lf 8707529810309797806088) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46731190542357) (lf 3309935) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 1135024766928781398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045637) (lf 8412580084404233699374) (lf 64327672045637) (lf 64327672045637)) (node (lf 1728691) (lf 130853695766576) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 878287699444989976) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570860077) (lf 109962437656616) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070931) (lf 1135032458745249888) (lf 14967070931) (lf 14967070931)) (node (lf 141304224768221) (lf 8117360110635189665818) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12148121763) (lf 878296496611885096) (lf 12148121763) (lf 12148121763)) (node (lf 11806492703664571351088) (lf 15435874400) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8634112179769926238370) (lf 17181892736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 9445804944504986124382) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 954868683447631936) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679555) (lf 1134999473396383784) (lf 1679555) (lf 1679555)) (node (lf 69826438291503) (lf 9445669789237164769288) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 1035953271707844708) (lf 1368215) (lf 1368215)) (node (lf 16443416725) (lf 9298194936729743179822) (lf 16443416725) (lf 16443416725)) (node (lf 16712114357) (lf 140750642741316) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537361557) (lf 1026927927625547800) (lf 10537361557) (lf 10537361557)) (node (lf 106115557187757) (lf 126455380754476) (lf 106115557187757) (lf 106115557187757)) (node (lf 12839492374438441861148) (lf 1112497968739041288) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345000124) (lf 8707746005082144538672) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026919682631073924) (lf 878304193461829676) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 811075) (lf 9297996766251510611992) (lf 811075) (lf 811075)) (node (lf 1892455) (lf 999897535378866224) (lf 1892455) (lf 1892455)) (lf 3293455)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 954870335063883822) (lf 11879653543) (lf 11879653543)) (node (lf 56630687899719) (lf 9150395794262824747036) (lf 56630687899719) (lf 56630687899719)) (node (lf 8120999977) (lf 1071971072536854608) (lf 8120999977) (lf 8120999977))) (node (node (lf 1171595) (lf 3178845) (lf 1171595) (lf 1171595)) (node (lf 11879702701) (lf 109957605818435) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 9150449846254446313516) (lf 6375989319) (lf 6375989319)) (node (lf 16040730801) (lf 84672327663636) (lf 16040730801) (lf 16040730801))) (node (node (lf 31337759285257) (lf 11678081070) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 92369446043676) (lf 12953526425) (lf 12953526425)) (node (lf 16711868629) (lf 8486403096093294919738) (lf 16711868629) (lf 16711868629)) (node (lf 16712114361) (lf 140753327095916) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966579355) (lf 963877533110681628) (lf 14966579355) (lf 14966579355)) (node (lf 4362592315) (lf 125356808634426) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451359) (lf 16577429564) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881518900173848766) (lf 7674737355146901635140) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (node (lf 7181131811) (lf 900818890849321012) (lf 7181131811) (lf 7181131811)) (node (lf 4899528773) (lf 7822176178857304195102) (lf 4899528773) (lf 4899528773)) (node (lf 1007723) (lf 122054918258696) (lf 1007723) (lf 1007723))) (node (node (lf 5570207763) (lf 3309929) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 1117009268907638868) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9371981911925203976236) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 120956614574106) (lf 2007267) (lf 2007267))) (node (node (lf 12416393353) (lf 786499) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 102265185058846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376104027) (lf 9298194946625347829824) (lf 6376104027) (lf 6376104027)) (node (lf 9372081034554964132026) (lf 9445804900524521013262) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12953297049) (lf 878307491057238046) (lf 12953297049) (lf 12953297049)) (node (lf 17114325179) (lf 126457259802696) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329693) (lf 16577691740) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002305) (lf 9445669823322025230406) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 954870335869190202) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 9297996775047603634216) (lf 14027399365) (lf 14027399365)) (node (lf 15906726117) (lf 8781343808202534502408) (lf 15906726117) (lf 15906726117))) (node (node (lf 83418980732527781374738436) (lf 3424627) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123072213014) (lf 125357412614240) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308438262509879316) (lf 8412616113201252728878) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131109) (lf 114361826410556) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073901723) (lf 810731505138958360) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311925) (lf 126455112319016) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846119067) (lf 1144052852273938528) (lf 16846119067) (lf 16846119067)) (node (lf 139105067049149) (lf 8117459189826991996954) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15369347241) (lf 878307491728326696) (lf 15369347241) (lf 15369347241)) (node (lf 106115557171377) (lf 126459138850916) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 882803942785318926) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 3260747) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780697969049742) (lf 105562445185088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794243) (lf 9150620980841263448104) (lf 1794243) (lf 1794243)) (node (lf 13503584176538181550126) (lf 8707863076682223829000) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 1144039659006836836) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 7896044232040197341236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 129755660517446) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230805) (lf 1134990678310223896) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138605) (lf 102266258800686) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053717661) (lf 12013649934) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 8191246178216592326704) (lf 2089087) (lf 2089087))) (node (node (lf 11342766243) (lf 94567328907308) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 9371657643955939688476) (lf 1859779) (lf 1859779)) (node (lf 61029808365639) (lf 1112497972228702268) (lf 61029808365639) (lf 61029808365639)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 11879653513) (lf 107214061436974) (lf 11879653513) (lf 11879653513)) (node (lf 98531217785703672605851654) (lf 9297996768450533867548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621351947657871400) (lf 1112519965682810988) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1216014782356905990) (lf 3162463) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751766697) (lf 1035937878545055816) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989263) (lf 8486403088396713525292) (lf 6375989263) (lf 6375989263)) (node (lf 17248690353) (lf 108861583835156) (lf 17248690353) (lf 17248690353))) (node (node (lf 10268893333) (lf 13087703092) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 102265050841116) (lf 16711622809) (lf 16711622809)) (node (lf 16711868569) (lf 9150539925943575281722) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 7305757407988951777294) (lf 8523849851) (lf 8523849851))) (node (node (lf 14966579343) (lf 1116978478823964700) (lf 14966579343) (lf 14966579343)) (node (lf 4228341807) (lf 139650460008506) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 16577495108) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 8781541999571487998020) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965354530) (lf 98965375418420) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 4899528713) (lf 9150539910550412492830) (lf 4899528713) (lf 4899528713)) (node (lf 16040943843) (lf 5460875831733246869512) (lf 16040943843) (lf 16040943843))) (node (node (lf 10403111059) (lf 3260781) (lf 10403111059) (lf 10403111059)) (node (lf 12685090997) (lf 1144030866671910996) (lf 12685090997) (lf 12685090997)) (node (lf 14698602707) (lf 7084360467899201519662) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 140747824168986) (lf 2023651) (lf 2023651))) (node (node (lf 10404224882845128286226) (lf 15436177510) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 126454441230366) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255168603) (lf 1026930672914923592) (lf 8255168603) (lf 8255168603)) (node (lf 70926889492541) (lf 8117360107336654782484) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12886196380) (lf 86870747512862) (lf 12886196380) (lf 12886196380)) (node (lf 9371810785588751483038) (lf 14227865684) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585337444088922204) (lf 15839158380) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050873) (lf 9445732873716808532038) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 4765048839) (lf 4765048839)) (node (lf 7449485359) (lf 1035930178205564986) (lf 7449485359) (lf 7449485359)) (node (lf 936859236700815496) (lf 9298023796645367906344) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 7674728314962298044424) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515671) (lf 136352529055840) (lf 1515671) (lf 1515671)) (node (lf 121510330785989) (lf 9371846805035894243374) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 130854501072956) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618171440365453450) (lf 878307490654584856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 95669054717996) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605909) (lf 98418102820912) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 8191291202118238208026) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12148121733) (lf 1026927928699289640) (lf 12148121733) (lf 12148121733)) (node (lf 17248559293) (lf 136354877866086) (lf 17248559293) (lf 17248559293)) (node (lf 130307497681093) (lf 1071955127135223822) (lf 130307497681093) (lf 130307497681093)) (lf 3211529))) (node (node (node (lf 9740205152083657170948) (lf 3211601) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8781505959783715618958) (lf 1026927930309902400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925259) (lf 7379481350381815316524) (lf 1925259) (lf 1925259)) (node (lf 17114718439) (lf 81373390077966) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838725143) (lf 3506559) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 1135033563021803622) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248672278) (lf 9371783757939645825076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991351) (lf 122059750096976) (lf 991351) (lf 991351))) (node (node (lf 14832607389) (lf 878288799225069596) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472877) (lf 136351119769646) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135028616763637916) (lf 12013699092) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 115457138711704186634747966) (lf 8191345257408394657840) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419427) (lf 1035935128222482476) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 8486258964412544385052) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365720846534) (lf 936856486645727300) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473689))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 1135014320024813612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 7084324429206577840156) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016421) (lf 1062958375723958342) (lf 8121016421) (lf 8121016421))) (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 1135012668542779456) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 7084360466799689891884) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 108861181181966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1144050657881211000) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 9298023803242437673012) (lf 14967038151) (lf 14967038151)) (node (lf 2089207) (lf 129757136912476) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 878300893853155356) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 12080382004) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825498701915) (lf 11811577904) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358756543) (lf 8781532987974186729532) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 3959808045) (lf 1135002772938129454) (lf 3959808045) (lf 3959808045)) (node (lf 1035945575462789314) (lf 8412670146501176623132) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315742819) (lf 84671522357256) (lf 7315742819) (lf 7315742819))) (node (node (lf 86871016292486) (lf 3408225) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466419) (lf 1144024265844047944) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076936) (lf 1035922479141093420) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140753327751344) (lf 130851816718356) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1253525) (lf 13087801408) (lf 1253525) (lf 1253525)) (node (lf 8254873627) (lf 10469769244) (lf 8254873627) (lf 8254873627)) (node (lf 136353804878024) (lf 8412616123096857378880) (lf 136353804878024) (lf 136353804878024)) (node (lf 16980599003) (lf 9445624756539425865742) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218076303) (lf 756691608145297438) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 136352327729216) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 13959299123) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590881) (lf 8191345268403510935620) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1220741) (lf 3277117) (lf 1220741) (lf 1220741)) (node (lf 7315365933) (lf 1135006071473012788) (lf 7315365933) (lf 7315365933)) (node (lf 12101424440460528091144) (lf 7379481348182792060968) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 68726792478765) (lf 7674512142180183867400) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46730922074131) (lf 3244399) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443220149) (lf 1035945575126450262) (lf 16443220149) (lf 16443220149)) (node (lf 51132995625029) (lf 7084387489496965791790) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056371) (lf 120958090969136) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064504349) (lf 98967321215016) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853203) (lf 9150611991234194735176) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 6936768489915630878746) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11611218083) (lf 1144001176099864606) (lf 11611218083) (lf 11611218083)) (node (lf 11806492703664705601592) (lf 138552827412566) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772459235) (lf 15972884590) (lf 15772459235) (lf 15772459235)) (node (lf 3162371) (lf 8781650099156684619868) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 900825487919087680) (lf 97318524477583) (lf 97318524477583)) (node (lf 876611) (lf 9150485872852442087464) (lf 876611) (lf 876611)) (node (lf 139104127590573) (lf 9445624753240890982408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564839) (lf 139646433230915) (lf 1564839) (lf 1564839)) (node (lf 14832803989) (lf 9298185929530488422446) (lf 14832803989) (lf 14832803989)) (node (lf 16980582645) (lf 122058944790596) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569883) (lf 963877532842246168) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 116559775957036) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725718556701) (lf 806225706286743560) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 7674728336952530599984) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1026915284316078212) (lf 810742500255236140) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 882803945067020336) (lf 15906676933) (lf 15906676933)) (lf 3211535)))) (node (node (node (node (lf 548871) (lf 3408159) (lf 548871) (lf 548871)) (node (lf 3288670217) (lf 900815592314437678) (lf 3288670217) (lf 3288670217)) (node (lf 8412670170696942895236) (lf 8412499009715336232988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016361) (lf 990906279244038224) (lf 8121016361) (lf 8121016361))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430828) (lf 954873081494143048) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376005711) (lf 9297996777246626889772) (lf 6376005711) (lf 6376005711)) (node (lf 16040960177) (lf 129751902421006) (lf 16040960177) (lf 16040960177))) (node (node (lf 7895918115861830975622) (lf 13087604776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 10201333784) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 9298023806540972556346) (lf 122609976631447) (lf 122609976631447)) (node (lf 8658034745) (lf 130856782774366) (lf 8658034745) (lf 8658034745))) (node (node (lf 10671579287) (lf 900805696709787676) (lf 10671579287) (lf 10671579287)) (node (lf 9298010295745849426076) (lf 109963645616186) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825498701855) (lf 12616958003) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106334) (lf 8707755018878469062716) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3506485) (lf 1597579) (lf 1597579)) (node (lf 3959808035) (lf 837768496066019380) (lf 3959808035) (lf 3959808035)) (node (lf 1035945575395639430) (lf 8486529180390187106332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255299691) (lf 108860778528776) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 116561319559252) (lf 1532083) (lf 1532083)) (node (lf 14027432137) (lf 8486529189186280128556) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395718072385586) (lf 107762474844186) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393353) (lf 14228676692) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 139648446742556) (lf 138001394393243) (lf 138001394393243)) (node (lf 136353804779672) (lf 1144019866924875840) (lf 136353804779672) (lf 136353804779672)) (node (lf 17114816699) (lf 9445723835731228196878) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671595673) (lf 878300893987373086) (lf 10671595673) (lf 10671595673)) (node (lf 17114341567) (lf 117661166649416) (lf 17114341567) (lf 17114341567)) (node (lf 139652943757470) (lf 14764703795) (lf 139652943757470) (lf 139652943757470)) (node (lf 14167680482238421270592) (lf 9445804930211334963268) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 864793392365174842) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399367) (lf 9297942731852075089960) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441399517228) (lf 8781316786604770230280) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 46732801155093) (lf 3342703) (lf 46732801155093) (lf 46732801155093)) (node (lf 516153) (lf 1144031962425442390) (lf 516153) (lf 516153)) (node (lf 51132995510293) (lf 8486367060699206123566) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 140749300564016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407060603027) (lf 878288798956634136) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723570860061) (lf 117659019165736) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846151899) (lf 1135033558256894048) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768189) (lf 8781442897289941483546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15369412771) (lf 810740301231980584) (lf 15369412771) (lf 15369412771)) (node (lf 12953575613) (lf 16643981408) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 806241099852414990) (lf 1876069) (lf 1876069)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 954870336271843392) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 1144006672785342504) (lf 1794253) (lf 1794253)) (node (lf 13503584176538450182222) (lf 8191345235418162102280) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 1117018065000661092) (lf 2023591) (lf 2023591)) (node (lf 134705007206597) (lf 9371981913024715604014) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549861) (lf 114362497499206) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684861595) (lf 1035911486507892760) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472891) (lf 136350985551916) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788973043740) (lf 936847137911209992) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 8781532981377116962864) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 864785695783780396) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 1035911484024815640) (lf 1614019) (lf 1614019)) (node (lf 6913024071) (lf 1062947930162167856) (lf 6913024071) (lf 6913024071)) (lf 3326223)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766217) (lf 963865987097739310) (lf 11342766217) (lf 11342766217)) (node (lf 56630687883271) (lf 9297969746852769595420) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778593321) (lf 1062971569863491678) (lf 6778593321) (lf 6778593321))) (node (node (lf 1269899) (lf 3195229) (lf 1269899) (lf 1269899)) (node (lf 106114751783081) (lf 109964249792584) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 9298023798844391161900) (lf 7449731143) (lf 7449731143)) (node (lf 17248919761) (lf 96766955749396) (lf 17248919761) (lf 17248919761))) (node (node (lf 1261038683667218452) (lf 11677491246) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711688377) (lf 94568469331996) (lf 16711688377) (lf 16711688377)) (node (lf 14430150809) (lf 9298059835337991585850) (lf 14430150809) (lf 14430150809)) (node (lf 17249018041) (lf 140753461313646) (lf 17249018041) (lf 17249018041))) (node (node (lf 10671546511) (lf 85771235885084) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 126456320278586) (lf 4362592303) (lf 4362592303)) (node (lf 69825364418591) (lf 13153894451) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 8117459212916736180292) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342104577880981538) (lf 954870335466537012) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 40136939708425) (lf 7895981169550786134046) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136882) (lf 1135023663659057236) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430150867) (lf 9298276000423524368428) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 122056126218266) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1597536) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 109961766567966) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241869907) (lf 9298276011418640646208) (lf 6241869907) (lf 6241869907)) (node (lf 2072701) (lf 8117261028144852451348) (lf 2072701) (lf 2072701))) (node (node (lf 105563720745112) (lf 900806796221415454) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819226783) (lf 136352864600136) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 14899634270) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249067257) (lf 9445723866517553774662) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 3288719399) (lf 963872584167505978) (lf 3288719399) (lf 3288719399)) (node (lf 114912455598217) (lf 9371783751342576058408) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484331) (lf 8117360100739585015816) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840616371454885892) (lf 3506547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 126453166162016) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 8486403089496225153070) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 120958896275516) (lf 8121131093) (lf 8121131093))) (node (node (lf 6862900449933387776138) (lf 878300893584719896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221912093) (lf 136350717116456) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956933029675162) (lf 9150621013826612281444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 8191246166121964421146) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12148088965) (lf 900812289283219496) (lf 12148088965) (lf 12148088965)) (node (lf 12953559225) (lf 136354743648356) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 891811142040076302) (lf 7315693637) (lf 7315693637)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 3293515) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176731410598) (lf 105559559266368) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925315) (lf 9298275998224501112872) (lf 1925315) (lf 1925315)) (node (lf 16040943847) (lf 8781650052977196253192) (lf 16040943847) (lf 16040943847))) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 1144039662764933220) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 837768493180338228) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 130855172161606) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730843) (lf 1135014318682636312) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 105564793733166) (lf 106115557138589) (lf 106115557138589)) (node (lf 1135028616763703500) (lf 9530433550) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70927023726687) (lf 8117504237917893689392) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11745435815) (lf 107213927219244) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 6346436651858344083484) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1071960077420576828) (lf 131407143526599) (lf 131407143526599)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 12416524425) (lf 1035923581135798318) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768159698950) (lf 864776896805077020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843396739112) (lf 1153051258992459884) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 1216014783430647814) (lf 3277151) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11879686313) (lf 1117002671837872200) (lf 11879686313) (lf 11879686313)) (node (lf 7449731087) (lf 9150485875051465343020) (lf 7449731087) (lf 7449731087)) (node (lf 140753462198480) (lf 114359142055956) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10268893321) (lf 12483387450) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405299277976) (lf 105563585773596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852233) (lf 9298122885732774887482) (lf 16711852233) (lf 16711852233)) (node (lf 8389615675) (lf 8781532962685419290638) (lf 8389615675) (lf 8389615675))) (node (node (lf 14966841503) (lf 1116999920441557020) (lf 14966841503) (lf 14966841503)) (node (lf 4228341791) (lf 109964048269376) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424395685918) (lf 13288128563) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841345) (lf 9445624786226239815748) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965370914) (lf 107214464090164) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436416069) (lf 1035914782559698974) (lf 5436416069) (lf 5436416069)) (node (lf 16846282987) (lf 8190993954647226564616) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 117657073090646) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 7379508373079091216430) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 103365904662576) (lf 2023635) (lf 2023635))) (node (node (lf 10404368998033204142098) (lf 15436636262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 136350046027806) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376087579) (lf 1117002666804510792) (lf 6376087579) (lf 6376087579)) (node (lf 70926889361469) (lf 7231970434992514236436) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12886196376) (lf 1035914785042776094) (lf 12886196376) (lf 12886196376)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 1585337444088922192) (lf 15838666860) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224751809) (lf 8191345275000580702288) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 1116994971498381370) (lf 61026184060943) (lf 61026184060943)) (node (lf 647235) (lf 9371810772940340330536) (lf 647235) (lf 647235)) (node (lf 16980484301) (lf 9445615746041636225032) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023609) (lf 138547794247776) (lf 2023609) (lf 2023609)) (node (lf 121510330785941) (lf 1026916379263762478) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 140750105870396) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 900803497686532120) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810925) (lf 98967589650476) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 9127223304) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 9445723842328297963546) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15369412781) (lf 1116999921246863400) (lf 15369412781) (lf 15369412781)) (node (lf 12953526449) (lf 138553901154406) (lf 12953526449) (lf 12953526449)) (node (lf 15906676963) (lf 1153019920428040206) (lf 15906676963) (lf 15906676963)) (lf 3227913))) (node (node (node (lf 92919001325703) (lf 3244369) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176664227982) (lf 1035933476740448320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1053962173263921290) (lf 783720899605282860) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16040911023) (lf 84671925010446) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893331) (lf 3309953) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 1144040758518464614) (lf 4362543145) (lf 4362543145)) (node (lf 12618104419007622332438) (lf 7379562419573154644020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040503) (lf 129756331606096) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730837) (lf 774704907143184412) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 139649654702126) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298154428528259072156) (lf 9933086740) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634616894) (lf 8707854091473201627184) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503515811) (lf 1116987274916986924) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 9150341751067296202780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846502) (lf 1112511166905303108) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490073))))) (node (node (node (node (node (lf 548869) (lf 3293467) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 1144008872681259052) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 9150359765465805717532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040457) (lf 1071965574978715718) (lf 6913040457) (lf 6913040457))) (node (node (lf 756688309476966532) (lf 3490133) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416605737) (lf 1135014321366990912) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480325) (lf 9297969755648862617644) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696983726) (lf 114358739402766) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546503) (lf 10604339230) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 1144052853146370172) (lf 8120639513) (lf 8120639513)) (node (lf 14967038103) (lf 7896071256936496496698) (lf 14967038103) (lf 14967038103)) (node (lf 2023655) (lf 130856648556636) (lf 2023655) (lf 2023655))) (node (node (lf 52228882882575) (lf 837755301926486044) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697964) (lf 138550545711156) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690034719) (lf 12013928496) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204578824415) (lf 9445615774628938547260) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597575) (lf 3326257) (lf 1597575) (lf 1597575)) (node (lf 7181033517) (lf 1135002771931029550) (lf 7181033517) (lf 7181033517)) (node (lf 963880284776317062) (lf 963856088607408156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8255283307) (lf 96766150443016) (lf 8255283307) (lf 8255283307))) (node (node (lf 95667109314694) (lf 3440993) (lf 95667109314694) (lf 95667109314694)) (node (lf 434227) (lf 1144024269602144328) (lf 434227) (lf 434227)) (node (lf 184723389923400) (lf 1116987273641721900) (lf 184723389923400) (lf 184723389923400)) (node (lf 1007733) (lf 140747421515796) (lf 1007733) (lf 1007733))) (node (node (lf 101715094446217) (lf 13422911560) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 125354795368476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 117661972889752) (lf 9150485886046581620800) (lf 117661972889752) (lf 117661972889752)) (node (lf 16980598971) (lf 8117504219226196017166) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592731) (lf 774706006654812190) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 138551351017536) (lf 12953575611) (lf 12953575611)) (node (lf 139652943790294) (lf 13960110160) (lf 139652943790294) (lf 139652943790294)) (node (lf 70926889590849) (lf 8707854102468317904964) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221666949) (lf 3326269) (lf 13221666949) (lf 13221666949)) (node (lf 59927477755949) (lf 1135014320561684532) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614661) (lf 783718700582027304) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792429613) (lf 8117233999950018412552) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46731190509587) (lf 3260783) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460757) (lf 1117010368419266646) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995624981) (lf 7379562416274619760686) (lf 51132995624981) (lf 51132995624981)) (node (lf 1859795) (lf 122057602613296) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 17046790270) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 102265856147496) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846135515) (lf 9150620998433449492552) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672121417788) (lf 7305703371390492999706) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12148088995) (lf 1144021518340046878) (lf 12148088995) (lf 12148088995)) (node (lf 11806492703664705601584) (lf 139652339056726) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15772475619) (lf 16577839214) (lf 15772475619) (lf 15772475619)) (node (lf 3195139) (lf 9445732885811436437596) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221927) (lf 900825483422752832) (lf 131403519221927) (lf 131403519221927)) (node (lf 876635) (lf 1026913080728879144) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 8117504215927661133832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 139651063988320) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 9371972905825460846638) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 129755526299716) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569877) (lf 83572212629528) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 11543511084) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12839492374438441861204) (lf 666607519627640840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 8117450194722365145136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1026919682362589316) (lf 837764098019508268) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 581699) (lf 7379481339386699038744) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 891811144321777712) (lf 16443547845) (lf 16443547845)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3440927) (lf 286739) (lf 286739)) (node (lf 3825541129) (lf 900815587818102830) (lf 3825541129) (lf 3825541129)) (node (lf 8412670172895966150788) (lf 6862999529118679597084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912811049) (lf 999913478498795600) (lf 6912811049) (lf 6912811049))) (node (node (lf 900812294652502150) (lf 3490135) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369129474381430824) (lf 963880280748900424) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7449747535) (lf 7379562415175108132908) (lf 7449747535) (lf 7449747535)) (node (lf 17248936145) (lf 130851414065166) (lf 17248936145) (lf 17248936145))) (node (node (lf 1253401) (lf 11543863340) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 138548666662936) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 9371810782835944980538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 140752387571806) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671579279) (lf 900827138327379996) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808193998979228) (lf 117660227125306) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825364451415) (lf 12617932860) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106302) (lf 8781541995173441486908) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 7181033507) (lf 864790093830291508) (lf 7181033507) (lf 7181033507)) (node (lf 1646665) (lf 9150611967044938924060) (lf 1646665) (lf 1646665)) (node (lf 909419) (lf 114358336749576) (lf 909419) (lf 909419))) (node (node (lf 1543675923) (lf 3178857) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 1026937276360065108) (lf 1466531) (lf 1466531)) (node (lf 14027423944) (lf 9150611975841031946284) (lf 14027423944) (lf 14027423944)) (node (lf 2023669) (lf 108861986488346) (lf 2023669) (lf 2023669))) (node (node (lf 1253513) (lf 14362894422) (lf 1253513) (lf 1253513)) (node (lf 855787295844221082) (lf 92369580261406) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136353670561944) (lf 9150611986836148224064) (lf 136353670561944) (lf 136353670561944)) (node (lf 16846250171) (lf 8781650056275731136526) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953313437) (lf 878304192522305566) (lf 12953313437) (lf 12953313437)) (node (lf 12819325103) (lf 13422559304) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915530088606) (lf 14765416540) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14167680481138641207360) (lf 8191291226307494019142) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (node (lf 15906349229) (lf 900822189384204346) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614601) (lf 9371729708147047514152) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845590572) (lf 8117261021547782684680) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 417815) (lf 1144031966183538774) (lf 417815) (lf 417815)) (node (lf 64327672045589) (lf 9298023799943902789678) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 107764756545596) (lf 2007157) (lf 2007157))) (node (node (lf 120409073885339) (lf 878296495538143256) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738221977645) (lf 11275075624) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967070875) (lf 1135043453861691488) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 8117414153830718210074) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12148121769) (lf 837761898996252712) (lf 12148121769) (lf 12148121769)) (node (lf 12953575601) (lf 16912449632) (lf 12953575601) (lf 12953575601)) (node (lf 7315693667) (lf 846775145766289422) (lf 7315693667) (lf 7315693667)) (lf 3416479))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 963875882702389312) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 8486529186987256873000) (lf 1925325) (lf 1925325)) (node (lf 13503516619794991923246) (lf 8781641045777941495816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023575) (lf 1135032459752079460) (lf 2023575) (lf 2023575)) (node (lf 121510330671253) (lf 7084387492795500675124) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 120959567364166) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832345243) (lf 1035935126880305176) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021045) (lf 138550008840236) (lf 139100906021045) (lf 139100906021045)) (node (lf 121510733455517) (lf 1062947927477813256) (lf 121510733455517) (lf 121510733455517)) (node (lf 9335178535360133824700) (lf 7674737344151785357360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154452519) (lf 954857688331354156) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 7895918118056491204636) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1071955129416925232) (lf 7449927751) (lf 7449927751)) (lf 3178773)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 95666840535086) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768226848834) (lf 7084387479601361141788) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8120770601) (lf 1153057309192093790) (lf 8120770601) (lf 8120770601))) (node (node (lf 1171471) (lf 3277149) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 1026930679290298440) (lf 11879702697) (lf 11879702697)) (node (lf 5302181903) (lf 9371810775139363586092) (lf 5302181903) (lf 5302181903)) (node (lf 17248919729) (lf 103364025614356) (lf 17248919729) (lf 17248919729))) (node (node (lf 10330428896601853558792) (lf 13087653934) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 95667980976156) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 8412670162993851039802) (lf 16711868617) (lf 16711868617)) (node (lf 1153058410315284664) (lf 8191147080333092323342) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966579351) (lf 107212853477404) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 136351925076026) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 13154803780) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2105473) (lf 8191246189211708604484) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 1342130966160048162) (lf 963869285632622644) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436416071) (lf 774706003769131038) (lf 5436416071) (lf 5436416071)) (node (lf 15906726115) (lf 130851011411976) (lf 15906726115) (lf 15906726115))) (node (node (lf 10403094675) (lf 3195245) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 1135023667417153620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698586323) (lf 9372062976718496792620) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 129752707727386) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 15301959780) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 117658348077086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8255152219) (lf 9372062987713613070400) (lf 8255152219) (lf 8255152219)) (node (lf 68727732019293) (lf 8781343814799604269076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10604478616) (lf 954849991749959710) (lf 10604478616) (lf 10604478616)) (node (lf 17114325167) (lf 138551887888456) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313297) (lf 16577708126) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969537) (lf 8707863110767084290118) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 4228259887) (lf 963877535123947578) (lf 4228259887) (lf 4228259887)) (node (lf 13490495625) (lf 864783493874843688) (lf 13490495625) (lf 13490495625)) (node (lf 16980484325) (lf 7231970428395444469768) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564857) (lf 126456924258400) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 9150485876150976970798) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 122058407919676) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043492070650799079562) (lf 878304192119652376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311917) (lf 138549740404776) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 9298276031209849946212) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 9445624763136495632410) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369412777) (lf 954855489308098600) (lf 15369412777) (lf 15369412777)) (node (lf 12953559217) (lf 138553766936676) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 936847138313863182) (lf 7852564549) (lf 7852564549)) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071953480082833550) (lf 107215269396544) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1925339) (lf 9372062974519473537064) (lf 1925339) (lf 1925339)) (node (lf 17114718443) (lf 9445732839631948070920) (lf 17114718443) (lf 17114718443))) (node (node (lf 5838675991) (lf 3408255) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 1117019164512288870) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 8486340042399976734772) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443416757) (lf 140750776959046) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861589) (lf 1143997877564981272) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472885) (lf 109962840309806) (lf 139101174472885) (lf 139101174472885)) (node (lf 995415378645057692) (lf 16577052686) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 69826438225983) (lf 8191291214212866113584) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11342766215) (lf 1026927928967725100) (lf 11342766215) (lf 11342766215)) (node (lf 55531042054213) (lf 6862945485923151052828) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 891820490371940420) (lf 131407143526567) (lf 131407143526567)) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 1035935128356700206) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 9150449837458353291292) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843262521384) (lf 1153052358504087662) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 1216014783430770703) (lf 3318163) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953460909) (lf 1135017066589290568) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 9371846803936382615596) (lf 1712209) (lf 1712209)) (node (lf 140753462198448) (lf 120956211920916) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1253527) (lf 12482797626) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 109961632350236) (lf 1531963) (lf 1531963)) (node (lf 14295834777) (lf 9298185936127558189114) (lf 14295834777) (lf 14295834777)) (node (lf 8523833403) (lf 9445615749340171108366) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 1134992876326379548) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 12885688384) (lf 8523341883) (lf 8523341883)) (node (lf 105785658223678075989245982) (lf 13289021510) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70927023808609) (lf 8707800059272789360708) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1026919680415924276) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 6862963506918730334248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126030764565946594) (lf 5682263782215928414216) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14161240211) (lf 3342701) (lf 14161240211) (lf 14161240211)) (node (lf 12416622741) (lf 117660831187030) (lf 12416622741) (lf 12416622741)) (node (lf 14698569875) (lf 8412526041208705155118) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 107763951239216) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426501156891) (lf 16644137080) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 138549069316126) (lf 35738222026781) (lf 35738222026781)) (node (lf 6107586587) (lf 1135017065582428232) (lf 6107586587) (lf 6107586587)) (node (lf 68727329366109) (lf 8117450179329202356244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12886179992) (lf 1116979578335592478) (lf 12886179992) (lf 12886179992)) (node (lf 70922862567481) (lf 14362083414) (lf 70922862567481) (lf 70922862567481)) (node (lf 1585337444088905808) (lf 16577822828) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 17249050817) (lf 9445723872015111913552) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 3154436111) (lf 1135009370007896122) (lf 3154436111) (lf 3154436111)) (node (lf 745551) (lf 900812290893873192) (lf 745551) (lf 745551)) (node (lf 16980484269) (lf 7674737322161552801800) (lf 16980484269) (lf 16980484269))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564851) (lf 138546787385411) (lf 1564851) (lf 1564851)) (node (lf 117112149942421) (lf 1035923578652721198) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 108864805060676) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286173) (lf 954846693215076376) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 102266124582956) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 12013600776) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 7305757426680649449520) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15369412741) (lf 1134999474403246120) (lf 15369412741) (lf 15369412741)) (node (lf 17248559289) (lf 139653412798566) (lf 17248559289) (lf 17248559289)) (node (lf 15369789637) (lf 806241100657721370) (lf 15369789637) (lf 15369789637)) (lf 3293449))) (node (node (node (lf 110511187370119) (lf 3260753) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 1035935129564659776) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 8486285994806401679404) (lf 14027432133) (lf 14027432133)) (node (lf 17114718383) (lf 96766553096206) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671562903) (lf 10201686040) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1144040762276560998) (lf 4362543129) (lf 4362543129)) (node (lf 12618104422856248573974) (lf 864790090944610356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974951) (lf 130855843250256) (lf 974951) (lf 974951))) (node (node (lf 990895282651873428) (lf 878296495806578716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 103915996946589) (lf 102266661453876) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135028616360984732) (lf 16577101844) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 141304358985951) (lf 8781650074967428808752) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11745419399) (lf 1116999921515298860) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 9297915703657241051164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108012517094375590) (lf 1071964475467087940) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p39219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc3d18ad092db0b6416b82d505ee0a9c04a896d15aa1ea408c8af90fea1c843eb83370f1e20c452d867f072628740f782d292db19ec30043c385ee0a9c04a8a6515221ea43d18a9f154a1c8419b878f149e19ec33f839306762a6450681f1050a0b4c81483c292bb25644b9896712ba1e8c4bb87210f1e19ec307896c92c723b4415495f8e5a1e424a9c1f103de2ac48278a108ff30bdc15382091fd20ae23e8c7d710620b4a167c70314121c5c3e882d1059e0c3c18d831505e60b5c48587f90a3a145c5548a3714de258c55e86e3019a29543d487a306762b2456682b70e4220ac3c787cf0cfe21344af47f98e06282438b87d106360c5416b890b0042006404687f90a2629bc55e8a8f0f521e8c5648acd0e421e3c33d860f15851fe63818717061e0c6c16d82d708e20254049802d00520064077852708121fe451d8aab12ce2a4406680f500e239044de89ba8ff31c0c38b831b0a4e0c3c18a82db05ae025404987f9136228bc4a987a301ea292482089aa93630064238802d081200a43818717061e0c6c077831505b60b5c04a8093136e29ac4ac8a65019a03d40388ab5136126f64e181aa936f0064238802d081200a43818717061e0c6c07782db05ae025404987a3138a03d44de89b720822ae24e2c31b20b2183c4ae49bd812a024c07a80cd137a2a944e28071156b06ac72089c38a0a390a4dec7210f1e1e442d289b50c1e19ec4de47f980520064077847908e2025404989730aea03d450a8a8d019a1fe454289c30f4606ac2d28b068ff31ea42af87f914c92a3655a87a914d5285652287a9145d282601586eb003220a637381e68ff301c472347d3805600843c787910cfe19ec28390448fa31c0c48582d705e60c5418d88290fa614742898a8f14de258c52a8abd00e20e4c19d87a90f462b2456681190e421fe43c787d10cfe213c4afca0914291f4e485882906360c5417982d705aa1c0c04a87d312be2aa45358517151a2aac03887a90f462ad455c81190e421fe419b878f0fa2294433f884f07260cec5088a09850a0f0a414c30f06360c5417982d705aa1c0c04a8953145e28dc28b8a33147601c43d487a3148a292408c87210fea0cdc3c787d7145a19fc33d883105520e4c5048a4103de1bfc16947d380520064187831b01de0c5448580210dc620a437f9059019a1f4c28b808d2076359a3e9c2a705e629bc3e98a5494c320ac3e787f7022920a618a82d905ae242c04990551c7629bc52a882903de298450a4e3b9216415400c830f0e260c54238802d0056145c2048e3b14ca185453c85c320b717a4828c65b03c138ee00c80210636145c046890b20aa414482c80cd0dc600a418780ef05e60b6c16c82d70e060254049802d20b61b042ff85fd203e06ac71d867b20ad38ee5488e3b1375415e3d487a3105a1c9c5835055a0a200a400c830f063603bc16d82d7012a024c82a81ab20ad416e16b82d5012a0cdc485905120b2033437182f305b2024c82d882d14b220a40f78a1714c319f413e482d854e1e8c53087d3822a0cec3fe82b70fa620b282dc2d705aa006418787130e0600ac3c885010d9a170c0f3505986360c5416b870312b225b4829c96712e61e8c4bb87210cf61e3a828c1f120a220a48298a5585ae0b5404a8a55066e1cb43938acd0f3a2b2282bc021003225b456189bd019a145c0468a991c7701c471d505580520064187831b01de11c4016802120aa25b456180cd0a2e14140468409153201c47208e438866390a82ac1f120a220a482982d705aa11e404a8a55066e1cb42d3505385ae0b5404a85170c1e2a4452787a3066e1cb45525051862a29bc28b860f14c920a637182a705e60e4c19d82d310621f5c41482b49fcf0b4c7f387f4a09f080433e8600a09b1fe4470884ea0971b9438b5049875a1c8471f8790945328a4503822514c1411e36282f09c9300a40108507032e043271fc479036216a271dc095012638ec72481851c7d411610282f0a0871f4c3fe50418b4a06aa81fc2ad0e0a1cb4366503d869e0d5c522497392ce25cc3d48958a07701c4493503991ea222281bc7210f1d09e67178e2b086238b213bc27705ca09e281ac125206705e40df5031838208123f9c8c90fe540be2a481568ee31dc4358876ca05b0ab43938334a0570ab419743c9872a0f2416990299fce212a813c70703fa17242fe4c5998ba315c3cf8c58a04b05e42778576a0471bcc2f45021862e088280fc505084d407680085d51167217430d87cb8f9622ca80dcfff2002406645c901791b2216280ac3110442404e17283e289ff1c0427f501191c220d2807c3ef08512a065818ad90f462a02806c311062e06f2805c2b102063f42804c1f90c01401e04980a693f308042e185fc939327e430689c89fe710ec7f9500591ca204a801c20d051540061f285d500760ff27ffc5d50c953ff6464889690371f2c40d4ffb8c6a11f27fcc54b0d99205647388149fef097404e4ff58a9e11f27f9c05100e93fc6317825b046d3fbe27d86ad11163fb647688d090c323944304feb8c52192a7f4c2d310523f9e47a88309fcb086c0454fe380ae02727f0c5ef19353f7e23082369fbb23943f14fdb823a0bc27ecc8e50ffd3f5e40088e70fc93f5623784ae915322ac4544fd3896613ea7e8c70703f20bc27e7c1f90bf93f360e281d10069) (ReplayFast.packedGroup 6 0x277e0678561026e3cd23b6c0710f561e7c20286650e1628444f68a890cbe1c843b6876707061bbc29482cf0371101603889df14d6101450bca890f562b8a202c07113be2844332870b142e276430b861314e62a445688529080a26da427c84f11bf238446f4a1780e2284439087ab13a32744382860d0c2629f453c8a098cf6170c2fe82e50f1d277e332807113be282452f8a3b06d2285a539c7050c2e18343098a9115aa2b4433d85c3083e17ea4ddc0f701ea2af416789ba94bf2894571879915b928963d2879f160d285e50b87a514be29bc1128a2494df024c14c8a4e942f024c52c83d7044a293c50b4a5b8056008433d867f04092826038866513be08fc015801906ee07824efc23f0056006449887a514b628244ef4a5b92621e943cf8a5b075a250c38287710e42195c3c7867b0c1a184c5744a5b847e00ac00c8b07141329bc3b84a01844a285a332c47908e228042bb81790cc9254e3cf829f140d1996038870b140214a423884790aea15dc4a98a3f1412243c14f82510ebe29043324a0994d6282457182cf03792826015801914121bc437681e6947f0df41c18a3e92a701c450089530f3e24c24a9c47108f215d44a98a5b1261299682188e294b708fc01580190f562994358872114b62a22532c23f005600645328a6f8cae0792532c7690de228ee11f8a37805600640f04a338c2624da500c07109ca13842718a0102f628cc3a98a65037229ac51d87ab13a22a2438283b90f1e19ec51b4a3b80e229ac4ec8ae30e0a0ee43c7867b147529ae3cf87a114e52996015801906ee0dec0f04a4f8cfe09da500c02b0032280411f8a4f14b729040f0482d812a0ab44164a558e421da2527c095142215cc81681b914aa29cc52787a115c61c1439083b90ed21a343c74a558f3e1eac54489d10e421da432b861314f1293e4ec8a7314b20a1c19e8ebc940324c423c84710f4a1e7c5048a411402057c2bd8a4f053e243a527c02b00322914390876903c2199601580190cca079a522ca4d140d28065228a0094830aac18482ca941329045044a01940215cc4be8a4d8cbe0942500c02b003228041288a498cb6079a522ca450ae60a7c5004a45853e25f2520c79f0f562a244f687210cbe1da251fc9ed0f5627ca51dc60d15a928de3068a7c946711e4238857b142228bc1ba89bc945f27643d289de942b258c46e4a1194122b743d38a7294131e943d58a84937b18343098a090f4a2b444de8ad494132bbc4de8af8938b139407849bd8b8626f24e1c705209126f6015801920b526de37686570bd21b043b342cf87720b3a4d5c6f10ed525ce09280ea92b304bc04348858b8617a2418d04d023120b61d3832e859f02540498109208101c649f890b005a008438182cf09ea01c43fc882d0a3a1ba42138a330e2e28ec16c83150c1e28bc52087a30c0219ec524482d8ff201c41678703121628ec41686e70e2e0c545178a150f46292432b87210ece254c3b4482d8ff228ec27a802d005211e4260870308f600ac51f882d0e2e0b5416b8315145e28543d18a490e421b343c7867b0b9520b638186b10dca2854522879b14920eb43c7867b0c122902414c7030dce26c416c87168ff31c0c375830f0e2d01c6381802b00320acc03888290e2d07c6066811480e3242c17b82b3059e1c04381802900320b5416b83150e260c6c038851d01de22140f88a6b14e6256437180cd01ee20b4526883115121fe439087910b023f4c3ebc8890fae25763fa81148ff329ac3718a7308f211c404a8575150a157c79a83230ff120c6380839f0ff120b604a83370e4e1cb4542879b151107c627a802d005211e426082d705aa1c044ae80f703e22aac37180cd10621b044168a590e4e40fc56e879d15c520b63718701105920c604a833714b220b61c987f883e303dc16c82d705aa0bdc38084f5012a1e8c0f88831066e20b455c867b078520b607b87010dc6033408a882d0fea1e443eb858111123f4a418c0f70e021b0441885ff09660334208811509fa40e43fa41f18f4600b4014847909820bdc4b986c110621b8c06681f1207e415a418ca8d0e422ae20f8c7a905ee0a9c37180cd022a20b43fa87210fae2be452f883103e226da4b9c02d005211e4260847b012a00ac19b86cd0b961ea44b98a5f151a0e4c37180cd0ff125ce4b989778cae1da24b9c9530cae1d9a4a9c47908e2254a4aec02d005211e4260847b08e200ac4b9896720a625da442c2cf09ea00b4014847900e21474260831b0e260c5416a890b05ee1c0c23d8471005600844ae842d135622144b9896712ef1e8c4bb87210d9a172c32b87670ed2254e0bd8576910b0b5c16a82f7054e1c0404a80f7110a2aac4a98a8d0f46046455c87f50e421f5c19b883114a226de1c982d2910b03dc1538701012a12cc37180cd022e1fd43fb87d70f9e222441588851fa60adc2698339067616cc8158a5893571c045358a7312b212cc37180cd01ee045c3fa87f70fae1f3c44488851fa616cc269495d80e21c4c16c82b30e0600ac00c895d03cd25b64b187f692bb00ac00c89b10b86112482d43c385b20b5c3c786c10bf901c618d831505b20b5c16a82cf0e0213d4381890b005a0084213895d01ee0f0c307807114fa26c430a8a7880e301c4010802d084e0b644b689ab13622b543d18afc9363170c2ff49ab8c2a)) (q (ReplayFast.packedGroup 6 0x11ac2d485a70f022a34747844900d2109a546c48f09222a32571c19b15bb1e042d5474d8e9a1d5c3664ad984e61a1a56acf1d090a3caa568c7150a592af61008274954b122c246848f09222a9455e8ef100d23a2a566c12509d203aa564c24905452af655e8ef09587049427480b7008e03aa55ec46b089210a47868aa91d152ae645e8898956b0f441ef82f095630ac41578034955708345a54aa98cfa401a388c7110d992a962468ee4953f19fc3e14a998916124423685b71e3e2a247ce4a8f9f5616dc7d24825913e2092546c19b1e392a262828a85833616a2540c047090a13bc2044a7d832a066417848bd913e22f253cc049081929ce23b85a894df19dc23e495f8e0a0ecc4af47918e0a1e42535c04308ae1032532c3190441298615580dd061a0b2a197c2ad065d1f8e3f188e50fb1297e09281be9467025404989bb85b60b5c0d549a7942224fa43bc87708d1251e42b887a865f0ec4197482f875a0f8a0eec94303ba3b3423c847112621ff43cd8315128e20bc1d689bb123a0f8c48989a70af6240c2b18ec4934f0de4112890e920f01d447fc8d90fb91ff649f87a5126107761ed882d1286247447f81af120e1f0449f87fd03b923fe498894308f211c42bd89030ac60d347b047fd8da21bec1ed882d123a1c743cb8095026e240c0d988ff01ea0c1c38788dd11c623b445588eb0ffa0454061817f0aae0c843a241dd928602547a283470696246448781cf03ba28cc48548f3934e23ca52ec7e514b7239c45b45b98f2e16e252cc52d0a4e1ed4527c6e913cd0c9e1548137064d292615483269097212c47ac8f511e5291629e81850279290e058813c90af239c42b4a3f90c222d251dd01907f928be3b2857a945b13940754a2987ce125c02b841b0136289643288d90fcd275e0bd857a9387226c47288789377024c527485190a2214c47849958252022241cc8f51071261e1418912930707e42ff4973805200644b94889875222224b3c0fb096613f2452ca61056d22260fa829504e520ae01080190f9f04bc04447178e06412a2dcc71700e200ac00c89c305420dec1bb85b911121a7a2dcc71713860ddc1bd802b0032222438b89c306ee0df41bd836d00e20a8418889d7067211ec23c847100560064352849f079a289411081e905da07d40fc86ed0d0e1c843c887670b02155c2bb8a290a3e1f3c4c38a2d054e16e23e7c2a9130624642dcc2fb0dae0ad441587cf0fee22942dc89671376032408a4983932a260c2dc82fb0dae0ad44b188a4945311c42574a2588e2285e22c84ae941314142d44a07825e06e24e1c9c313ad280622c822093fb135436649d780e2276449f49bf876e19fc0fa827c8e2f1c5c3fc80710e2e0aac18586f1059611e423889bf0e4228043b549bf8e2e01c4155830b0de2073c1658095205a11e44a982a107c6049417382e907560ea42d589bf01ce05e450389d18d861daa4dfc4790b5628a44e889bf0f3e275a4e8ca5d0f3e29624dfc09513fa2b644df899b06922742503c2a10a5e14a428784512029280627289f382f215da38bc0710e2e27663818319209525de3768976939b0b9416b82208e2f1c5c03889bd127e270e49887ab124526f618883ad05420f8a38bc71700e200ac00c89530542270c0d9852f202a11644de86a4938711e423885771385254e4a98a808e2f1c5c2b989c28e2f1bbc04a902d00e227344ec893f0e0a1c5a4ecc07113b22a044f3c7030e2f0c6438b49d980e20c444ec89df8e061c5a4ecc31108f2025456c8a5d1486266c581834505420f8c1d589bf0b5627462c681371ea1273e09280e8939b27344e1c9c30ee1273603886ef139e0c4404a902d139a1c843a789d114b20a841f182510752275e50089f293a30c443cf82a107c609441d48a28939b1bbc4e649cf92a61c844e6c769138700ac00c89bd8cae197c0f448898cae07a2167c0e30aed08164d3888880e3081403882cf12a61c844de89d90e0a18343098ad514122b424dec0710f560b3c10289530e4227424d2c18b05a64044407495394d6285a167c2cf024a081403889e5036606c44a9836d120626f4092847908e2145428c857713ce26924a9c2cf040a01c44a989bd938624c43cf894692a70b3c0d98205024a279423c84710a2a15dc4a98770934b02544ec89d7139a26944ef89ce92a700ac00c865703cd1f4e0b38eb2840b0b3c0388a11145e297c1898705075a254c08f81b10fa6081417882ab137908160388a5f059e28441d681b114de1c1423c802b0042081452d87930f1e16a436085050bf5254e1d687050626047c4a98e3f0f221e4c3628a5b05e1254e238802d0032145428c84088fa71c1423c86b10d6e1e443e985a8905f0ecc4a947d58faa20ba15bc2a7056d27be38287210f19279e30b8926822f299408b49e585560ddc18486f10595272638389b0934f23d446d4953812a0ab439683368edb0c241f14405853e0944015801914910b3e498840500e21e7c3b682cf12a62894503837b1489199632f8770859f01c43d289430eda0eb438287210f1e101433280710e1619ec16785290dde1dac1bd89c8859f1db41d687050e421e3c33d84050cca01c416789e5134e1bbc3b5837b121d27961d6870505560c243e949a78052006407789a70ee2197c4e449a7812a28fc1b6837b13de25f44f389a713ca) (q (ReplayFast.packedGroup 6 0x3c040b28ae30a9e3ac2458c36709163bf41b388b1145a0904049827f08c241dc6b45069802e41a283bc48b0e823be2516c48b09263bec24590731e8a3bf4120809304fe11845168d698c9a22dc45d88e711922084422828d0522094c1038d69015528b6245873b1e0122c67218367091638bc1b3848b09263bec1b390730916090483b83c1077a41e477e83670916118422f864d116e22e445d88e711b223243ed88b110b2225c77c856d09863c043c08ae308e611b42a68a2d0ede1bb4106843b20023fcc7708037081d28b63e1870b041a10ec8008ff30c3e3b8401b8a2ca0f3122c83c87411df941e62458ef8a0ef124c2458efb0782122c83acf451e0141ce24a848b1dfd41c625a86cc9f6f3edc326506f841a3fca468c8d10d594196190845f20c941b60a0800f047541ae01281e4a0d300940f0506586ca04fc421cfd91085417e2e6864aa0b315a482ac89510f53d5e45b88e710f50d9e1b38ed08fe312147ab445d812a064c723407b91ce1fc203cc07b000201e21b3c36708ba4162801c10f03791f763ee88d9104528ee7ff85d514753d5e1f68f570ae91176779836708ba415439d90029eaf13b426d905e88bb41941b390551de61cd424085430aea138422e4f41807238b222ec4810e6a150c2bd85750e7605bc0bc84c302be3d5c0c09045085e11743478f409eaf150c39d8ef715ba3d0677a849d1d09204e058814088bb11747ab8f9d1e8200f440983fb0fff1ffc4728854911b2384446506783ea09d2832d05506ce1cd4831c4810a8615d42a1819b0b5214448224331855a0cc2830c5430af5417e23e905d8c7a18ec366505586ce415482c49b1888626c282ccef30e823bba82ac36720aa416282dc0b10642050282aceed09223a1424790550e763bca82ac19b0a86415282cceed091a3bc282bc5130f85415677b8add1de9414e1f6804308ae102a826cfb91f6212647d74fb9891e12347dc436786ce3b42825c2430c9941262a18f4514aa16aa1b3ce4106cd411624084aea08300c423e503b8f1616aa7f4c041025a08740484e3b8902285a250c67908f90d9e1b38e3b11ce208481d84a106ce3bb4742849d1dea0f047f4503b851a0964742502d8ae211f2812c485204940a63938330a0230fcc3664fcb84b20a327b0cf61148619327c8c5b30ad53e3627780ea9ec311847b04d67857e03ba577cab50379290e80288b49027117c52143679da212841b3815f1ace3bb4577818f1de2126477a8eaf1c82024c2308ef30c9a22d445b88e511ce1a3c40988211dee3e341e080a7052201747c84aef9c820d9c0af809315dd359e720809303362bbe71d88e7104202a40dd8253077a0a321b3ce4108c20d9c0c0818f15de359a1b3cfcb09423bb41b383c120073bc424c8ef51fd31a3c77b4fcb9c82024c0cd8e3b0152390c473825310420a2c7c8c20d1c593d46049819b014a008c054846d090216ac1db812502fe0574156872d06610d9e720809308c238ec4738821051a0a4412980ab002e00946b382071c8209fc45d88c9108a0d9a731c4c30ad9398645d836511922112720c2471de512862508e3f89223a126f9c4e10aed1286250848d03363bc26b5c81311ca207a577ceaf08be2bbc45a489591ce22526b4c017004a0d9a250c49109423a12516c5cd081d12862478f33145a123404984a11f163e447c78df31be239047a28e3e8943024c2478f33145a123472184a11cc2398c6b48d6b1cca3d443c08e3f8b5616b42a680a50152019c0328271156a3fa2250c0931e6612347e584a11c7e22dc47388210152094c8014fcb893e09fc35244a1891e12347998a2d1f9612827f4c709037a146c09887c305e21adc3b744a1891e3bd43c085ab0b5a11cc23684770a9e1c242508ef29363083403a44a18126118422f864d116a22e445d8eef1d5e239446c88c902ca204c42c88970ada15ac26184a11f1a02ac343801700ce26c4800840f1dbd3f2e77a8ef71e8a3bc27dbc8bb1ffa15aa7c6c46104a63d8619082389ea339847318e651e8b150c56e4f358a8616aa799c24104863e32795c3c1041a0a42516c491145a3a1278ec0b7205d390e0498f1c945b024c2308ef30c9a22ec4648845116e239c410848d091e09fc77a8ed11de20f04148828d040e094c0558023002e0094033806506ce057c5168eef02ca390c7574a2d82be368c6cf8543205e16ac757878b02c20bc474d813114590d9e1b382b31e3f09440f04f1d80ba0292723c0b71c87153c0ab4e419f221e047c74e3f88c23edc7c582470c9938ee45b84611acf19347794b0789562c0e1488afd904a220257cc7090e0a16ba579c46d15ab1c2438285a6954b0b8436485fc951f1c1438a83c2916722cc1fe4429954a2a3c2148af3091e1244236846b15fa2be456a4afd954a2a3c579806908d62a22547caf3091a12445478ee4953305ec0df4a8f88da14142d4819b1d052a3627187130a5110a65798a8d091a123c24885570b6e10a454c8a8e885310a457e4a898892407a214c06908d62a247e58449155210a2544c46d15112bf6236846b1e663cc457cc5050892169c33d842495e72a342458af30b6e3bda579c48b1dbe122c2428eee951b122c2488aa5151a3a14245848f08da2b8c77a480591922012577c8e50ffe0c8409f4ae98a0a169a546caa50a0a2a94247849108da) (ReplayFast.packedGroup 6 0x21aa468c8ed11a1230647688ea907723b441d489f913e23f23e4c8d90f91219646c88649067239441947c591ca1f1244dc8e5118121d6472889a8d5b235c356487391aa1ab2438c8d30d5911a6439846890df21c4234486d90de11a241ac87508d120ce436846885a720d416947c790660b4a00ac7c700291f363e680148f931f2400a47c58f8a0052849c3e50882175401d90929fc7125c7f1504f8086102a535c3ed14d5260e3838982a06f1c1481b4a7987da29e2817c707209d392608f8e48937b1ee44de5009812a40ba4fcc70713f14006383900882b302540ac4155812a05520adc09502b5057604a815c9f9f1104800442d87de10b2212c3ef084902ae04980aa8f1b1c143c64337855a0cda19ac2ad06691e5638287948f1f1c143c74157812a055a260c3f1098110261f684088f271c143c940c185620302165c2ab059517fe38385fe8c071c1c30145fb8e0e17ea552c7071f9d17f638385fc8c031c1c300442b87de10aa213c3ef084d172e1f985ca880f0fb4203440f87da103a206c3ed0819102e1f6840a8153024c05440a581260292287c7090a1d13b61f684ec8d7f1afc5524a8187da2a02862c7bb13b101c63cb8070919319c42cd88c7113b232444e50c380c6048401f90c188a2022285fc2f102460afc07450bd90ae1f6a276c049090a13b42f3840ea09b151c82650bb843e085c0c8818d05e142e6090803f216f086c0434df3890a37ca85ac06308a204bc859c041011142c62a18a08916f024c45b50af84ca40c2051c093031e40bc0dd802301760f3c1ee80a3215b099417848cb913e232a855c48507da138420750a98eea19c2853c5431509429609781bea147010c24283ed09c2115c204509582424252850c3dd2139427e02281e4a13b017c03082f0a12b4254075509b821e06da84cc6230ce1425e2a185a8a12b008c043509387fa423e80c864aa11704bc10d808ea0f701cc3f0c8490fc141d621b84a6812310e4253408f811e005c0484fed87da12142708049081107ae16986ad1fda20ca0f1c1eb003a078a053c09300ce09bc0535065896e1552826c5450d993f068268493092a3f0280dc81b100d20de1698853106d200647388009f0700bc077476d89b213ac366436787da11fc204428986ce125c1448e8105120d9c3b68f829f0f083403c4f8389263b5a7b0c3f108f91db614488b106ce09fc3b684951db511761f6804908150d967c187391f0d0a261b3828906ca124c24b8e8a86cb0d940af828911620d9c24a84971d1e3d84744816502ce39f422e8e7a9c8f02547234f618902150c82290610aee1a3c377851120ea1da244bca7715161e7c5414859912e232442d436586ce125c14483651d1912862a1857686cb12841b38497092a22c41448e8f048e0d940c081931d2239f41e0873b20c90d9613f8365036e0c4c3c5903b0b5a21162368519095d0d96123849704fe118422f8e9107821cec32688bb1192211444b83651ec23a242b684c310b2388422c812f095e14bc0de846d062a40ec1f1485988c2193445c88d910b2125c83d84af085e114c80d8e82a0f7125c23f8e83086a40027b0c16f20f512861b38497092a22c4144868f1d1d0a264588367092a124c13f828902be12848458f0d211e3c2c0c78f1d208a10bc0af809308c2091c7b080a70046005c02e80671b6a36dc7198eb514fa058480d8ea11dca048c7c64f61848e063c1298f60a1230c440df4f6188c23c3c75a873b1ec1423e0af8093015209c4189508b8d1e3c3278ecf0302ca3ad245bc18f1e391286049819b015206dc0dd83a90626128425787b9116d128623687b90b550a264588367051212842498f0a9ea31cac3c844a18926125478684a1012609fc845805d1c86029c0cc82510d1e1dc433f8f50a11b1d04326508b892638cc123849308c210ec80d8ee5211311fc843c453095d128678584810d1e12840c0818f048e3c3c1e0873b20ca3ad2250c27f012602a425082710cfe094418985711ea33c3c123827f07821cec64a8cb919520f8c3cf8315196931d663a8c6b0f3e31e245bc5190b590a26458827f05121db6049819b015209c4347831320c6029400b802320fe19fc236854f0b5a12bc0bf8511024a06f43b680ee85130a2413f869e85130d9c24a8f111162418c049819b0152094c7218367092a11841238f51095e3c1c3a0864d116e239c41090870512083471b5087877a06ec0de8519024a16a42a7817e9ea3066c23685ab0f723d4283bc0ef02fd3d460dd8f510379418e049819b0152150c83185ab15f241fc1db9076a10b017401f80868943024c2504333855a0ec41994fb788c2117c3a08fb6a1071b0431e85ff0d0d42065d48b9f0f3e2e9283fc0a90cfe16aa250c0a50152009c250507d855a0cca83dc3211cf941e62728574a0ef1ec481b48b186ce122c4588ed2a0eb1e1c2d348b186ce125c24588b11d0d41ce09781bc9ad30f041b24a2d826206f2458c3670926122c458819b1df522c61b390730126124c24588b1145a3bec0af8ef902ca059c7588e471d3928b65168efb1dfa150c7a28af920763c0412084610e76193445f8d69104f21244134313837606dc18983e29ad3369c0af8241012609fc146829104a6081c0558023002e0094033806502ae0bc4758825102c2078415f8e9c945b0f0477d90751df2)))) (q (q (ReplayFast.packedGroup 6 0x18a46c68d911d2e3b4471483e700a200e4253887b10f221f44368fdd10c223fc04d841900e61644089809d04c2097c1118015016602bc44884faa4573f7440f5229801608da913c62914770f9451d52258fda21da723c1a51c8d488e05a82f0a443439c41a521f8c52424a8afd15f028141f6393907ca10b04a484252098c5221dc404881d2411487610688d2a3cf090c8f3521b892a466290cc7e100e9485e8a683fca413482409e52158c52090c886864aa427015c24b809aa4232194437520f84ba027a11bc629048608da906c629046d46fe0ad91bf02ad482e03183ef08a2407a904c00f046d3fde24e8ff691cb45bc4728854a40f09747f187e710ca437a902d16f10aa3f74901c2631fc548061758274a3ff14142fe842c8e5b15ec2bb86ef0e461b321d9c72d07661e3a8fec3b102b545be01e916ea3f723043a151f98c5e19ba8fbc06d0bfa10928fac5530aa2176e2ed85e10d9947ce3ec91f190c2437a8f7c66f23db232c3f551eb89c2112420451e380860fb4243904f0812176c8a991e322a147a624c8832a3cf18a47ff50ad814a42b480351e5861a0b2a856c3b52159478e2a9847ca3c3094c80351df88fa056c3978330a3bb150c2ba51db839a00d28ecc1c105e1359e29e813c825704ac6b351d78a120bc28eac06500ce0bc2443c04908da154c2a890ed081d21ce4438872a3a7092c0f151d1890e13a420451cfa1da413a8e6c02503cd224641b8890a3970fbc7fd51c98302026a80ec1732039471e03682f0a38b00fc272812901d5470e28084c0a38318d47fac0951fe946fe1d88870a37b013403951bba3321f928dcc5b30acd46de191832503d546d624d8185013d46ce07486f701d546c60cd8e42a35f029c8d6ca7d1c8546ae24a85ef082d46a609790b6a34f18e431b86cca34b07840f285e30595468e1e783dd213a42da8d0c043090e1794125821b081e078c0f286f7004a021c090812d0595467e0128086a33b4134366863908f9466e1f6848708f94666317886ca32f011407551958a0613028c7c487231d45f624d917ca327140c05c84c0a32300bc0f2518f8bca117284fd09f0595463647287d881e7125c2f78263083628947f140ed81e6006c076518b826206fa8c0c4890bc617748c051898e9e1b328c3c18f015546162a886cc9ec31d7c3a7904d1ec21b328c1c18f21f54606826857b0aee1d3c4fe517f8c5e20ca566c047159945f60c2809aa2f701242f290aaa2f3115c04451778cde230c462881510ca3fc48bac00b083545ce47e8086a2e3121c22585e5209d450e021812f228545be26683faa2db01242f2840ea2d7063c054516987661cb43ca51678b8617f2863c49d218d437e24a90dea2cb29f405280a900ca09a41785163814a0194178516189d2103a880c49d2201457e4028468a2bb0f9402884350f9a217c1fd515b841a110403a90bd07f54566020805d22af086c4ac51558a7a21dc404813c845308a400a51538c7218dc8a8c4d709ce1b327edc12d1fb5453e21787cea29b218442a514b80c611440455149890e178433386ef081d451e377876aa25f44bc89f5109807a44228a2c4b90181450e2258063011145063c085a6a27f02c40b1813c86671cc4199513d85e244ee0818107006944e67ee809aa26f201489ac7e9013544ce438857aa2631ce43284645899a00f432286430ada2164874512f8ffe43a2896c023011144ae42a8539106544a67eb80a0a24f060c09e512580c600d2891c7390c99448628a8426a237090c88d511f8a0a109288ec3bd2005446e12c911722331f9404e5117902a18a412c886d002608da88ac62910d9444e85e83fca22310d41fd510f825e023a886c833116944168828236a217427404351098c9640648745107916a3ffa882c81d10ed440e42488f8a20301347fb50ff87c206d287ec3e1037943ee0b590d4883b1a1c2d685eb09ea107287cc269066143de2998876a1eb070401a50f38a7204fa878c4df0d9943be0b5901ca1db177c2f386cca1d7153c56e50e9899a0ffa08ec11d11f9157652d886d0aba193285fc045217d439e465866ea1c73f6429c90e3027943967ec85390282438e0088832a1c314e440950df8bde106a86ec41b21b719bc86cc8cb10cd42de02090b6a1af17ac3b9866ca1ab02dc0ab50a1879e4282869c26d200d43463148832a19f013404d50cd8236048c17850cb84da02a2864c3e10375431e026908384c6027283ac04d013940a603480aaa03b02dc0754fd38e5a0ecc1984fc184ba3f8a7dcc185148a002404d4a2d805e03a24b3c62304ba19c247ec217043e0bc2476c069014923ae17888e787ba28b2472cfdd11c309647f148d984b20272459c3e51165235e35c908291ab122c83a409189160242469c4412039233e380896687871c141e143fb87ca0fea1ffc3e507fd0fe61f283f887fb0f941fe44fb8e0213ea45bc7011fa51c3e37d870e89fb1c0427e477d8dfa1df23bcc6fd0ef11dee37e877a883b0f9c20e441787ce105a20dc3e708350ad615382b485730a9c15c441987ce1062455c16b116d21c6156902890a73f042458fb89083214c420484991c221c2169c8e105a51f3642487cc908f2124423481d90922072404c84910111fb642487ec90db239c436401591ce0052447c8ab111d221e4558886901722ac405486b919e) (q (ReplayFast.packedGroup 6 0x169a039c04d09224924039534588b204a42975341889a4d029a1c02f003a03ba7c1c0451f0607a2645c95f19154d06282852489a712cc269533f90fe129299ec3ef08f94c060268491219e1f8c980533b80d2109a7e5c8251f954ce65949337964e184c5895041a082056a99ac449080d4cce21f84a4a6630f0c2d3532f802e473250aca1505714cb6242840ea657124498f5329808a03bc993c02f03cd4c9619e8b80a647125c951532184ba0a2a98fc43d094d4c7624884a4a63702c452253198a9243ea98bc185219d4c5658f8b2107ee2c9a989c60517654c465d78bbb07ee2f22987c17d01d94c3636a870ea6170ee43c95309a1da4c1e024840e99070d541ad834919dd30166418c8518020cec6024c8599060cfc1a28c84a273013489c8074938b0aac15889c49907300c641835119114c166c08db5030a35ca97dc2ad05564bea646c17b0715321e9828c95190e0cec6465305a60a32241a38c84a60b0d041a98c82a60705e4277804701e14c0621f803b00e54bfe248809c9cb339647c98e5aa5fb05ec3ae8578a5f705ec1ed875d07114be643c84a69f733f647ee849b1f714bde43d84a6a5eb175421e83fca5e7013402b8e2ca17b42f47f952f19cfa02c473d52ef820a00d2976c47725d71c1c3828686a5d3013404c52e78faa1ab2972c589116d4b8e47a88a2a5c30a140f783c8a5bf015c24b80a09f27110421d8f929cb310f421b84431cb14b7624884a6a5b7251c25352d9807a0fea96bc4a7007a4a2a96ac7d511e14b4e41c88e8a5a3122c25352cf809a01d2966c06b201d4b2e221804d24dd4b2602280e8a58f02d4074515b8076456a939c43f24e54b1605892c0a58702c40b092c1a36a4afe7eb8a44a447011407680eb0556488a95ed09d01194aee00d801702194ae6287841f0a5d4ade311848f106516760c084f50b394ad60c085a8a567215c8b752b18a66123443650a587c24292957c513084d15fe02b841a8af315e4236857ea55b0804955c3b504e9041e08380ff01114aa6044808b03ea3f6a953c8930ad54a960b79008a547015c20c52a18a9e064c2d440d5a1c203541a3856ca53f1d042b6513f8a7244fa94ec8590ad94a6e1ed81bea53306740de5297864221dc40e8238a52b0fec949c8590ad14a460c780a4824f049c15e80e8a51f18a411d528d80a21062945c94707f54a263fc81e08fef19f4354c2010bf90ade07b82f9022a1fd43fb903912c613ec35482b6a50f153c0ac41fb806a2ac40fd82f0a3a31c8c392847c8ef7011c22491d08803196420085e887470e8c3bd5285802e00940f4528384e24a060cc80a8a4ff096c11c527d8862129293dc3ed090a11f2827c069200d351e38d877a9a8b1e741cc83c49a870e5c1e24c6594de1e3a631c47f209d29861c08a6098c3350c6328c630c0a31826a1cd450c2618346a14d459a8e18246a25279891a128c4e18596a4ef0e5c93ac7a706021c3c427c84f078949ce7e79093202e1184938c87d094d49be248926d894e49ae441809ca4d31c843c84f918a663e42912c1850a7a489404d52678a8611f2932c48f094d48c61f39230a4c7220c7f152618b62128a92fc05121be497678d8090a4b70ee43ca52598b6e128a92bc7350ae9495613187e51fc5494e41988b50c99494653985a707721e3a8fed1fd21a9493e0cd81bc814705bc051524d82de15242bb524b88ee15da878c4f121e1492691684a4823f04c408f82f0a27344e43ec524788d249167fe8566a48705ac0c990d4a48327940f1523f8336029291ec253015148ee1f081bea47344e443c48838fda220a91bc539246b20cc43c5231a1be188c908522d8fc2220a8e9c62923a547863c085aca3a7014424588d510f621e443e8a5b10c223fc3259155a3c2106a057c45b009202ba7c7c7590ae915662f291d2815f02bc2178ebd1db238a476985591da13e2e2518f1b90ca21f22acc0510916129c43c886121be1a3476d40b3a1a6019c44840af88b610bc76980af09d2103c2e684e901663b4424586290c9622f444084a6816708fc6c98ebd1b1e3b44714812507ce122c02886290ab23a040598067004622440758edb02f205ac86f8ed51d56218c2aec53910d915663148e2900a2122c1f388d510f621e44368fdd10c214c404d84190302164427a85a91dad02be2ac8ed30c5202bc9168e971da63c6c0258ebd1d023b4403383e71f1e128c43d887914b6218432590df0b9a3b6c85590cb0aba3e2a7c7c3e71b1e364c7c78edb219629f47c583dd0262057c0df4f8f87ce17bc86f886310ce21b446592310cd93e2e0c0819b031e3b5c7558f5f8162455278dc48b091a123c7c78f5f1e363e2c919c19b219502be314804b047e02bc6c98ebd1b1e3a04768806707ce122c4488edb0bde437c431886710ca21b4465866d246221f425152318ee614c42c28ed7245f066c2d54891a19609b453e83dd04320a8a2acced3112248b43148ed3245e3af47408ed11c52434c1f380511db6437c431886114b621b443c864b0c9a128c2e6855921563b52917c48b091e3e3c7af90d31e3548b69168ed28abb3b4476a83e70ab948b624886291d2e129c43d887910fa296c43088ff0c963b447148051083600e48f0c6091fe5224605780b38c523af47408ed11c52434c24580511db6437c2f788671196478433740af8922) (ReplayFast.packedGroup 6 0x29f48b1546b89aa15f2a34c70902120bc2a33c4890eca05ec8305465913621e2854c4992151518ea0c8878a7c30ff44a39260a70f0b0c0f148518f3a2142970c79b27c10bf617e92e0a44b126c912515d80764572897c03d225d445e1219116a0ff024c83f534784824e1a1e2c7a70789321624c93469907320c64252778da249da92fc44324bd19162338644a547125c95144638026118aa30c243243d3e4e2218f92824f00fc09350e9807a43a29f7c2fb27dd4dfe020937ea7cf0e649f3457f892e15fa9e9c39f27a5470e2a591c2a1d7064c87550e182c64382847d08f07f9517e0d483b7015529863788a60a8bb2f8c5d487a717c9515ea2b84a6a13f427c0f1545b8866437aa2cc063089e3f92a2bc94707f951562a4816f0af550ce3b29432a8a710f41fe894724c9514621e92648c9f22d4327544f8ab61922a26c5330b31270e4e1859aa8770114a1d544b87aa06fa4cac44f1329512616180eca88f00fc09090eea7db01049f6544583220f3c0dd4aa5889e41122e1c5c31549510e2298feca88311247f6543f825e1192812c48509de40942a2854726114e0e0229382a87b16dc254543b858643d4a1cd0cd259150de09092c898c711546315435891610e49b054338a9205d42be5431928e128aa17c16d065206440aa411da85e022408e808aa85f018402f8fdb11fa023aa16c1930a9e05b40ab542b89024d8a903c057240d3f960208fe4a85300fc84a47cf80ba1f3aa13c5ef04c63352914c8791fba21ec40a825924522362a12d11510f5508e06b8034a4c31234930542188fa40461f89010a83f110410692191f9d5076003800d00e94dae9b58090a1af141488f90d70b59506e0348a88a8330f9c2998493106543e62a980a921f24ffaa0bc43b246150562e68406a2c3011c8b052438a9e490aa09c54902de37caa08cfdd11b1503e2298b4a86370c6c4ef533f88a6463a8f5c569091a3ff499f516d890e45b2199c48523d5054e0a98332a32f05ac0929196a81b45bc08a52a3886a4a8aa05c5050a4d502624d809aa80f09647ef88d8a433486442f54058a6647a2a01c43721bd500621d90dea553017472192a923e5457e190862f22bd4ffe05b8154a1eb0fbc03690f4a7fb141c2d446838d0611f2428c71b10a235129fdc71d0e894fe637b80e323c94fde46f870ea7eb04240d5483181ea0bfc4188d42a7e7148407453f1875e09ca1e2c3010da20d0438e83c510a321443a153ef8dae0ad29a5c6d726954fb610d81e4a7d71c7452453e9876e1e4a9f3c79d27cb1c6c3be53e3875e0cda8b9c197033a45ca9f0c39912c621341e253dfa00a3f6411c823508ce003c0a053dd918223729ccc49d273107b60f682d2a7b7220c8da52758da249d29ecc3b724d14f5e3ae857a9f1b00640148f8ca7ab0bac13e53d38e3e1df27f3cfe702314f4618782caa79f093c33353cd9eae19329e5c00d013928be0bd8a2ea793405c437482f926a24c401a47b7862a1edc41752a9876a4aa29e3c4e50a4d265601f8994a78b1e140ce85aaa7871b9c4f353c18c222f329c3c53906424e1c80d927ea77f23549b38878a77b096493147ad87821cf43d653bb80820aec10e81e0a4c7498c46a53b985160bf414650578eba415c97e53b78ec61b329dac06900694ece28485f905e148ae880825d24554be67ee92f8a62f126c98b53b184b24ebe46c922ba4560a2a9d6cfdd10f2110c253536d8a720c849c3800f26d94eae23a8686a753019c13a527f8c5e49fa9c4c05108724e2404853a78f7e06fa9bdc06911024dec46584670cd94e669cc809ca493141492453a580ae437a9d1c539270d4e8624785b724b31cf492c939fa0aa15aa9cec26d209d48d691a84a29a4f1e8c693539ba00e41ae00b906aa7331fac4658670a72f0094813900ea1b7125486d9360a72b113c9c9c063201d4e465e68617169d4e3e2e185faa71b110c9c5c491009a129c9c4d22d00e947ce02e90069533014421d91f31fe511961eb8a9888c7118c0088465270e0c84403881b04754e1e190816502814e1605d818d02ad4e0e16181e09c8f05c4723538182ee0f6c1c7537f842a07040f053478c5e4d1a9bec5e30bba1b3230cc70b0ff2187430c82070b9a078a464c0a5200e060412988c8a6f7220443c88cb10ea166c2cb818109ea02ac21682530bd619ca9bcc19b0a0a02ac21685ad04a617ac3b98672a6ef16c424684a88853129c21484aaa6eb0f6c1eb86a2906f0aa41ce8836a6e7070485f537180d217d48075155807621ec43c887d10ae218447f915507f9410604a8553065a41029b3c49726cd117623f845ca5b710f496d92f4a6df07940f181c3058a1b32234c629048a0c842348835100a206c0a0800f251d4db67ec9005027e08d491ec18124794dae7ab864aa6d300ec21f83faa6cf21847ee80572546026c27a92b4a6cb122423b86550af94d8e22684aea6c3014420d535d9f9e17549ae535f814a06f4032806715694d7642e88bd0c914d6e35984f2a6b3063c476535788fe111c20453558d8e1acc9aa847f09e54d5636386b30b86102c279535388da12ba544c3ef15114ab647690070a0a4ab4216501f87de407a9a8c5431f1f12247c7534f833623b20f8c2f903e14d3607d88b6a6970bec38751c780d6471a8cbc0b7232d4d261758220a68f1dd433652498a86))) (q (ReplayFast.packedGroup 6 0x94c1a5828a84e309c407682c31db122ae785819b0156548477985050b5a10b498f868511023c444659378818b22cca3092711e1603140348ef3091a5482062d2711e161234253887b10ae4da4261880110f20f940628ea3115605e4092930f1d6e3b64a50853d04e218bc788427181da0afc02280eb1b7e556c138826f2445556e05680ab03020c840a154838c5e5282062d2711e161234253887b10ae4da443e88ff11022094400820d00f2043c06580c5290602ac129828b051e0ef412081b902f63b62a41c181031e359c75b5271a14e13d42828ef309164a344329270a09314e471248b3916638d41f290491c62520c711955b00d238b4245955f2aba38caaafce311c6a0f949218e250a7201a4716848b29b5556eaad8e33091a55762999425a84a4982aadc19b248602ac7129559091e122c71b8e2d0a0a10b434285acaab314e4a6dd425094d520e8b7901710fa4984a4184a724ca38cc2db848b1c6e066c71c8e2d0f024bde28285aca09322cc71a94db115605e40928045261e1394712857901d603b401182c9209238cc246853d25ee517e1f29114a093066c2a190490b5606e4a2f87b38f6640daaaac18f2549536e4598e351c4600f4a6d92f4a9e7215c1fc548da86245ba913d3f905961bc42bc4aaf808204b4a4648b391662aba6c9c17728952abe0979555236201043e78451155e0a2491394f31b66364c6db85b1048e1d042ea84a32a0f3d5c32854f380ba0104043821d042a29f4a7980aaa44f0fd435b86c50d9252f46c795071b5d439e1d483e2955f04bc55781772ab12abe097955507ea489c87386cb0d6e1b24a5e8d7b1b5e13cc2f485d5099a2aba913c3f5238b1c2435786bd0e0613cc29450e780ba0104043821d042a29f48d780ab037a0f3413a49c58e0614b2459c12f2aaa46c402087cf08a2556c14488b302f2471427289c5016a02e4aa7850f0e0614a2459c05d025e0104043821d0f9e114445990e7000200f46bf8d7b1d36553c8d7816f1d4a3a4c29e9230a1cf439c1239226916746c46db8ea11de236d401e91af11663c32873c05d025e0104043821d0f9e11447688d931b1e553c8d781791db6439c74b555b825e05ecaacc1bf2aaf0f6c3525555808236ec6df805d025e021c10a821d2aa729f48d780ab037a55461d48274aa9f010402e812f036e021c0cc819529f9553631194049fdf00bc96444c5899613147f7553789b254da987c4e5261d552e27a928caa9314cc88a55478c520914a6f536d82ca4db2aa2c8551f9d550e01d92daaa8317e4216553f891a4b6aa9ec3212a770584409553989165482a9bc0b9238554d60e185caa09718a482555338bd6403aa98c2411fe154be113828e9cc30f04730487380d2141421644d3896621cc269552d807a28eaa95c6230c9954a63c38732aa4f17341fc552581e2548e01781e8aa4301448aad1550121547e29e8468aa3b1254459551ba9e6401a873c03d116717bc2ea862307fa423c459885d0502439aa8cc5170f85545e2ea803d29b60ff2a8ac539256d48061739200aa27217445e8650aa23401411b515f8a7a457aa87c0bb0069543615582af03cd542e28f8574aa13122c2468f72aa0f17a43b785d50e822bc2a82c03d25b5520e01e84cd2905540e253887b10ae00f497a4afd894e2bf4145550185560abc35b86c90bd2079aa7fc5ef299553f610e821505e153ee31494a0a9f305c40ad4c478b9a3faa141c2870506311a07fc0ff05e153dea518878a9eb122c8f388bd1102525aa79c253148553c601e83fc9487175431482431486001484754ef9196532aa76c623211d53ae29c816508d1290e8f38a43046d53a61d78274a99718bca6554e78b4a1f0aa72c02f03c14c3e161930ea9c709c481454e1848e4232a47c1a5291e0572a6fc73b0c993fae1218feaa98b10f4a6254dd8c120a2aa6dc85d117a479aa6cc25b0ce1535e31192529cc3091c39d8e610c99211e3268847117d535695b8878a9a7296c41054d1816e05c496454cf8a920562a36c54f28d95336396847ca55723b4955904ea997096c33754c982ea15e2a63c4330882397aa62c4331dd9530e190928ea98311047174763a97e15dc3b1904ca97f15ec2bc84e3209952f6049805d00822ac28edc1df23b5464600d9190a9770aac15781e8a9731c14384819b0b5d52de1618177296552d61f7845b125552ce1eb838ea2cb01148b281e3250a07a41098219295a0abc8b1516585560afc8b282eb215b019c85654b180d223b40ca90aca95f1c1c384806908594d960c78158a52712249b28666a2671334949916ea013063c2a4816f201205640119133295b09a40cc80aaa95745bc3ff913e9cef16c42db8e76a9531c1c216519d89124672a53c48f094552960289154a9471234a50c53d1065527e0f19285052e401a8f4c5330c5e47a2a4ec21928dd3d6e29c85331eb5526e15882ad02b5526608180ff2591525e21884a6a92b10c496854938b6a1292a48c16f031e4024a47c0230149523610e8086a91721d42cb5489866e0ebc8035487816e05c402282c301e1521637a812523c946162a99184a9070fec4a3c94709555206236947f88ee199aa3ec42f203d51ee43d9376a8f3064487a90bea8ef4b2428f80f0a8eb066c0545473803e00cc0f054718eca0e2aa37c2bb03c551b605b815ca2c7) (q (ReplayFast.packedGroup 6 0x173432456598b8e17f2b2bc3b92051595624795428983140c2605515aa2a21e28f8d5ed2b5200048f888b4aca740049c7902703c95896b128866aca317942439160945b28b49c1564f8382427ab18c5b12c615936958887b24c141ee83d885e898302fc2605227861a489a855c0492155592e2809250ac93140427956478a9e06942d45645a27e3892b21c8df101d495e24284ed00924cb42e685df0c92413492b562189125882a00c051280159068ee91c3276d32164658c84ac7f14e4a0bc051092a505a8a6c05128b645347e7563d8e72573a8bac2452bd917162e2863e918b188c24a866f1186231440a886522ea4832b1dd1a72c0158e6afc824b2a011f3e02184570f9d58de1f680431561406e80d8812a8e30f5c1269470ac6b010c22b811ca553116495448a190122282968d2d11e36437a2adc55b07f158ce46188c510ae21941fe800121bd58c62999294ac5f3a9475c94ab1e0d58b66c18d8105e158ae058816122bd386e02095f8995b123c2468f0c988332b4620860d195d386670c8e1b05e158a60c795a4a1fb04bc87e49d18d6a2742b13c7090a515896465866cac4705740ab816d066158863b295aea76f1d4c9db50478d72411ab0fc7690d6618fab0ec17705860e1226ec4dd017203aaa92c2c32a4927ce24489f2aa4b0114a92423b827604fc00784670475069e226854f1412407c0d391c6ac37585c8c8547982f251e252fc17714bd586622c908a8983135426056178432084c178552587fa0fec2e684c32a495856240854909ca15dab09c44d2815580e0bb9602a00745bc42d87f3099a52ac05881812006034a227c063089e109a949c3fd07f617342619292a4fb122c93e41fb83f607fc178560d85b25832b08c85701960fea4cac0631329583e4f3852eac1b0b5c13e4e779cee39b42da8e70ac17117c230906cac13150c4f9560782ee0f5c0df56058e7a3e42797c48f1e5d468e09091a2a12b00fc84a560387ae297a4a3c94707f957062e682072b8158063b284890ccd57fe3b29292abfb069c81d55f784ce57daacac2b12b2957ee0b890d4abf30aac15781e0abef09ac17855ab898656aaac6c2ab2b1957d602282c32b824e0c01781c3204603c2af9c5cd293957c63b990810f421e8c5e64e6babe23ecc21a8e6aabe310c421f8e64abdf15cc3b755ed8c4628eaae4c16b2b9157ae226900ea93b0924a4e524fa8ea09a40cd9563247e019c08f916307ba493aaf4d5791196579e440926495930f5c56455e583262822af1c2632151355e80c83fe9a97352c6ab87ab1a61578624d8832abbf110473555dd8ff2079a00ec025003a0222aedc6f523c9576603191a8abaf06441dd55d58eea4e62895d12b22dd574e39a95d1890215eaae7c6230c9157362998566a9ab535493255c78586571a1b7d19103c6563c1b7815aab9700bc00e80f0ab9302dc85f55c79fde4e0aae2c54326cd42560bc9094ab8702dc13854798a924e14a3c55c184924e1aa3cc179008a02542a490fb016e51e27f2c0631fc94f2629893c8a767109c9d9900eab7f471c80f54b7849252daadec49125b556ee1a98b5cab73011487755b78c46192aadac4c325174a2c25355b3824a28b2819c121206502660c08098ab6315d44fec4e313f956be2a481750af556b672684cd1cdd534616194d0a0f3120483c55ab89024772a64c75d29914f7e19093deab53188c7ff54cf82de533a94fc4cd0a664a7aad3c3db2b4b05b40dc55a389ca15e2ad0c1bb2b3f0e9c1b68870ab3b05e42bc40b5816a143a138c12509ca09c2095c0450255566e24994a0ab33083454c48b380ba22caacbc3f3038600d2acac2ab01dd3ec62198fb08c5b18b429d8832a5c7080430052bb8a0e4aea3bec77d25c616eaabcc48f2af1564e094930eab2304a4272852eab1f05ec2bc558d86120bc2ac5c4512b11546e2468fc8a25f14e489754c180d2403c827820125550af615e80ec818b0314a8d842f2982562602087ceab0f1264a5055858a8640ea93fc32124fd560e0079104ab03066c055557f89325284aa2551b818a3bf4761951b1c5e031476194611df942f601d8fcf041a42f2a8dc05d2a3555f63119220aaf717ac91055798c4619ba55ccab90ca115a68b788590ad155de27a8181289955d628f81bea46f18bc91b5573a9465512ab8c0a5004603a418481b48ad314e426681630ad155be15f80ecaadb3d5c251556b8a7248d2ab4d45f10f6128aab3c629048628eaab2d1e910f1558e38487050b595586053928305560c248b1555f87ca556e2ea9214aa9f1cd42618578aa7318bc91040c5887a0312a12c86d118503160628ec9284a550c247848b091a3b2c7608ec7115701a44555425818a3b2471395391d8a46c47638533091a0f94a125539818a3b2471391b11d8e123425395391d96188c8d88ec71b0e362c1f2887929423aa40b7954eaa7301746c38d8b11672abc8d744ab8b6e12aa138c17901d5031645980c528c209c2a90c125289305dca2453698e8205942b552718f221a1a138cf0504e201a4a9c8ef284e309c4247848b091a3c447798f0b115714140cd85ad085a1a14055427180760f9445585b10a66498443d888110f221f444a880110ae209447f936922de130c751827123d23c42138c125008a43bc75b820d00ea0024138815f02ee401c0a0856b1db2) (ReplayFast.packedGroup 6 0x417682e9686a5a704bc0db4cf989c647722e3c5c70c7d328e2d485ad0a9a5ada650c6f309e61b1c8114749a5a629223a3c1f52d591a9e3a386a70e9130e607d818b2c861c3a1e5c2ab06160bc21e3c3cb059a0f1a1adcc3906860d741ad8c1a987330e4607836119f130e61a58349182930de1ae834b19dd30d661a8ca1186e16546554c35994630d42c48c389947162c2c68ca2addb0cf41ab834f19f15a862618566ad3b01a4ac05693890a5a72225c0430896018c046568d8f425a4ab44c4892d41566e02496889a870bfc6a151f1886647c2857c213215d531e1f3959aa96310f4a6343c5a95e52c21c9c3930789486e1f3921a92cf12744b3566d8bba5a32641c315190547f605b91fc8dc70124b3642b98dc60ae2260c551098156160ce9584ab4705e4ad14e1184563842464c499119150ee0bb943aa3bf02548ef51b7855246da9bdc49926f54dbea86936ea3a7110c8e95231892a48c2396c4770e595bae317921128013216a0085ef190a219ab74c72908f95b9eb5391f2adcb130cb71c04d22b54b06058816325815b8640f828aadbf011c09284e921dd5596ab29260adbb013413192fea6671244026923926655b6e2c58ed6a6574cac0268491282221e288bc2590936061488b92090fca003405056d9814e4a0c8b14dd187be462a337c623093219ba6e7cdd11b9e43b2a03c001000a501ab6bd4ef11015b560979178ad1b070c2fa968c934b0e8418181ef02222692916c4a7245a46f2b69c4912a855b46224918e9557110c55556cf8bde096c86d56a3808e5a8ab66d1010fc63e1a907c49d241d3e1e2208f86ad9719f44fc54a5886a52928bcc04322f1156e2ea862307ca296c42b886d0ab6573ab64c49125b6000493756c78e721d0476e56c5807a400a896c01b22592d961fb8b64ad8704840bb81b4ad83064c0bf56bf944a4c8ab5ed3a521b25aee2f78623092a19bab5cc86126455ade33f83b70f1d5ad62668b20ad67582c13a56b187520ed40de56af876a09eab56c3b528d15aae3cd8d2a852b0a5418890e6ad533b7c02b8e82ad4f04bc22c808f052e07d4b53958904e55a9e1d483b520e55a964dd900cad47114cb514fd7830a44fc7eb9212ad4713a41b3565980da5962340c68104025962a7cc55329f15a863ac857aa53f059c94f569f84ba0a328f1c09523c55a762779608ad37005c0369167081553a603394e90151538631194e0a54b064c95256999512005c19941a5834a16aa2e4c1fd0b9217fa641c7c113bd0ae617c80cd0571305e2f28c62980b30146418c17181e0cf46084c17869e0d0c60b5697808a0b0c0f456959daa3a5c0b18eaaad271e645d35691abe22f42b46c6370b954abe28e92aea2ab0144245843f22a95a1e1f6848524cd582e80383b50149473602091cd0119543e2f2804903c9502602081e5061653f484e950e820b12f408280c0a0db0134a04481d90122074836543590022054b05886ca4bb4974a1a568588de11b41d683a70e6559ee2618a789fcb112c7f2566f8456190436286b7055a0aac1eb968d049205ec3b38386acc322d40029005251d525e034900e9a27344c11290da9acb05e40928d64a76b200409e5125855a0ac40c7816b02a93fc64768d9e927717aca65422b845624ec6cb4d6589ca03b2115cdbb1aca08aa7f3c54f055a0ac4b434d65855659bc1258d5f087e00ec3468dc328a617340f182072716527c6b94d5b8eca563a115c22b1b76356c17082d5044235946f5c2af055601140f34d6585c20b5411082af055601148284d5b845636ec21e8d5b1bd6370c6af8d8724be08346cf938b1aca35ca6f5cd5b087a357c6c38d7b041a4e249c58d9f1ae601a480382531bd608fcb3d8ff12d0a36bc6c085690b6e1a246e44fdf849e3fc26f5c28b1042208c412881511fe220403a84a700163f7a6efc43f24ca220c8804d6585c24aaa6adc03b007a35924dac093055e0ac41f793b484570104115432382de5982152c6350912499a115c9b500de1b2417082a50d960b8c15682ab0456356c6e6809300ba52f48d8843d224a4a44490850f1bd6246c4ac892b0bfe379c6ef8323125e021449e84f9120217c417c8fe684570f941568d7301260174a5e91b1224a4a444908db512b2367c6c09007091a14f4103949704a621ec440886d104a08ac14549b5936a361c9de8d9e936b10f404b82df05c6449404a8451241606ac98289b4ad1f4564062568d855a0aac1eb8249070924ee49d8dbaad172e445c28347179d24ee024893b2d130b8416a966d2d12092c110493b809224eab1bcb8d17060cec5ce517184fa0a8a49dc6c905c217948b6918f2d1245c4040851d0bfe58dc49f893b0c0a24dab44c2af055617940f3568783260572b42c2ad0562063c0b681549fe30ab4155876502f60e326b5cff104b635ac14556838c4249eab32c0932cc95a0636e92e1a5c20ad26edc25b1bb559fe1278386acfb17fc3434ddb84b2376ab3dc2411b1d59e6024824f2cd959de01c9675841a4e225c0cb8117160d1c5d3567390f62352b38d20b1abd59be1258e1aacdb0abc15585e503d1386e10d8e1aacd712248e5566987ce4452b33c4431abd449615782b107de4492a47c54f291d599602e9636acc730841a38c16acc31524a4d52b7801a4adaa7cc0b7065a53e2b2fc70b0a51597605f90ecacb7))))) (q (q (q (ReplayFast.packedGroup 6 0x47ee75e82431db1477e5958b2d0f322ca286ac28116253f0e182930c9f5739b47bd8fa528c23f0a588cc7307562fcc58884771f552c4663983ab17e62c442368fab836605627d3ced9187309047644c3196c62db43088b68980f2f5c5f08611176d2c460d98b10964715242ba4b1198e60eac61387d316462c94588858d16592c8e5918bf318e60eac0ac815500460c349ff82cb0dea1bac35993f9017e154c17482ab261227949438c2701c23b5c6039423187230c41288fa70d1217f27d3d31516522c9459587a51f5523ce47993d29873073c33397211629301e18682cb0dd64fe42924b2397e631cc1d5830d27fe0b2c37a86eb0d9e279409a8c270fa614646038667039e0eac1c88bef16522c945918b1116562c4c3d283051871301e5f98c73075614640ac830d27fe0b2c375854913ca309c3e980e127f20eac1e88b21164a2cac1288c069e3b11c423c85769ab3070c36644a98b6212a2613c15f18e60eac17487d317e64fe418682ab07a2049416589e5244e1bd45a08c6702b2221c943846d184e12bc28c89771e05309e7818f091dc63be44bb85b50a324c425e3c25117b23b525a0c15f184e5c8a59bc46d0b5525de4bb8bc71682162459b4d559dba3b5c2da8ed2978f162c2c68bc698e70c34639958c98df029413941ff875207fcac640d7861a035c6374d3b8d6a0b2a603c5ad17de301c2af90d49a3f01b4aa04c6782be489c6064c31a3220552612c1c103c930660928c0d98325a525ffc7c10ff12fd658a8b1b06962caa5eccbd917320d245b74bd986c20d345af4b938b2a4d324bbcbd1177e165459c471f8e3e0d9476c471f8e7a1cec7d340e181c20f843fc44018af225dc3608547080215da070d48501c10f3e32b85e881c32fcc14c829f1aaa0a845fa93f9079e038406e81e503821f4c5ec8bc917261e7c38f8bff17f2303461283050c1a1b543878c2d11b6409c47a866907452ffe14f83e11dba0d245b447d38e0a0eb4ac643cf853e0a848c88bf31aaa2fd418682cb13ca1ac40d88bff18c20f3c0d983e102aa489c5938c310fa6319c33d878e8fa73b743e98ea698cf1e7c3d28d589863319c30b8d3a97ff0c3416586b30d621abc4f2829f054246448358bf3053235545fa82ab18620f3c0d983e1023e14640aa9227038240c40f28049164e2ffc22d8d1f0bf21e3a68fc5ad23be3c7468f8c34a3bf3b745ec879917ad30c618682cb0d5e0a7c9f681c1186143563d28fc69aab0a645f98b97053e2db41128b7a97eb0c345fa8213079e0f2c639c6af18e304941654c539dce09147674bf5853e2fd46398c7098331f4c74981651d3d1f4e0b087d297eb0f3c2e6830d17ea1ac4b27904697eb146460c84ad053206c45f981b308da05641f083cf0b9a41ac0d981b117e60c34092812f0596279491386af2b1a070481881e500922fd260cc1b307c206c41e785cd17e64fe41869307053e0a64835919102aa049416589e5244e1abc35886b32b1a070481893ed18e631c428c8bf517ff1a4c22685fa97eb116c2fc878f0b5a30643098bf51dba3b4c76b8c750b6a2fde3cc8c6c97eb314c5fb8bff06962fd2629c5ad1e3a30d41b0834918a530665f08c07172e2f345f1834d0f363b72603c5ad17de301c60c834b1dad31ce30a861116a931c65da8613169531863078c6098df0b2c35a80c098630f3cac6460f8c1e181c30a861118e5183e618860b0c1e31c2618cc6f0c2e35525fecc310c122ff268fc3610692347a615c1fd040647ea614c7411b21309e2b2856317752fce0d881b32e4e0e9c5f990d520552fce23991de97e30e9c1984bef97de2fc4613859518552fc62c6858b18512fbe5f88bef0b122fcab95c06701495ca6033826501555c9e18683a705961ac41985725ae462c942af8b20ae472cac5de8561179d5ad67828ea31dce059cb5a57219d8e091c78554238a32403c28751fb81c2508a0f9c1f703e50e7e38e839f1a8e23dc12191faae3f10dc46a8f1b26455c7652c85a6ae3704bc22b808ea403480457750c180c604bc86057198cfe09d2b8bc63d08f95c5639c8f90a3bf11b48ef57138eb2568aae2c4352b894ad67ee8833013614c495a52dd80ae10dc96e9402ae23015c21980f28953124491484a8ae1f205488a825b002608dab86c26327315c2e2488855202e3f74430887d2e13484c991858b094936466c88eceae0f20d491a8833117a2154324855f07f1364676997071b2236342ea8ed109160f9c32084a725b621ec43c8001007600f442b8fdd10c238a474b83f90832106cb47821b098617b4740909524263b54314911501f614dc95884c4ae0f10dc21e8f80ae0b021418b8297044107ce0f98034ae071ca43c6546987ca47a295dc1f504f53fee0498ffa91fb058cb62421f8eb215e210bc12f221e087c10b92bb033a065ca3489c511f94aee887812f2ac606f485083cf01124aec47e524b88de492ab80c2632d795bfe36386c10aa9477e8158331016e154c8ef56fd8a66126c026911aadf70134a0fc03b283d5b3e31796ceadf3207445f56f7a426220c93e54218e9e19543af9420ac131394b0456f5832e5bce0ce94fcade318d48cd56ef831e390a8ccd19910f55ade90d887aad5b1fe4297568782f204946b295a3206a06dc1bb83092c870eac1f152dd9e364b72af2c54f2bc9228689f88a12899) (ReplayFast.packedGroup 6 0x2e4459c8bbf0df60c143cc88e905520e7438e80fb17a229243e981ed107912e63d28b97178621046398b3c864f2c840e6c839165504de041812503ae01f41ed81b101c62ffc1ba836906ee0ce428f880d026e2ca430b8b12826f04dc5c88b9717322e3c59988ef0ac6162c4788f5d250e3f1a09bc137165e185c59e4137826e0e740e68327272107365a686171785038e0978bff01061bd403e837506d20ddc19c830d0af2038c0e681df0a3e14541eb81b1079a0f6ca6784b9131a2d046288c70931b533c2bc84e105562634ae88c3b238e2d94406cb8d175a2ebc59a880d163d31ce1ce8326931b533c2a190451ea2263415591810d4931c62bd847123b52c864c78b2116262cac9888b2916364fec9ee8fc298cf090c75f4c559e16090c7634b17962e435458a4c5187e20fb4235857b09e5313e399901098771c144c64c33976e2f742098bc496b31e645ac4c31875a1e42615c05728b5294e39990ec8c8f1cac7fc44079d5a3b8c0b18e988107101c290807d07ae101c041807d06e60dd41b483770672294c28f851503620f6c323483b9d9a1ce4764432781f6162c19346478c8e30ac5e78b99167e2f14406c58b026e0e7407d83278316203c406888d107613ec35583269857158c5e493c1175d191e5938b1516562ca459286470f4a3c4a528c04114a1294e03e837314a60ef40878ec518562da45b68c33040e0a4441188ff0c2230c403c80851c6130ce1b98c2f96da30b65b48613168530ae529808304863c125f9c7a516cd2d96a588e58880f01f41ba8377131e101a598c1631d51101e03e83d71856294c20382431d89101e03e81b117e6294c1b9837506d22d94771840d080e006c2368b5f162a2cc40ad81371d652d965b18b6516d130ae529808300fa0dd41bb8c27931e3c125ffc07d07b61fe25fec4912a092fce03e83d700fa0ddc1ba898f17e6294c041812f17fa114c2268e311e0a3bbc85e8ee297fb01f4041955697e7294c041807d021e0f6c097812517e61a925fdc49124592fce217837506ee114c226898f1efa395479d8f671ee200e47e7805120f52f1e3d2879b196d2d0623c847300692c4662a8225189d29ce2a485450181294e041807d06ea0ddc2bc851f07b60f5c82286a494a30854612498daac6263225cc105018212e42924999808241ac045408381061f4c03e837706e652041ba836903620f341ed8159059a56344c6c7030e1225dc6f18e1712fb23a4420408380fa0f5c04146db85da42b2041c08300fa0ddc1b9837506d22ffc09786db058657fca4081b107b605644be898d131f2d04b92498d9c9e3d747a5820d16ae2d543d28b4e92fb210447488f1266d1b6e03e837706e62ffc1ba82e501060da437b80e30382543c8c8851f0a2a06c41ed86db02aa11b424485a909e61b0c3c889771d6a21044748f0e91e33c240b18ea691d323a44778137164a1e9459548ef97321e945c848e996721e9459f484196522e5c09b8b3c90732c943d28b2888f711c423d86668e9311ac23a8666881f121c20742cd966e51fc2d5408383aa01f41bb837301061bdc071851f231e1b6c24481f3097213ca041c215010503865da93131761020e03e837706e60b940fa81f701c2020c1ba95ff054207e408781b107b60b348b68519085a116c34584830cce11ec23a84770c7229cc63289771ef63ca47368fa52d9a3f12166c07d06ee0dcc1ed87f903620dd41b482c30a4a0b3436dc667095e18d49ba42cd88da07cc0ac810481c306c4055408380fa0ddc5a0837706ea5c9203ed3f917e603840d881b301064c5409281d7039e0b34b928bf301c201f40d881b301064c5409281d7039e075416693f90af21b6c06b8839108207cc20786670e9107ce238846b03e5210623d847503e520e64be897f03e51d268fd8ec5048e5ad236dcbf301c20c3403e82e5036206cc0419315024a075c10a81cf059a0b2c35a93f90af207e40fb83e305da0aac0ac9287110e11b423b94230cce10b43dc898f1f550b369fc857918ce2d040ac9481178d020e98a830d131a2fcc3a482cd17322fcc5cb808317e61b6c5a3477d8e3616341d2877c8db72fcc5c88bf301c20c3403e82e507c606c42b28b330f2e3f0c47188a90b76163418680e100fa0b941f18bf30f722e6a166c749061a038403e82e501060f8c3cb81b11082159436d834d0e3a266447788e911be20e419382cd03622cf2193c39d064d0b367e1930d059a292409b8b2e90832d5c092830d05961bd45eb861317c11d269fc8bbd03664fe42bc8bbb01060c34070807d05ca0f8c3cb81b303622fcc9fc85630e9230ec68d839d026e0d3438e8a491e9e21049ff88f105961b3c4cc47498106158c18680e100fa0b941f1879703622fcc9fc86d10e920c14309860d14a226649fb88ee94a34fe41868a5314a2345c68c86f518560b2a4cdc58d074a4f924ccc34d27f51d266198c51073a04dc1a6871d0e924fea4c7cbef0b020c3428781251a75020e1868083131b1bac6384083a90a06cc99c407d855631cc174807d156a1fe203ecc271622035c0d980e117f64084041807d010a075c0e3898d131e18444ce899b0069263e4cc8937006926364c6898f00692fee0d98c27290a4ce25fccbf917fa30ba5fccc2d17f218145fd4c2d8c1a184c6165315824a2792988cb210daa2ca2913c05d0155)) (q (ReplayFast.packedGroup 6 0x377259cc73b04c630cc6ea46e184f6188c040829d053e0a4c38e8b35060a1afc9ca86c50d361a6435b82ab0082092458f96390ed2173423f84550812192c45a900511365aec7048df10e7608e459c86e08e3b1c746d34b398676330a59ac71d1b4e422404086991b7609ec599c6231abe424c6cb4a499ada1a646b7471d8e3a29241158d9724e6357a524c71d04f608ac040966709721734adb88bd2bcd12e602484b9053a52ea38ec081101a09ec11586230c821c740404a1f80ae500a13dc3051b85020616f830501020b8459982df060a02041708a1f05aa2924170822104f52cce00b8275200d09ee13d950c9563316463a879d0f4e1ea46a84a4981020c1417092ab14922ac404082df060a0b8413a91f31abe370c6cf8daf165f12541f385392dd52ac6182808105be0b8413a80a905c20b7c16a82e3031e58b2524c08105be0c141708275200e005c8f982d5055e0aac34f822125f63c7a50fc27523e526d6226949691df111ca4b40818102361a413c609259d09ee32d95f881030b8416f830504f6292436286b705aa0b8c6ed89b50102386434a878f13be287470f4081936a0c145248081104e23bc9ca8ddb05c20b7c13d8d9f0d6e0b542f78c4918fe36ec34a865b13be33843098ce8936b0c145248081104e23bc9ca8ddb1b86190436486b7143e26d42f48b1e936b188c4da4a1f916a226cb5d8d9e943b2de45bd879f16f923be1828d731abe08340268b331b85209e18286be8deb145420446e18d8a1adc15682ab197633141a38345199e57bc605408194920b54170822108b20204170830505be09ec3708ddb1bde098c6e646e1860a1afc52486b70dea1a7c370882718f6335c66a81d3143d209e41388ef0c1632040e98ce291df31fc0e98ce0904f181c3088ce88dc30ce415682ab0f821eec3da838703a623bc4138607198233346768ceb19be0bd437092e0904f332c6728cdd19ce209c65f48ef997a331c66d8cd919a2209e17a96808deb1a544f388ee8103292418286bf05aa0b84110939505be09ec35b88270d2a305c4f380810dea376c477c8ef143a31ec66b865b143f18146694a1d8c0e182c640865b19c523be66a8c7f19d2196c3088ce08deb0b8416f827b1bde37346f28de70866509a040c2d505be2924413869507c61adc4f386c5060a1e3c17086bf04424e54020820704f6020437a8def1d9a37346f389530bde098c47746f585aa0b7c1f186c50f1e0b8413d8ddb143a1bd470f8df50782420237ac5ef1c1237544a9849d0de9287650e88ef943e2ac2413ca4905aa0b841108459060a292435f82d505c208849ca82df04f6209c0e988ef1bde37346f385ef04c631fa477c1d3060a376c5ad4827860a292410382d505c2088435f939518c6209c6f78de51bda47c46f3482798c62cd44778b2f2b5247c445f8dd5104e4c8259acc6305c20b7c16a82e31c3237fc70385d508662ec2599c25d093a4eba477cdd311de37da597cdd911de3812524ca491b4d2c8621f938a963f0104a864a49860a292252ec2ab056250da524c22b0c821a82477c057092e09749d748419fd6297446c46f5922e4ebc0258ab0860b0c1442086f511de369c6b9822b092209649318d9f245201bc98f8d972ce2428c6da93771b5d23be37a8841060a369c6af8d730df7096496546f59b0e1bd442088ef1c220c143488dc91b4e357c6b98443092218a437d84a68deb210447783051b0e1a447088da71ae6124431486f4936b192c2e68c6290832104347868b1492081c4da4a499b7638ec6e482d50d6e277c36282b10ece36bc39c894316ae25145b781d31f9a020460349b580824224a8048418d161a4c18289b51b760b5417082211082357c6b9820d04b23faca69828a908317342ea884089730124a864305860a12e44dac6931b0d12e618288ef09720c146d38d870d921b1417082df0d2209b491990cb209e1e440c785ff0d0e18846af8d9f1b6a36041f394f7012126361f394f711a923be320868d045637a2182c3050c821a2c41cc22b1b4d0c166dd8839060a1b2435b88ef0b9a17a402489b51b4e357c6cf862926d525f67f58f5711a923be16a82e104fe08840628841aa1a01246cb483984fe0b8416a8839108223bc110950091df1b241708841136a17fc41c86b70bd20b5434789df0126017455888e9927a24e430289409083010400b82d505c209fc11086b70d9220e42f4868f13be401c33e883d041a357a41ecb5516a618145a8483980921b2417089b50bfe0b5413f966504421adc34789df2cca357c1068b5516a6182ca07480d84365c6a37ac6f50e3b1b2435b8d970bd210f451d803d1af6086c6f546f58c5237247f28d9f086e1bd425186fb90f659bc52d94df1b1d1bd62db90a31b5d12e68ac84b88b4314e490a44b9ad1e59946f2439d8a7a48d2193cb8706762e62182d68f2cca365a154c5a5077204243c886c30a1d07b61d080f50fa104de21f8bfa81c716847a84083979a2f3c3cc8bd080fb01f40d880e317fe020c09b87090a2a0f6c1ba836906ee07b44be837706e60da41ba83d707b607b4154898f05563b14759815502b202fc2a9824326fa309a154cb6f17e62db20f6c98f1e1104de04181d700fa0f6c0d880e317fe0dd41b48377067204dc4c783271e1207b45e78be1178a2e6459f88e918e507b625c8bcd169e) (q (ReplayFast.packedGroup 6 0x53f263dc10908b20204097808f0fd242244f3852f096a338cb79850e98e731ec6394ce3954a430c2794cdfa6a60b9416f82e905ce06f457783ad149e337c35a84b52c1d337e2d5850e949f149c527852c938b0e9c1d890728fd31c244e2413f99be04bc22c96e72c323abc7428ce31d8209640c0819d07563bc40df849b0a7a04fc40287e90142012c859413f82be04f409f80b106423a6c0bb8ed099c7368c6cf8fe9197d337e22c812f011e368c6cf8cdf031a33860c894fc99bf11649a9812f011e44b46d18d9f037a40340ae83a7197d33769ed937699af1d6c161824f270103fe0fa80fe99a7093cb1d4ccf8a8e47442be4ccd833606e2665c2c32b963132663c7510ec245b42f284df1ab23132661cbcf19832f343d38b9e997f42748594cbd814e32da65dcfdd0c4620cc0068ff6996f458c08f944a996b1dd424c8cb38bde5894a004763a97e1d8c26a93b689b7136c82694cc99631c243838424995f56d4ac74ca59aa2354c3d38d2c99030c5c18c852c98f731ec64a8799192531ee3d0879d196931ce65c8c970f4e32da638d595209a122426e91890af93166184831103cd31361279696989710ccab34c498ea21d848084c43a2fe215242dc5330e7246e23f9c6f1059503560588539099a45bc42a885b1fb21fcc7fe80d482030404a114c4190f621e44368fdd0b0e026a61dc39524e930ceaaa818f004602aa613cd2519320cf46884c17acda464c3664a3b887a28ea605c5332bc1301e000923897ff0f94b834ab98e722ae4b8a4bf38b6214cc8f54bc5898650525e1c43725a12efe8c1818f02d643e25d6d213110623525ccd2bf262d2e4e106938c971f4c5c0c2853d01624ed43f24b7d8a9611f25bdc0690bd657aa5adc20d24552d4e12c8a4296a3125c9d84b4d80da17e48074b41a0b2128a462c5ef04b6231259ec4912452129a59cc5cd12f92c7e02692cf0fc63fda588c53322621ce42d99245117529263148245211915be2b785730fe1289621f926c92db431c5129400911f145421640bb8176586a36ad4311f9d081636a8b93040a1c3a3fdc7ab0ff521ae18a89de909f0eb47a847fb8602213c98643b5876a44f227fc58927ce223c27f40ff876a03fa27ec6dd06a60ad20f8c2b912da07c2258c54d0b4d11163fa87fb207221ac27e844509620fd4279411981ee046247dc595074a2e4c9f2888f911e23ea477c6eb27a1209e0a3832e8217042c977437186e241f20fbc1f71f991f9e22192648dc3123ca1e46cb9e36105a364c491091e3a3a362c43526c1180e317849510ed12e60d581b6860b188c24e887685c717acabc42af9fba4c5a13dc46d081502061578dbb04f602041218d86855f02041718241055e363a171c27b1b0d0abe16f827b05c20a5c34582750d7e370cb3c8d97055e4e548f98d9f1ae612542f7805728b64364a6542af852e1a2c6e1825b0d2a372416a86b713be0b7c362878f04f6020411f82e104ea0ab415582211abe078c10686571622312c3cc8c4c852f190441c427b84f61a646dd82af04f62d04040823f0d321a6c14b42af84f61a64040823f055a0aac15782a1070e0b8a157c6c90d6e0abc15581e103c601242f4429787ae2ce213dc2970d1a1afc13d42979c22369c14b86912cde0204171c2451b1d0a5e34e82e3052e370a171c081047e386c6af42979c22020411f86c90d6e0abc1558da7091e0a5c2f481e9006e4b6c6cb429787c2110c2478623010208fc17082df05aa0b8c15682ab009212e4afc85cd040e09146c792fb070e0e14b0e8daf0e6a057c0b68d7b0c9258b401c88b521c614e49c58181282e3fc46b9427b810208fc70d82ad0c821a34acd822b149237ec709862f088209ec70183051bae127413190c7052e47ba182c3ef010208fc70d959b0c8208ac5248dfb00760f943468e130c5e1b2417082ab012601a48ff949f1c1e1734329865909320ff49e4847c852f00ec22090c70fca1f9c42b88ff104e0ff213dc62f082217bc22d8d1281032c7c13d8e1101021b2c182860304563b4c12682ad0556527c32b9375070d09ee58f86cb01020c1436486c50d6e0b7c16a86990d361afc70e878f13be09ec59e904f11de0a5c14985e9169a1b843028c4084f7020416a86b70d36277c16f86c5060a1e3c3018b1f0d323b6470e86bf04f617bc1248b4d996632c43cf8ca48c07020458f822b0d964564524827b169a2cf430186990d36387421d85ef0c5e321486d8e1504a651d2301cb4d167a0c1417086c90c06020458f822b0d964564524827b1c22566c1258f9308b63f825a6c339163e1b2c04980810d8a1adc15682ab07de413c14c8293190e30145a08e110d2e195432e902d0ed52d0636286b70d321a6c3b44b3d963e08ac0408e030d32381259cc6c50d6e0ab41558387070a05ec3b34b3383363cd258fc0810d96456413d8b33060a1b2c59c808122b209ec6af8b1f1b3d2ce635f8b358892525a58fc6232802218c52d905f09711c761f384952dd51b866578c430c1232c2365c081166a386c38e8b35060a020435f939505aa1adc34d89df05be1b143c7869904f60a4c14f86cb1bb2387470285ef04c6333467687a119d11b2e370827b01020a7438e8b35060a1afc9ca86b70d361a64362804104922c7cb1c876908fe115404784090a2a2cf459c86c50d96098c6e74b3d84c6) (ReplayFast.packedGroup 6 0x2a5e1f783f30d1a17ec6858a9715360a7c32f8a7f15f61ea456b4a9b87de0fcc34685fb152e2bac34c83ed0e9234ec4ec8af70c222a6c10d845a9a7700cc00f81e4952f11d42358a971a67092c3334a978d32197c54b4d318a46021a54bc3ed0066007c1f793ed03ca116c5b289d9152e181454e4d2d8066007c67e4d25a786078235bc2d50d6e277a68ecd0b07da3474692868d1c0134961f683ef1bf21c1438187070bde2bdc57f87a107ae29fa4fdcd2515f503ce1f683ef1dbe3ba40798e82939727fc4fd860d139503ceb5480f29a3b093423a846b01023124333868d0d3200cc00f8d1b25123472694c3ed07de3b7c21b8ee093a7274c3d389dc9a4b2bdc3d38a7e9a3b0fbc1f985fb1a3a2bec580860d13c134761f783f30bf6342c68e83d7150634863d48ada9a3b342c3d383d714fe18344e94d1b9a160fb41f7821b27860a8422d8b6514d22a743d38aa284770c8411d4d178c1a2502689c4730b5534464c189d295b31c1c17482ed0e0a2b62685cd0b07da34447d18d17296a344c766801f004e455a688cd131d9a342c00f802722ae344268cc4cd25ad345e68583ed07de345c7358f9d0872397268bc01f004e453a68ac3ed07de3452689cd0b07da0fbc6898d1596ca52d2689cd0b1e02342c1f7802704fe02043518aaf1b963bdc8d793bd1d2134461f683ef1cd652d2687c20d163d342e08383ef1a16343c76686990d263bdc71c8f15229a3c4a687c1071a1634441f78d0f1dee38e4acc8f149a2300ec71c4d0f9a16041c34583ef1dee38e485e8f1281ab058406a4d0b87da3baa684c12529a1035601e80d483b7024c2a697168397072c0ed8034822f03dc18381170e1d341e7588e9d02c63be260dd66306760d4c60d4d03890a138499a4d01812a1524b354a2d808a0b0c1278177145933f69e1928898e30494272817918e133ee01d843f27c133dea008ef099eb1234a494cf3a53a43a2678c54b26f933be2a6937c99db27f48e14ceb893614cc88d4ce980721334220929499cf125486e40ff862e03fa168c58911ea40e49f282d125c92cc65988ec499cb15cc8a34ce38e4e1dba670c6e70bd106962a781a499070eac1d480a8872f03d41cb87d0914b1b443d2870e906f0e9c1f1435f85f2032436e835f11491ef63de886a8d4f0bdc41b42b58d4e4b5415a4371828e0ec41b8429b86220a6c1f1483f8dce320a405c4e10af105a69f58169101620fa66fd1c708593316374886a997f5ba46324c7f805200640744c39a3aa02aa5fcc0cf019625525f5c0f5106d2fa66068bf894b30c241b983e2938b1c1c10082f0932b115c74144ff890e1022222c5c90bfe0fcc01a417382e6585209fd10104ba12748f74107825e11643f4808f020e403404090b519be32fa083c99509fe111422c812f011e14b4527869b020e4d4cb8e87c1037e057c227868f20021a543dd85270dd229640c080811faa00743f496e729fa27140c8873317d2172c36684d509b233a461c813f17d6344461c413f932a113c09f4c399d5a3b9475f8d191d052fae8f884331e6e545c7a64be988b204bc040808f132a14b4527869b020e1fa4a7e89c509fe11143e086950f76075c0e9838714a6321c4ca84ff088a1164097808f149e1a3c227813f1db647c47674a53848a47ea27fc459025e023c527852d0f762964640852701023f549a987e918c645e426b909d138a294a222c459025e023c4ca852d149e1a6c083844f0d1e400434a87c10f7602047ea801d0fd213fc76c844518fe172c4e281d303ae30e464341078082041a27fc459025e023c4ca8a4f0d2a113c29687c1037e057c0bd816d02ee339c779444588b204bc0478995089e293c34790010d2a14b43e087bb0a4e1ba452c8c8101023f549a987e92d4e127c0378ed918fe27140ce87330d9a454426a84d90bd20b2c27f8b8717d20cec17a8d1d1a4234545f58119082603dc2224be99a6234a43038d3289ff331427f83411a0233f43038d0289ff33cc6788cef19ea2fa467d8cf7082603dc27f4cc5868e0d4c6878d091a163314683866b0b123f2263fd4fd011d265622c8081025e023c3f489950d6a31fa600c347180131fe084804129fa43040ce850e98f7010c1b3499588b24d4c63d8ce30a261eec6138d1319ca1f0434d86950d1e0424097808f2d4e5b9c4ca8c7f08fe3b247468f111dce097485a90011de610cc2f78cd498ff344c22c8c7b0d2a0424347869b19c6144c3dd87c119ca4d4c61389951db204bc04796a72dce4d8c8008c3904a23bcc7648e8d1e2209642f78c7e984f12042ba4995825e06fc0af818108b2023c89696e719c200fca2396a3132a03bc0d5813f03ae073c4e28ceb23f6314c2ea8433184d33ae1f38ced19d63b9477184931a2d338609781bf08b2020404787e919c205fa68cc53d222d345e29c846924123af412c8f189a2733940978c7b08b2338c3e081bf02be144c34d86950d1e0604b73816d02ee05ec02090c106ce33a409f8ce719da34447728ee31d063afc29c91169a2347c42ea8f07225e3a92676cead23e23ae2675c4330baa3262674c12f037e057c09f8ce919cf3c147738eb719ce3a8a674cc6704863b147548e9519cf10ccb624ce5825e31ec22c810901024d4c04787e919c9338e22c8c7b021202049a9812f011e1fa429784b52112338c2878ce5a78a)))) (q (q (ReplayFast.packedGroup 6 0x3265fc8a3501922582016cd0b06e6033c01680f38c2e2a2c543879b14ed00b61b285c10e0603cc0af847307e60fb41f880310dca00b40409011276e1c9c0ad83899d323b3c0b08eac805b1704372836501e6057c016847508d60fb43b887672082101a1b2c8290b8203cc0af801f00620a72067c5c10ff21704079815f003e00c4067829da7e603c2067c37306ca033c5188a870b8203cc0af802d1a160fcc1f683f113421c7c1c4903f0dd229b42b2829c86cb170437286b713ed033e2e080f302be00b4239846b07da007c0188829112e14842be80f106ca03cc0af801f105200c42e088970a4203c423584730afa0fb45238ab7019e3cfc2b08ae0912f225c079815f1052007c01880e9134200b41f6836586ca3b9a4d0c47308d615ea1b2c0f306b20fb45118364912f03cc0af8829003e00c4074837308d60fb44ba8a4701920d4479e838912be50b483089e090531fe42e0c9410b82225c4ff89b713420aac37889f68b830dcc6858a830b820dcc5418897010227dc3768a7b0c26181441449b781e6057c00f8031140a26da44bcd0b06e6277444b45c18b822a1a502c3731a1628144924a558c5244348254a0585561bc44fb89dc936f03c427289b693971c143908081202126de079815f003e00c407886ef06e600b468587670e4227744e58a769343342c1f983ed07e21e844d086ef09e627743828721010227f24d0c0f3005a26dc3b88a051342288e079815f08e600c44f0815b285a257a502c3ed1d3127861f68406936f03cc0af847308d615da4d0cabb019e292a14ec0cf1e7d03ce4d089b7005a342c1f983ed053a17a437680f2853b2784019801f03d2079c482802d140a0e0c14e8250940b26844ffc9b701e6342a4f0c9e1134300b4019801f134257744fdc3f307da33824d0c9a108e611ac86289e70dd215d24f1c033003e34940f449e1936e24140168d0b12821e9c4a28d0b07021bc452a89dd93ba2b9c3d08ada93bb1eac3d18b0493971e7c54549b786e624924d0c9a11a1600b41f68ee70e723b8a4d0c905005a0fb4019801f128a1dc41c08383136e07a24cec4730dd231423eacc671dcd1b9e1d4827283e303d40f84373805a342c23983ed00621f543738ee707ae1a944e589dd06e60dac1bd815b08e657441f6801f006226744e78406933b26844ce87a5132d277601687d507ae0fb47738c671221272e1eb83ed06f20df463389ff140a1e944fa46e7862a1c5c3ea86e706f20fb443586e908d611cc2be803106d6056c00f87f901e2101c48246e790d61b9c3fc8033003e07a23eac3ed0faa0a7c0168c5312211f5601689dd21ce0c543ea83f307de274c2ff83ed04a2314c4e549dd87e60fbc4e985ff005a1a7c3ea84750d0e1edc4edcd17127922b660689048fab0fcc1f789830faa0a8434f474993c22a8c30a8af08c2f185c58487a315c1185e3d4879d15cd03ce0798b010f562b82303c3b9206d17063d28a7681e71e9c690402d8b82181c30b865f0cae00b41f98033003e0fbc57b898303c900b630b86570cbe02042e080f308ea11ac1f98033003e00b43a48613115a1c143908f61189226ac0f448ad8102342c45687a10f3e20a456b83f307de1c1c2ff8c4913a70b6480948ad87e60fbc57f898313c520a61f983ef1a2229fa3a4c6570102342c1f983ef15d61c1c2fd85ff0cf6312416c82e515ea0f8c3d08a7a8c2f181c2e08d0b07e60fb41f78749040e20a42fd867b0d16274c30b88ad152d185e30a861715d9274e1f783f301e617043038749105217ec345867d040e0fb432d89db144627fc1408f631eca10dc4e98a9c93b70fbc1f985c10c0e1d2441485fb0d1619ec1038d0b0c2e2a5c4e9c3ed07de22b622d801f004e2562414cd0b15ee34ec57d47498c0e1704685893d07e60fbc2fd83f307de260c33d89dd13c21e644f1460787e600cc00f83ef0ff2181c4c1882903cd181e49e85c19a1600cc00f80811536276c2e0874903d227643788607115a274c30287a115ea27de38287212021274e54d89db0b821d244ec8940915b2a0c3028a7a8c0f2a6c2e089db0e9227644fb8033003e07a42f580f306ee1f544fd8d508b832a6c685865f1a3a170432f85d99a1600cc00f8027006225143d4882e89fb0bd427e45c18bd6276c12780f313a61a8c3ea81cf15362a0c53d86070b8217623eac295137a4eaa2ecc0f30c8211d44f386cf0dd2176445687d514d21edc14a868694d328c45348a6d0572148c4ad49d3849e276c54d80f31a161a2c4e98d510782356468d81072029356622c9015124934763028ad30f4a2bc24fbc9ff0c0a27da68dca7b0c0e29a24edca9b0066007c4ed86090c1a577457649db8066007c4ed86052bba277254dc65b1a362a6c68b4d1b8bc635649e186570cb617ac1f983f11a364eac81f8911122e08944904d1b9a1619fc4a48aa7928a1e644a04a97953a2a8c3cc8aa693f709044e9c3ed07de3db42f78f6281e71a6454b86571a3627ec54b86570cb60fbc1f9868d0bf634746858a9b01e6274c4e58d510c1a35b24e9c9d313c135b658083571505345e68b890c9ab30fb41f78edf1a5317bc77440f38d32009c14c90071a5203ca6a8c3ed07de3e042f78f8493f72a5c32b865b07de0fcc34685fb1aa2342c9e182a113f5354657d8d0b15362bdc69dc7a515ad2a6e019801f2511) (q (ReplayFast.packedGroup 6 0x13f451e41d3805a1e5c23980310f720f6c0d881b302ae30344d1899112f623ec4c940c988d60a74257802d0d1e1a5424f83f307de260c4cb8473004e032418887c10f720f441ed856305f202942d592bb08ea074c76b83a3159e2afc2c689b883a7265c14e846b095e03241888473005a1ee417c85ab08ea1a3c1e88027014a4aec19886950f82158c24f83f307de260c040830705a215f40e989f085a3158c0168311093e1e5c1d182d0860f0d2c62a8957060e295a23ac3f107de16ea17cc997019200b41ed83310abe1ee423a84730e661f04235829d0d1e1a541f983ef1306020400f83f1006206bc2bd82f915aa1b348d988ac85f300b41ed81af0ac60f4424f860b04a20be483391fb1dae27c4183894e8c170fc41f781090a1d157e239803102ba06bc0ad4331805a03241ed83d10662265c14e802d01920c442af87b90f8211ac257869507e60fbc4c183ed07e21ac42f4860b0cd616ec2be466b88e6064c2d5460b805a03241e883db205516ee28782eb140115f65628ac70c0a2b022afc02d053a1a5406487c10ac60f44347899720ce157a2b1c3f307da1b3c36886d90bd22bb22afc02d053a03243dc83f307de260c24f87c10abe0e8e18389790b1225a2183c57d005a1e5c18388db11c623d4454856315ae2b9c50d871b0745158e01687970b12162c2df89c70ac606bc4d1457d960a162456d455f804e401c01680c90f721f04188829d093e1e5c1f983ef130602044cb82d192820b444b789790ef225a2168c0f705a20c1e183870e85a3236c47188f5207222a427d85bd0d562b5c57383a314350326016829d0d1e127c1f98081132e0fc401381bd05a21f0c38283b90192160491f877f03264aec36686cf066e00b43cb85bb0c16250438788e3115216f449a40c9932e0a7424f802d0d1e0b443e181bd019224bc34a83f307da45a492d86b10e3217a42af85bb0c1615f436886d915d9182e18382ff150515f62dd802d0f2e15f438789408afb03dc0de80c9005a1e5c4cb83ed07e2237447188c1208622a408a80c30a5213cc2ab857d0b7e1d141288a7706ae27d22ddc95b12e2255c4a883411875157e0fa897485a30a740168081132e11d423983f307e21c0c3da82d10e661c42168c1bd037e0ec40a38337063211ac257847308b2145c11085a705d6157a14ec02d0f2e00cc00f8027006224443b98747053a1f0c28e8517105e24b4497858905a1157e01390470356104e0fa900685a3157c16888a30b750a7648883f307de260c040877308ea0fb400f802707de24f44958d150112182c20980ff0d0e245c335829d1f3610dc7d04413927a1dcc1f683f1004e0fbc4848d13020224bc20985951f2e10f47d7460b8e06182a3a3c02d07e60fbc4c187c1136e00b43e0831112221c6c3cb83f307de260c04083ed0066007c013803108b626bc037893d128220bc4808307114a236c47188f5208603f41d18909122e1d1c08c892e8ef300b43cb877911f2237c9a5860512aa075c4b547798e3600b43cb80fd129a0e8c4a889a10e8e19a44b285890ef10e8e33583a2922300b44d68910935f0fb41f7808508b524464d78949005a1ed44df8941124a245c61d835706a624440e7891a936f24f4495860b8c1625024d7c997004e401c0fa8975129126b63dc8948934307d4b5740c981920fc41f7810929ce143a4cbc997128a00b44cec69b043634524cbc945005a26744a089970d3634524cbc01f004e265a4cec945005a266e38583f307de1a442fd89da932f34c40454989935e0d1c4d643738a8a0dca4c2c47724a125fe52e91a292eb0edcb8c42d18f360b424b0c24124fd252e0bd93d6912f0fc45be460387ce180a323c7050c8d20a621d96ce8faf0d5c61b40fd8f36266a06bc0fd01ad1ef60fa97048f671204250474980ce42ba396c6e50f79115622a8c7a8dfb0eb43d9402d8e6a00b235bc2ab281118b60b190028c2f01a49bc45d9824655c22e0c49922bd15867ec936c86e71b0cb25436588ae478a1afc46f0e590ae61919478856f1264316429d887a3ec2079c1251b25028e19180a2805b00b4064c5d9124900b615c802d08e60fc41f780c905ce0b7c1d683ab074e03cc1e68ae714c6271c2d586eb0a1e292c56783472db503261b982b9062a0f8c00f80310ac20de452c829d06f20ae44ce857d06720dcc1278365062a11ac1f98033003e0fbc0f3898313ce1a9434f86b1020e08840fa93ab186212bc2c085230a2e032451e899712d20d7c55f40c9856e158c0648e9e856f252c4c289911326033415b457d88e611ac4eb4561857215841ba89e28ac30ae41b985610ff20e322b0c2a713c50fde0cb93fc86e70ae4019801f06ca0a7c15081e485f30be44bf834d13d50be61b0834b13110ae668589410f4a00cc00f8027006220ba153c3a706120da41f1402d9a1600b455340f388ea11cc17483a7189d00b601680f30a4614744ba851715c21fe455b8acb148e162407b80cd05f21f5c45b40f386ca00b41b98aa2805b0d94685879b15a61c6c685879b0dfa00b436c80f30a4614744b485170ff22ab455f82a7147903ce685879b01e60ae46628aac8573342c3cd802d07ee2a52153c4b3054e174497382b881e71dcc0798d0a86e72bc4016842f07ee2adc37489e70e910d96696865b13f50d7e07b835e819f0fb41f886f709e5) (ReplayFast.packedGroup 6 0x1e0456e8b370a9a152c8e7408f88ae010c04748db80ae236a047c4e9025229ac047912d03ae03ba497c24f198e199a20ec18104a610720e5c9090aa9007e00f81ca83b7007c0ed492d803e333a495c01f197d07de00f81f6924b007c89d43b5803e0ed20fdc01f03f5042e00f810a9243007c7fd491b803e470235bc01f0d6d0a9600f82a4922f007c8ed4911803e52f2486c01f23391a0e00f86829213007c8e84905803e499a480c01f18c923d600f8ff491e7007c537447d803e11f201ac01f006923a622b918e889f007c33391d1089d238e2d1839891bf01049c180250252021a46dc2630c5e339a462c24104b618bc8bb48c191aa220444f887b10ae10c439e85b70782158c3d786130c1a0ff40008204916f12442db9234915b4a741fc48a98b921a1a453d2bf22f9003e12c800e914b10dc23548a394b6596a446d51524c9202e12e926e801f0c8429e8185236a1f944008815001e050a3fdc23908ce204a3f9c3c119211ef6266803d087a4a2a3cacfd30d0d1de621e8b3c8eaf220c9304755adae49923a5d2650e8f21ec43c88151fba3fdc00595308e8b3ee443c470f89164be447041838916059402b83210e1e060c38884310a720f9ca4a971f040a21ec2f6880110da4e8c3198003098a4a2a3a1c7410e331754a83931e8e23061415644638c5e096c12093470a72118cac1400f801e08d2387d13721e51bf60b38bf28def1cc419a46d78a6616c42b546d388c653aa368c243086e23122b7c8c32995136e51f92568813007c27684850126102c20485df0ade136a355c62f0a720c8440e86028cd71cec9e680908c1705845c745bf8b164a322dec7f5281916ee3ae880a89f7062c29a880f111a13ea2cac629048a192a2bec543228115ce1e082908acb1d043268fb72ad9158e25583c1160511d600582431ad511ce0e181e888d7129c22ac87b14b62922227c1e503c6070c37b86cc889705ac9ff441b8c5e096ca1290a883f307e44e443f38dee29021f8c6f320e10fbe227939518c611542e1851508950fb621e84aa87a33da40628f16879f1e743d08be0827f188c09f43a5a7fe43ec2a98bf0868b2e445cd879f172d080e1a38345165507f600f81fd040600d21ccc01f1ea25ba43c8439785fe0e5c4ae42058916081446a437f8e2a42721b8c25324c50b8e034904f04a60b8c216435188fe111c213969b08490cc6226933a86030dfc477403186a600c217cc43904f10ab62d896f6840b3c6c20d4119a086046209bc03b026d074e2538c072515037e93080cfa8d221e2019c2dd05d20f8a018c6dd09fa4b543a1402d9d46090c74a4027874a16549f2401f83a62494019801f004e00c441780cf005a16ec3d58474819f033c01683010ae624b41f983f11a161d543a580df12360bd417c833b12420ab41b8903f0d9a24244a487090e0624bc102894085f300b4067874b0eaa1d7417c4301819e00b4239846b120a15dc37783991a161d743a580df12360d4417cc0810ac5037e01680cf0e961d543ae83f307e20aac36682dd0fe6037c27282cf8e06589a06fc47308d6298416740cf805a033c06f86e507321eec68540df806600c400f8027105e074c49289410f56342c4ce899a819f0f4468580cf005a0fcc1f787bb0f620cc41e7898307da074c016847307e2009c17c8371037a16ac06f810112822524484892d060224ba17cc033003e009c018882f1282252449082f9123623cc9a543ed83ae23a21e7c565005a0fcc1f68033003e15f437883cf03c915f62b2947286030c041024565805a033c1c18a4c87a3074c1e889250aca24d21e8c02d0dca0e662dd8934819f074c06781be8663074c49240cf87a202040198031003e009c417857d0b76342c0e98925067200b41f983f10e9a27dc381894912820e643fd892d024a033c19845bb83a6249401687a3139625222bec1d3124a00b43ab86e51a1615963d5894087a300b42398031237e0f422b1c0330062007c013882f005a11cc1f983f113ee1b344a48ad505f23b5a2afc0c51dc10f4660c890486630fb400f83f10062273c27940df81be1bbc1f683f10ae613ca0e9c1d3005a0cc41e886fc88eb1b944a043d1805a1c84382820707e60fc4040867b0d9a24f43728d168663252419889351a1600b43cf872d12810cc63df802c85f30cc417c41d3921a00b404087bf218a342c4a083d103a627da1e8c9490f3e24d20e9c02d0de21bb4019801f137a0dec0f440c98da6074a016c0c9003e009c4ac802c87473dbc2f78f78805b0fcc1f78945005a345434a868f0bf624f4064890d0c12345c4fd8938866316042c4860b125d0c1e0628ebe85f71b5c0e942f98b1a2422168c0c51f3d03260648944853b0b6c9a441d385f628549a540c988d60a74257802d0d1e1a5424f899708e6032418b85230f7a02142b189cd2a16146428f812503a61f0c1688339124a250417c9277187606b44d442d188e600c416881ad060e262c606815b254245a2183c94105f300b43cb83010e1e238c45482f918760d6448242f9805a1e5c50d8a13130215942df42d188e616a48b487950d620b2c18382d114e22b1c17c8a38860f26cc4d489c1131230ea168c02d0f2e03ec183858b0b7a0b444538ab314da237c180870e860f29dc56d8a3d05f30d4c93b42d1805a1e5c45b888b111a258c45385bd14ee))) (q (ReplayFast.packedGroup 6 0x17ac27a856d04a609bc3538e29049e28b4161817704424b24188802f017258741c78c4d0e4e4df2353c8d510f6215c8b78e23024a22044128241051618241fc84c30a4d15b609286350d0e1dcc3448e390b6e1eb471482c302ee4b240119006846b0114000800928ae4a2c2e684c321de38949d18e2902ee332a055c059090e463c2f2916d085e115c26184d709d2139c7138e311c42358c71188d5124221ec44088951002205441280ab040a17ac2fd86cd03b6154c7198e2502c62fca055c487124214c48c78457012645b42748e231ac6130c2f286350016012c0558253046a199c33e89090bf6454211ac23f049e0a3411a8e29067e0d042b640ab936e02aa1b8c53926d1016602c83711e221a9c3688f0711aa21e4430887b086e122c1f387b91d1e015c5d6932309ea18a488a8591256a3c3243fc4e124ad1ee66e38dc3249e028c7868eb90c52531a368c6a700b20dc478888d510f2218443d843709160f9c3688e8f00ae2eb493784fba6460e861d080fb0c5244542ae89cf09f51b466e1924f2a923c32353c37111aa21e47ee86a712a23a3a353c3711d96127c02c80c50d4e3c1c7748dc71b86271c81296771d491a9e1b88059093e03147748ecb009201641b88f11086e122c1f389c12cee3a9409284e921de556475c458f9c624ac471942f9893e104417c458b82da0cb40ac437180b20dc42c58bc324be27da2c5d1591786497c0258e35247e163c7194371a5ba127c35380c50b163b9c92f858f14720dc2353ce8d0da225922c5c7cf24be0dc671386d11c69016602c87b91d1e371c320822b0b16293412583710d4e38da2c5cdc70c8208ac526824b0b163ba41b891551c6d0dc6020821b12b242841b882a28b173c1c526824b1b8e19041158411090e01248c785e522da594c2fd8a571c6e45842c58ea522a645442888f0d0cce1c842d6887f0302064c89f8eb894af468410d8371159129369de8eca93ef012c02b91a91c411ee602c925f13ee29343dc8965086e122c2f792071d065b5ca284a4d825e42dc0258bc293ef4b747104965a5ba39fa3dcd18f0bca28d42178e21240e389a3bec01b264d1d5695988628dbf18e44b245fb8c6e54d202cc5fb00b11b2e0f4829d079517ee2fd86a7a2f6497c8aa8ee88bf71904115858b24be3c349278ecb22aa59dc77496511d49162e21c86410456122c92f8dc71e0e16c4299926110f6529444a8ee9090e17948b691610986454c75285672cee1cd46998eca896718bca6c4109885e463c13c40598c8208ac208849f0b16155c02c8109236245642fd8f0d1b6e17bc35187970eb22f2c5ee84b317be01745578041025e1df40438b3b042a29f2084c437091638dc8bd8e330bde38ac853945109ea1b2a02cc58b086e104402c91590bf604242f78dc700ba2abc0208641045604bc0438215235904262c084890aae190424f8bb30d461e5c3ac8bcb17ba12cc5ef85890efa2f0459d81090a22143c2a28574896745a43dc87b5172a2e8c1c98bda80b312242ab8437093e0f9c2088d611aba38dc8bd85ef1c56116ca288bc310f6220443c80010012016c02c807b1002215c3e58861056e514c1fd91ab0dbe174426184b309ea1ab426985270a4a356c926810f0e1638a4712861d0a7a05846b381410d4e03422c5c4370916162c4fb91b122b23c3476385ef0ea927de21b848b1c6e38cc2f792651786220402588cb2b02094c8fc458b886e1904115841113ee010402e8aaf0bf629347838db30bde04bc3e780871dc62f2c10a945114fa21e459d88610b1646aa526c5b1082217ec320822b00ba2abc8ac8041025e021c5e582150bde371c53e92272d6209d22fdc05d155e01049c796530bf6409c800824f0d66079c84282ca93ef10dc4fb8e36888b05840a041fd83fa1112525d52f0521291e9278f0a947b493c78645378a6e24e251cce8323623b9251ac48720a528c674490a31d05288e7a2857d030213d450dd6bf2425285685191591d05271e4e38ee88b1f235443c88611102232c21b848b0bde188c5e191ab0cda163c95b4a1389161f94431887b2e11281609483db02ee06fa500c4e5043d176e2ed91608b7f3f7443085bf242527feaae8e88934302c44d049fb8102493a4fbce3124c214ccb5b4127824e42724fac17b0ec527c60bc897f206527ae040963493c70d4c5c149e1aa964a824eec0b1114d276e76c92fd1e25275e0628e8c939f4ac4a3d49cbac9214ba4e3d0a31c6d27063e78e36937f188423e49b99d161f3c71949b7a30e0604b22441d80ae3f74430809d083a484a4d9c70b0a5526be7e587ea935b14cc2d8939f26ed1bf626686fc935318ec4fe49a3847e474a4d0c161114d26760b085c0933717bc46d49978a72200488a899690ff201443f8090932f4e8c76c47458e8a49824c9d06b12b1264622d8b4a914f015c453498b81aa23f41f083d71db902d626e80b4931318a4912498189ea425a4bdc85522dd25e64528ebc92df17541fc8a5b12dd25c6ab7922292df18a4a27911492d718a44b4d46324c125962a6847c8d570594355495d850233224adc24f270d16be75b8f0b0a9e16bca3695fb1fa5255e2a7914092ab153431e847c92a32384765494f9c4a2536317855c92933aa498c8e94928b18dc48649418ebe33e249ec73d179d24e6319886c926b3fe423e478188ae) (q (ReplayFast.packedGroup 6 0xc8c13780ab0916016c3848d9b059e082c26192d71afd016e46a887910c221ec40080410156127c191826f091208ac02c848b11663a0c02d8419082e00042f594572516173426185fb1ab649347408e7d0a7a54f473d95a30ebe31c202dc8d510f6215c43c812f09120f9c27a805b041639ec96c84c3249a39f429e8205298d082ead18d6509ca1d643af82bf13be14a2102ce7d10ae200473d92f125b200f400a84c30466356c0a081611d01016e27b84f909ea22043e5887b100204bc244848b0002016c20a94572516175c2e884c31ab649342948e7d0e1614f430e820b040a568c6b287590ff108167408d751cf605848db8812821310440558059093e0c8c13784890c6a08ac24583e70212358c7158e210126248429885470a8a15249be8e25263e21ec43c880110da21843188633088a54d42f58205072e105a222cd6309123d844fe95a32b1e52fc7118e2902be416a1cbcd5d1ac2155c000800928ae4a2c2eb84c309a6356c714832108890c8e4b2839712a202ac19194131d522eb4b8f8185030213d484b8ec6864710e404b809110f23f7443092132646060427a90970a6e0c8c9824537812221e47ee9213030210e4430932309ea425c29b8db7204a59dc75045378872024443c886126463f74909818109160f9c2df8591246a13d4048887d11fe22043e588250872083427085370c86187a4b2c951072e02ac8bd8ec9045645ec6df90251d4600e421c848b12ca3c2c4bec54312f34d9c3ec906e92cb08348bd8dbf2826409475b8ea3030a00e489c495181560e5c3d6d0a3282638945d6818503025c7c4c08e32872f25443d680ab12ca35dc6b99025072d2596055809301020124270932d0bbe173421c84ed0916235443d888110f221f452d87cb10c223fc94684f50c3e08346c5904d2d06495a30fc0790c3e043cb2f49518f5a02ac02490a309c2389c59c932c91833a2c6db88b28f5b08ac05580590f5a45ec6df8ec9204a59dc75147ad845645ec353479582be05dc2b5873d1db11bfe6c58e7f1166389a353ce8d1c6a36fc45945359d22372c45941838b625732055c535030602ac9de83ce8a6b02ac29a80ab0306122c1f393bd0d4e3b2446a8bad25960e861d0971e8d4f121c8c785e522da14748b08e95007210e492e938b0c1218345ea453780f244741484535a77a3b120c1c1830156122c1f385371d8a23545d6971f24c60e861d0887a830702ac29a84370a6e3b247628e271d7e04bc02c86351b12361402b848b094e498c102887b10f2094c2f588571fba45bc9098e95030215b475e81831d521e542254537a77a02aa29ac0ab277a3b244748e2684df275c77341eb8f0e48ba055c48b093e0f9c055864104de10e40f5876d018a3afc7718d9911aa1a9c106925d10f6220443c887d1d3217c4412886111fe0494946807901ee1eb4a6886290aba3ab20f5c26f015601240f58ec511aa59dcb3a887b1d3e001440a812509d21ee487782431daa530c75941eb8872016424583e703d6235492e887b10fa23fc29a8609271201e401c810f1d2a1ee44bc453594b61904314855d139e19247548ec721d620ea0f5c4390916024443c8861251a21f447f8881104a497437f887b0c820f9cb3b820d0bda17c403c810f01ee1eb43dc8d79005a0a2c148897d29b614dc12b82ff0ba614d40f547b989d251223d6c48b04860a2c148839505fe04543fa87d1114a3632137c0ab0c82016424f823504de1c9473f94f51d051c960628d971b3622cc71542359b6636bc11a426f8156016424583e704de39fc46a887b14b618a4121855d139e448c73e89b921d63a422c7c2470ca109be02c848b07ce1f3c713843711aa21ec52d862929b6090c2c791230a622b8c71c40ab80b2122c24f83e7045602ac6df8f051d923a344eb843711aa22cc773887b10fa38d402488ff2cee59d410680791d46000c08784e921de3adca248996815708ac055826f0eda1c948aa8ee28edb4554741472584561a9c36883cf024a127c037841108b610e424583e72cea083446a915524ba000c43d888110f2366c2f588250f96218494684f50f5a1c942e6937d0c3e13644d947259b3617ec3b687248f5b20043d68ead0aba4e8c5258ecf077a093c16181770ea20e3a3d6c55323051c9609285268da3455474c46a7acee0f3e8aa8ebe84df02ac24385e522c209bc1cbce7f2cee39ea137d16d09ce135c24385e522c210e402c863509160f9c490853104de3a546be8d7f1af259d410688d524ba000c43d888110f221f42f585f1100221b4412886111fe17ec525928d00f21b3407b87250aa60e5c3338e93027a093c606426f80b245b4273918f09ae121c2f291610a3a012401c83cf24ba4e242f5820704dd0f3eb3b8d8a84df17ec49080930c6a113c366824f0aa605fc5f442359d1222cc71840ab80b202ac11a826f1b6622cc744426f825e09bc73f8e83086e235443d885722de39ec1e7856d858605dc96480ed005e130ca938c4c879f0164740824111821a24748426f8082016424588b323620174ac486b90d7a1c0c6c58e432dde36dc4ac842f0aaa235434481810b6214cc4b482071242220443c8dcb0cba209443a8a4b079e166a11ac0ab00b21044245849f0212389c7188e211c56116c6b188d510f6220443c880110ae227c430916f1c46049411a82050832) (ReplayFast.packedGroup 6 0x924afa4419858605dc96444178e7635a220ac21b07490f3e8d3847c874b139484a43a1a9f243c4a434397a2da13c426f91a7090e1794497432380ba0c1eb599006855b22cc35c82ac85f305dc62682c302423fba156c8b3124246c435e96ef0aa909be5a78287173d08ce67686cc844f1224a1942118baa16520bec76502fa093c161838d071e0e9c19b4205849e58020f7c78711ad042639f85d30c9102ae29d89388123175c26583f880b32354048862900b207bc08480ab0872020443d887914b63f7443092132646060427a90971b6e455443f8ee480b70bfc03c405991aa024402c805b0c5207bc05584390102122c43d887914b621849b085eb0d2208146bb915510fe3a0a102c1090156024402d808100b248cc3a48db71e1e224411f82490cd63b5a0f7c8d503de042405584390122122c1f3887b10f2081488a8f030a624d9a102c48b07ce21ec43c8fdd10c23f8c27d921283df042405584390122016c02c848b07ce18a40f78e8b1d12081474885b7095648d443c853910c2278473e420582123a2c04880590c52122c1f390eb1cfa1574b3941ef8c5248cc86586911e06063c7878eb50b6e55aa084c0ab0872024424583e703de042405584390122020413782051aee3a443148cf522aa21ec7418a5b10fd0816084809100b6016486994910046005c1388629131a016402d80a7015602440408d831d26224401c89a282130244055843909160f9c084820513fd04260558439021107be50981ef2229081605584390122016c02c83e72196063c348820519ea21e431489cf29463aca102c0ab0872089a08cc16f137502ae02d80ab042204642ab80910102122c10280410436256401182710466129c43c8fdd10c2484c991818109ea41cc84b8db7214108ce8ac8a312a0a39ea102c05900b602ac10881191c6608141194211885e3fb484582f883df0c8c98e88791fba218490985912645046602d827f00b20ab402b8397043604bc34883070b6a33d49378b4f161a21e40f7830310c20844991811910210e5e05582ad0f5a0244509848b07ce38ac88a8323263a5bdc43c85912d710c8e2c3858314350ab6055809100b6122c156804122b2086c50a89592a0a008c1388e7a855b02ac048805b1ac638840518629131a3892055c437015508d68a88787096102ae11a80570156016c0408059091609bc1568041043604bc0438323072e49bc9df825308ee4bb4a4a90a110f241cc2d1841c860f016c020821b025e021c0408dcb060d0e5e048848b07ce3c0c78784ab175a0e84b64432380b6010410d812f010e5c6c0408d9b060f42845d6818120e50ab6055823504de02441f38e311c6638e431488b70a624efa11ac0ab00b6016411a82330822016c10d91590122122c24f908b025e5c6c4ca9505114a39ecb038d90846738849198e32815710dc0554227812225ac78440ab87ce122c02c809101560426084887911a904260488a1309160f9c7ee886124264c8c2c891148157557411a4091815645540558431012204241198227040a3c2a113c05b046638d410d80411b7e04240488081025e256401190a104e206fc751815f02de277475b4109815610c4048805b010208cc6df8e351e0a04241378f130b6e5bdc93e818110f621e444a885710c245bc9918ea309ea42e409085af214206d429c8794821302ac21880912e160ab4388916f03023adc0978ea329a205ac1d28a068157024402d80590156089c08482331dce13b424283071e16150cb498a2326ce3a8c78987d900724b3c10384e11be601c48ee817b12aa1da2183c09100b2016c055822704663b9c02b83071e26504c75b8cf5110645f2183c09100b2016c0558227046636fc77380810f2e409475184e12826276c4d08eb6815710e4055422784663b9c7828dbf0122016c04080590916089c78586911e2616dc252887910c24d9c2bf846d08ee15342a585eb261243b4a9a9150844f3c1402d809112d216c493088791fba21847f192132646089c118818109ea09bc7898f05060e0924332893d1db10c1e2c08c8b186909be02c869100b508ce02d868d00b1042602d805901571a34773880d1c69024602d80590d1a016c04080591d1a36fc91990cb014e4a0c785818f11223adc12486911db240ac78983210b6a2e4202dc0ab0646016c0488ebf0862042476382058a864efa084c091021202ac1918ebf00b610c402b848b292a21e47ee921322fa0604a8189488213024476483231d7e04248aa8e2682130244055812f09120c8c75f843100b6015c24594952e3e21e427a8fdd0416484c74a818125ae425c2618ec7249a45f47544091886e1c3c02dc323093e016c3208091060e39fa048c1090872122c048887910c24a3427a887d11fe0c8c055843900de127c208845b041a59dc03c86d1021e4f1a084c05b0c820c8c0558059093e1c9473f8e831c42525443d8a5b091604bca8285d51cf64c3cad18e810e6a163a02dc32300b60f3c02d849f064609bc05580590eda042404982a522aa3b92084c05b0156127c191826f091201643b689210a8a127c037841108b6160421c9155041a1a2477585b519ea317c43e829d11fe143c03c810f149d016e11580590dfe016424f832304de08ac0558109040a10dc02d88c0840b0a942a1958515aa3924a7e80710d1214d202dc12f093e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc9d94a39a3ae109a1adc35b181230046014a238b6a16dc78149e193c23c3a50dc1651d7528565a786131799284e0229523008a4b2494280f10a2a51dc21349db9d4e059c78447d793b6321c3eb8d05068634324ffc443087a39724fbcf0f1dd63c2471c803b27c127ce211852e93bb27742da89e18b623c224eec9dd1e050d761ae835719fd27762db8f0e93b70ef4b768c86938f09643f149c3888245ba3f1c04d09364b3c3f1809c801f090400749c1a01e26e6288842c936f145c21649b38ec2199a4d7c0391725268e1e08b068307060c93049a1a0aa1b5a4cbc19d0f1616b24b2c96518ad2656224933a8adb0f042b6499182ce44ca4c6c3b924d126068c291ca92d72d745af833b16c12596635879d18d92546034918692930f042da8b069273013404d8181216124be24689c3094916962d2842c92231c4c366459789ea165a474c0691552525a15ec177057923960b3960491b314e40b2925891ab3e249ef8f529183123445bc5b1114122968618e9490ff428c7774811899a33ca3fdc6911d211f762d8853320b24dda3dcc17f181a240a3d6c48d09223c8a08dc045058605dc08d92c68f2b1fb4050476d8b6614cc899476b825e4a6a0c1c87b112a060a3a4c53302ce2d02392c6c301811c46a628ee08e1f26ec0de462d82ca291229bc24f28dd113e48489aa85a310c431640b58d1a02d42278095054a0b42227c0591d62113c05a853705a115ce09286e28a6f1224b04444f816a0164761863505a23a74244890501263a1c47082590fca200440a844f28ce3b4a227c161064209043fd422982ca3ac205ac2d100b202d477d822908220b3a05ac0591df608a41688121008a104405a422980b23b0c31a82d11d3a113c71780390ae63a1c1148eb10a9205bcb1096891da614dc7804573891201646d38ec31b5618d449086890a8a151c780820d20de4df43ef8205104a3b4c1208572889f0b4402c8e9d1b4e3b0c6d5863511663a1c1148eb10a9205bcb448f01089e5884769444f80b23b0c1e080591b4e36ac4598e87089e3b0a114c057092601641f3853d016206148be88a70fca05844008ed302861d941278205063e32342f283bd1dc215b401e82288417130c11340b582f209c405a820a8e172d944c845dbab46359409284e50eb25ab2167c48909ca568c6b2812513e60b3c3a78759055615143fc852f0bb6116a371c24f083200bcb4b444b831e112a35ec19d2075134626484d111a119ae2d98f0085a31a3432082d08b7f2444459458f96d22db4302861316d62d0c38385c9053a273433545838d861ac427945378782113a277cc73050e34d4b558d36889f09042c142d185a21a2c22785372ca201647618e2f041a10ec74e803909dd14de474844f80b23b0c2088ee1298a113c717820d007613be8c692ce889f016477c8ec30a6e113c76980590b060f04277458380ae125c2b6c9af11b1113e02c844f1d8514de02c8ec30b7e01647618ef9089f3b8420894c511ca3a7402b8497024215b4a08885485a30b4474682d10b050e5e04a91f508f90b46168844f0d7a0e5c29b96a31d9214dc2c78e35041a3b9c01d8ff30fbe20943718ed90ae61a3c78946e39b7e36ec368c177250632f235ec44f072e113c29b8ec91d463c1435e8e35087600e483787db10ae45bc8448ee68d7b36fc6dd88b28a6f016477e444f85a2113c346868b2ca21af402c8ed31dc23b0c3448f01078214dc717820d00760a443ee906e8d7b01646d38dab1166093c20880591dc2531422d8b62889f1b44227464396ae2d141a38b468c3f00d425fc4bf0181172e64e86051935113e168868b089d165601181548a771334219929d22dd113e29d80591b4e3b0c6d58e9d089e093c76988e91c5e00e4106906f0fbe209434485731e01113e0498635233645b425b80490bca121c30f8667089e242414e89cd0b96454229dc0591d863a74770803d0822531477c916f10be1f84837853a8a6f369c29b42d18da20b421cbc0590c850b462ca805905a20e5cb518e86872f0e5c02c96a31df90e5e11f8059008e18d48a484870126179434586e30cce1a24484876b1b560e5a168c59505a23a342ca82d10b0701643458e8685a301642c182d1047e3b9c7648fa7058610cc2c786bd1c69163e6dd80450b1d160e345823f00b210447618ee1298a090476982c30b0601bc35ec0510d7a456c2e684c32d2e078c9a181c1204114ee6d3853a8dff24840ed8cf08b2b1654368c0590d1a190e3498efc8b5f00ec90c83fc8b2b01642ca86430b5e42240378059047e024c0248ec31b563bf46d385e522da121c31a91492336090433384b71da624249b786cd053a27342e5c1c30b9617dc335c3cb03d1190e2ca80510cd61a2c7828ee71d92190c751466b80a2016433546bd8076444c837466b9d863b8474e8ef90c8713348ad461f91d23bf22e9c2411d0116fe1208ed28b2b01642ca85af9d0e1a2c74645958b0616543458e348b2b0104488858fa5521a2c6df458380b2369c02c853b9c5e14de6d588b28a6b3bf4277c6891e0113760bc81250092121427784dd1f1a0b3c496930889f709b461944f1824a1ee21d0c0950741137e8769160874302dc040804904920b0c1d095970bbe4a12269c5df2a69132e02295c2896308fc059434d83f630e20b4c34d02d1111610d8ac8883b) (ReplayFast.packedGroup 6 0x273414e8635150e0534a40815b003600bc0f4830b07960b2c8058d1f03ea1ac42829270829b273480a8661039e472c193815111c63b740fb8a651505051e34680870f721a240a3826f089e05340d981b106260b9c1d3807d15761df40aa414d810e1a240a3826f0d1a05340bf81ad02ae52048c8815d1fa60b3454183b116ce0ea45a1426f91de146c291932f084d055e043814d02fe025433091cb029e18d447a868d150e051c34481ad11da19040ab93f922da2ab45658149107a07fc101c7ab0f4a2e9a0ffcb91173e0d045e74157a65e29a456d867b111d053634680870d120534a4081e3232223bc99c8c0d02ae056c0c98fd31506276c137414d810e1a240a68c0d03762c745958b2515d61ea476e414d8376198404a91cb0c6a1a3454381470d120a5c0c8815302a2238c0a6830d238e007a0a6c0870d12051c9978a7b0405051e0438147029a197c920414d828e1a3404386890c6a2bc40bf81af012a23b40ff8661029a472c47a88ef10d61ba40a7916d155a5a2c3218a9d07533b341068e771e0107fea4081e323220a9c0ae414d8d1a021c344814715e206bc476817f012a18d411f8661150e472c47a814f0aa6213c1d4814d07e601ac0ff8ad287531a243468acf0c6a2a1c043817f052e59b456d968b0986454454e815f1d9a1c847808e77075208345734af1828e2bc40db4af5841a38a2578c68d010e1a241d583e306120c540f1932f080a19848e5815301c6080e55d819304062b3c4ed8a5d14465a2a567cedd1aaa020a101cb2516362c641018d549577303499c4147837e051c0de483d8e423c0430989f682932b3c5ab41478d12021c0bf8095089e1a3431a81470292064c99e866103c623bc1378acb15762a0c33d883c95db2d843d38b6e95770ec4616426f9d7a3b746aa826f15751ee604a87b8889f197c32e844f03c52bae481863506820d5c58d8b1502a6198499e4aad9da62ab475e496b94fe25aa573ca231d9a0a2c4108ea71e124acc7754ae19da63b5c4d68ed4949b29347694add897612dc294414d812a18d4330801f029a4cf256dc095010259b431a81e30df219848c2933c958f041401a4ac5984630843cc8c1e955716d4781472193fe577c7d140c99836303c60a83411821021e092868901921fe415f82c90d1a021c32f865d13561c84484802b213e430c49bd015121e254c1d840878d1203243fc82bf05920204022868d2cda18d456280d901ce05ac04389370cce11eca4090f504422a1c2948aab07c65a1460b4aab950e5b640de8aab27ea0ee4563493781922b1406c80e70d121fe415f80810d1a18d45438937238e5ac456b83ad15a52b5eb5881bd07722b4e4f98686926f073c3fc801f126e242c309893e810f018c04381c7039e11ec01a483d907a184c3068bd2850b3b341428b570c262f5a142cacf050a2e843048ba2850b0a141a08b72959f2d1c1c98b4895972e5c5f0834117492b1e54183b1185d2b16346868901920afc0db9643037d2b065ab8b5916a92afe58d8b2916560e4c58e4abb9952329c3d38c90956f31d45fb8c6895570cbc0ce819715660bc4366850b1a3d298e1dc83988193430c06443b19d9a090476e43a984b23cc43ee8f2c81931a341d88a63139a4cbc55581b326524abc3468a63139a078c1d88aab0c6a0ea41d686870d1206bc32f80c90a0a265a555c68d14c6273499780450762079c0f1866102d600ac8e586f72c162ada531c68d0d12298c5559015024a06f255bc65f064e1a3475e8ed30ef62ab2559c54d2a512ab67148ecf26563a02555ca63008a18d43468a870d1202040f181e7265e198432f802b0382472c8668c6f037a0f8c18a80e30d0e4bdc064c0c91553020c54eca230cd5032676680c3019219ac54e841f154f25dc7874a9d955639da064cbc9179a03245c240e38cf6038c2164a63876205ac815868d035e06b4531829d153a06ac5538a650a0a347a553c689008a2a9c94281e91f0600ac2d28a690cba242467245a58cf61692553c6890c6a198432f8a69064e168c76e89a726792a761d881ad035e1a243468069200e029c33e867f14ca2a744dc8f82953b197c534c3271515298e0d681af02d60114815868903c6079c99793290cc2197c01591cb064e3b7447192af15050ec63468045076227345344a61976a1e645dc43b1876218d43468045150e1a240408a6303ce40540da43b18d1201143468a61139a0ee41d883ab033a078c0f3865f005e572c19380e91da614845384a61a93218d43468045150e1a240408a9b20562a740f481e70cc2197c80a8a6113ce0494551c4eb01d92986040949915361a243208a61154606ac4d391cb0b462a0a551c081209e03fc0df4a9d805e4dca54dc045012a02dc87a95c8952f3294b468d4f0f3a34aa54ac70929512a2e5418edc950f52bc56c4a83abe25172537ca6f1da529fe53f8343264929fe5bf834f171529ee291851b084d26e603489b9292d29de053916294e33b5c76e85b52d2129be5268ed71dba16d45d74a6da57214a2193cb81064e0d041a98b7e836b04940da4a6b824a06da114c2291da5298676e8a1b14c129a6ad981e694c700bc0e094389437286c7844a619836304c6088c150726303a52ecef902ce3a72114c2291df119ae77c866b1df529668c2815694af13649be4a4d888610f472b4a4ba38e)) (q (ReplayFast.packedGroup 6 0x1c3a18dcbb7175e1ea45ce41698cae05a20f9c2c302ee0e3a0b4c0370066093c34481d5239602042178cb1085e178c12781f326fa12ec25b8527063605a20f9c72b0e622a0c3fc838683ab00640158cfd134d05a6217852482b73ac477c8e9d25823a1a01bc65d006d041672d8e691cce1db472241018ff2279c0f140b79a0e288c0a34037816e121c23684710066093cb36863501021a243468659006e0b1415d81f306d20dd4543815b0cfe19ec1d68c31068a337c8e386c3038e07542798101006a041409a9365131e05a419f8ecd1e863cb47df89af1ce10cfe555866a82d3263c5bc8b25179e2eec5c88b0d0736032c0b4415b8c6a1a34019803703e60da454383750d121fe415d82c50cb2020405b846d049e59b40ee873323221b340ad8081067219a41e68a77067e3b340a38b1516562cb45938b1b0db20e7a19fcac1010605342818d1f04e628741408bc716dd07ce344803700660aec16286590d1a020405b824f2cda0cfc382867f0cf6257c1c5834503aa27341108cdf03e605b4082434b95da2db21a2c70520d640c421685090a060bc43c486cc867f00cc3468689006e1fe431a8081057607742438641067d0d0e6398a971562053427782872d1a1e9469c433f9506057429a89e1142905c62d88f0e806f19643468689010200cc1278641250a078c54a8207053a27340fb8171062208847e88a4b038207d40f48037200e0a9c19f85351cee4e2c748433f8cd616dc73b85b527163ca2166cbd50f4a2f5a153cbc9179a18145e541718c6a020434686590066093c0f18689070e257c0b881dd939a0a741108fd103ea1a1a0b8c033049e0e3c0b686890d1a19640f181f7250a02dcb5290070cfa525c217824f071e0e1c4af816d063e19040b88535054e077443d42a7894e123478741dd90023c2475d90e11d4d05c654e8a96829b05342d985b71eed05367bd85b51ee9051e4788eba828b277433540e3a38e28e205bc03302ee00cc238846d016e0b0c12780e3071a0e3c1d3868d0cb2256cb4b8337053a0c440e0904681c700cc161824f0cc6284a05bc2c3008a02dc0b895fb23fa43d4a3b949b293232c485f40b9891a4eb498b40878cfe595c7a84033a16a021c2f1868d2cda18d404086890cb6196432b8033150e05340bf8c0d017220fc80a8a410f72472c37b835b1d7a3b7458b8b2b165219fc07140b98066021c05c95db037d039e04980690c3e248205cc033181a021c32b86590cb61a2434686410f72472c37b87d71d7a2c7458a8287157e4f0c58940338d121a3405c80330d1a1a2405c9015010e20fc32b86590cb6020431a8145062606cc0a382bf01ce0f8c87383ad0d0e05444f9891682a3243c0ee890b0502244a0a3c04503c203bc0158a5723961cc44aa872b159e0cfc1d8834506860d2c5c34145a02a037415f82a707c60eb40a28ebd1dba2bd4560414597b22fd206ec15301e102e63468635150e1a3404381510cae196c34480b9057e037406c80e70ff20514491890f128624fc3d383b0828b020434487f9010e18d448b8ad7238d02e6043865901021a3432b865b0d12051c01480b923964df43958144828f59b404385e30cb202040a686570cb618d40a387d702ae1bdc99e903d1245051e04380450cae196c3448edd028e00ac50881e1036b4f0c49f41478d1a021c02286570cb2196c34480810bc659b432091cb036a00940f089cd27861bdc0a386471ea106d6043865923960544346815f0cae196c34485e32cda190437b81b513be4abc09541b58102051c32382cc82a3021c32b868902a21c0c3828a831b95054604386570cb2196c34480810d1a19040a880290172472c9be87310e5605143fc8146828b054c9e1814482a359b404385e30cb202040a686570cb61a2434680f10ff206d40a781511fa62a0c50d41b58cae1a2476e89a70cae1a2476e8a83057e020448b91c7077206d2078c04501e251dc9648b4d204207840129120869327dc780433f96de2d741a38b5e862703640a9415d9e0227fc4fb4153803653920a7c14f02a60d541a48b8a82a72d7c19f8b60829f2c6c58a833d1639053604a8980828f2a0c76e83b115962d845b7839316bd0516541815c81c71e645964087a16a1a240a2868d010e1ee432e89091356472c32f8735028e405431a80e302be05fc0a788f512d62b82071c68d028e273404387b9028a19748e586890cbe24244d5928501c607dc80a814d02a6303458e8b290f422cb20a9c0870d121a340a39015028a197c3dc865d121226ac4e691cb250a038c0fb863511ea0c4c0a9896b14e23b4a0a6cedd13b62c7458c834f1629052e52e8ed2828b1a34344814703ee405404387b90c6a05340bf8145029e3f4c0a5933d150619840ae830b03aa07cc110415d9dba0ec40abcb612b762dba0a2c087029a05fc3468689028e07dc4e69015053a1ee414b8635150e055ca40814502ba006c01781e906160f2c7e88cdf169a14640de414582be05140c982cd064e0c2c0e381d5238e00d2166cedd1aaa330457041578c6a19840e788f5064e0e64545414d8d1a1a240a381f7202a021c3dc864102ae2a0c7e9814d181a2afa0abcedd13b6055c58e8b2b039e0d4c58c414d83ee273480a814d02b24a1c23694810732073c53441f794ca347c28b8b4c82af3b744ed8151963a2cac1ab8b14829b) (q (ReplayFast.packedGroup 6 0x1c2c3048bb282a318d40a841d18ff200cc0e7c10b0c8200c65db8b8317722e7438d879d006107263fc810103c61ac44e6879082a31fe408081e30e260772085c42f231e2d92073cbb902a25a3469340d7816a00cc2e685e50216035c5b2845b0cb2039c493818d038b213c479418d94c22eda073c0d7006617945b2845b0c8206344af80e6831b02d401985cd0bca042c06b8a8282a3350469f87991a79042e7d98fb51cca3e7467d8fba82070e1c3eb8ed081af196c2f189df05e621ac3fc80330bca2d9422d80b50c82035c5db8b9d17060ce41c386dd12be21445dc40d7976e2e744f18ed0806f042c2874033a16a020401b803301ae0a943468021152a00ac00c80292cda18d40819467105a2acc11985e30d12051662c958507c500de01980d70912250401b803301ae0a94040810300422a540148d012cda18d41198ab3065e42c201bc03301ae0a9434680810206155c31a86410672093c1028689006d040e01980d7054a008454a80292cda1d7c3a7823281e319ec8074037806e250c491814703ae246436e82f50569035e019863501e20814344868d01ae040c16a82df07c5040e019863502a21224b3681030ebe1d3c7b0904d031a1b32081c03301e2340c244868d0c6a081434480d7202a051468081512cda568ca5f81b3035e040c35a86b109c60cd461881d507c6439c173868714da06b647781c50392145c4bb8ed72d1606b478741c994de5a2c0d6872117060d1c5c641c5967e2e1c58781f1177906b63cd8b89068e2e6a081d04d14821014b3540d780661224078868d01ae273416f82e7028a340431a820502a21a24b3686411a06072435a86b10ebe138c19a95a3297e15d40608479020623bc00f8ad7035a071407384210846073c1db81d103fe2b2c101828483a33b746aa8cc2839f2a0c55341c5949a1c840ff82031595040e07880330d1a340431a820501ae0b7c4e681c90ebe568c358833509c61b3c34486410df2079c13783b90379035e320883901ad039e5c68b9d176e0e4c5da40d781e2051401984890d1a1a24680863501ae073c14e81d1038a359407396a50356077407181bd24d23d44a8540d7806603c40a28d010c6a0814815815109121a2432081c90d9e1ac43af84e30f22568c2ba81d5238e11e40f3801f14e6035c08181bc83cf0c9c6aa8b4f170a2f445cf8bcf05ee21420eac71305821be20e4c635040a0544b36904d2cd600640158c7103ce0b2c8f28a33037905160198635040a0544244868d0d1259b4333814501023d8400c802b03ca2734934893681e3054432d80f082a30ba40ea40f180661a240e480f10bc659b4346901503ee0f8c87382df209a195c0a8966a83ef59b416a8309209a28dcb3541c98cb603c40e4803305d259b42f182df209a59ac015801905ae1a3463889cd234907260e481d58c6a0bb4a5792eb0d1a09ca0e4c0f10066190441c86890bc63404b36904d2cd600a40108019005640ac417890f123a248c19e8d54831b27f4014919481e300cc68084892cda1d947ef818d079a0f54078817b01c6563c3b1851f05de12e20c6c0331fbe05ec3b2824f0bc63404244966d191a0634174832b209a51ac9be418d82f61d942448d5b0af6413417794af1962147c0d581bc82bb010412794bb012a05b40ae82c5038e461435b8329032205620aec16d0082093ca5d81e9071e0e140178761065229640c694fc806742d4019412d843a0aec1ea812d063900de48789231216051c1438ecc80671a3401b8033049e59b431a815d0392199c04087610ea2075454386cc83ab142c2a585a9267a169c01085a4839300cc01b868d052e07541ea863503910756019824f02ba1a2434680370c6a0a5c0ea81c9950e07cc35e81c883ab18d416e82d905ae1bfc32b81d503e7152c67741d5a67a0754487892304e6261c766415d8066196414b803715e611b435e815d0393471c28285a90b4a169a0aec24f0a6e0aec80692850b4a2ba20a2c7f903ee078a082c03b007a388a071cb4d016f32c4071408798ea1e6c3d28c76806f07240438033049e00dc3448635052e02dc333875106ee30c406e81e2816f195c05b40f1a95e0f54b6c40dd8622077205bc1c90066093c01b8689010e178c43585e50b9a0a5c0a28635079a0f5408280f10732077406e815d23be02dc04140dd85860372078c0291262240c05b82c301e10416043803307aa0f340e480370d12178c43585e50b9a0a5c31a815f02ee05745438a4b03b20e6404181dd029a2774560820d020907663fe89428393021c1eb8032836b0a1c1408b74829305245aa414780e228440da4087806e1a340a28033049e1a2431a80871d9a072433387610ea204040ec85550976347c56e902112b6078c8358381085a19f40a38b1683b318d412786670d124cf400c802b189a07a40a383811205072601b868d028a021c34485e50e4217341a441458066093cb368635012a472c54385510aa60a5c8c2937d1365021e3468033049e00dc3448635010e199c3b08751020205148e585550976347c56e902120d610b433d8169a10257c4b4887ab17c5051600c802b12a607944e69268810f195c019824f03e600dc019824f0d1207548e581690bc61a340a28087067e0d0c0ec81c9053a039a19fc7f913be0e1c16b8731066d051618d833f028a330a19fc9df0a46) (ReplayFast.packedGroup 6 0x2d40198641010a00c432f81030192078c1c0918f2aea45b2086c3c119261e7c64b41038066190405a80850062197c06481c701cf042c22d814d1695032605a80330c82021432b8030811b08cc08140858456380a018c689016a00cc31a810d01921a3404680850cce093c0738ef700620a6c4de958503aa020a018c08501921a3431a810d0cce093c0198031016a3bdc07389d30082256402f932f0fa62b0404182cd0c262f843cd8be2821b00c404691b101921a340188085011a00cc05a8635021a3bdc56c85e30bba00cc31a8071042a07e444481ef0d0e1e2c05e40c98cb200c4046866108da2bcc35e81c72dea4ff4a7e403181921a34046891b0066042c04280b50c6a00c4333824f01ce051c22d917b2ca23bdc0bf8c0d0399051e5db8baf176a1e9477b40e793a621ac3db83150d66439cb3e40318066179422d803081c3140454240c98066121c22d810b010a023431a80c906221a340188661202a273414e822103ba2d8c5d88fd1038207d43c38bb316ee18145da87f9044a07a45c6801b285a0cda064c033090e116c08580b5006219840f187f901c2079a042c689011a073c31a868d011a2b64064815101ce0214099d6f50379039e31a868d011a051c073866715b20324127823f016a00cc7608ef712360544b7a918f040e00cc05a812f149e06e4283815f29fa561481d86f7038a094c145881f104a23544408eed07da3b7a05ec0bd0d99039e0a880c9011a11b40978af30d7a5c7428394fc8193039c0a38151016a00cc31a808d0266246c3338ef7049e01c4152807108fa1bdc09780c9150606f43c588e281931fe428e932901923b42099c151028e19840e340e7806605440a386350d1a07640468ad9016a266412786611dee246c038847d0dee023403882a5231e051c0a8803302661e2c0ce83bb01ce40bc30741d98ff204bc8e641d59dda16dc7774133808204bc95e91cd057e0b043fc89cb0265051e01980b50cb204340a38ef6839f46c40a8410d811a00cc05a863508fa368c0f940bd843a0854a7e96f5213a3f6c28680bd021907163c583ba82a3023401986350c82054422d848722da17948bd96511236199c28e824f0f7205fc60696f10dee2afa018c6590bc61774019810b011a02d4320803082a300cc08580b506363bda0a6cbb103c61fe43098bb4806300c4323892711e503260bf8c0d01910236344808c82073bc47768eef1d0a1d1475740d79ede16d47b9408d811a093c34680b50066040c77b814d09123b440ff80d70ff20c5441b968a829b1a3404680b50066093c7608ed107822e9c5cf87a50f362e945d487f912be0c9a099c12f0a5902360818489006602d431a86670bba178c0a88103091218d43338033016a3bdc046883f03b2071405a80330d1a040c04686350912199c77b883f03aa05340da40d792620714041408d8c6a02d4019868d020612243338ec11dee035c099808d029a35541e081cf192a1e94649414d8bc617742448033016a05ec0a6857a811b122431a86670bc61774381904d0aea147404641338c6a02d4019868d020612243338ef70bc6177406b8133134e2a5c382904d11e504ce31a80b5006612243338ec11dee178c2ee87030ff24f0c826937f026601c447993f10292080c4b241038206093c01980b51dee07dc768893d1ddd075e3be92c88207035c01980b50206368c4594149995632443ce8ca88207040c31a8667090e035c3468033016a052433d895f03ae30c435881011dee07dc15341d782661fe477b834b036a0be41c5815f1dbe3bc4a628eef0eda3a6a0e3c0411325052605a80330c6a294423d80410292075c0f881c715b21fe423d8ef703aa06d41e682f906ea1adc8ef82339dde3a6c0b18eae829302d40198a5100823bdc0a48a8284070a0c4ae41f794463bb20f8c63503d2222445441d78c6a464483581fd0dce1a1a0dac1cf1da1052605a80330c6a1fe40f485c90d0e09cc1d781338fae59fc76841038cb6178c3468033016a04cc4af81030292213c32c8ef703b223ca0a4c0b50066178c4af81030c823bdc760867f0696073c768967f03ae06d40a44133816a00cc2f180d71dee04cc55441d596da2dbc3cc8b70826701049e189df251204cc8cf41cf84823b020d6c6cd097612dc29541038ff221ac081418d897a00da046c5e300821fe49e189df02660234012905081af1a34019810b01ae12248bd81f1031a19ec22d8927073227340ea418d816a00cc06b917b0216116c77b818d0066035c8bd84890c6a07c410287030ff2073c43586b10d661ba416794bf17e206cc0d781ac839f00cc8bd845b039d07c62f185dd0066035c8bd845b0912042c05a86350c82249c0188705209a11f2018c1e70ff221ac0184151924205366d1904c81af00cc31a80d703e2116c243916d2ca2199c12787b9029a1c1433d83992a6a1e248a8414d806607c422d863501ae1a342438667049e054405a8203202a3bdc5608083029a08340fb4203806602d45418ef683ff3bc42da8eec83ef39dc72f41f182a2035c0f880e18066042c33d80e083e30544019810b016a079e0c68ef683a319ec63041c9861607720a8c03302a2116c28e916c82a31fe406b80330d1a02d40a8895f0392093c3db83271da105468c780d70066042c34681d110d61acc0a8824f202a274c2ff81d59762)))) (q (q (ReplayFast.packedGroup 6 0x204220bce871dda006477f8711240d0d661ac864c880b064c1f9c16d03750fc6261959c858f0b1c55143ed8642406a1ddc5b10e910ec629c85331ea90ebe2d88533086244ca1d6c0591de90ea62488f2e839f073c77c8ed31dfe3a1c12e80412296081c12094692dc10e9e058899c873f3a9476d8f0d0dfa3c1a1cdc43324090e4e3f692de870309143694369886e10f47b1435f8b2243421add0d110a90d560bb952486a70164760434f8302569a1a5c05928823b021a4c70708550d1e01e816101624bd43ff8a4484e709cc145421d8a7a061410e434580b23a120e9c18503a50d0e000917c867f541474d433d8baa355c8f3432b8baa479c12c8327908222d40059510864708540b78549270a53f455a8191140d0c6e01d8259041a11043f142f9841a188c95b82e100e900de29780370a590bde94f885922dd0bd61f2820384064402179c43316a50bbe299955e806f12d401b4297852e3a1a16ac2d519750ba602c8ef282ab0df40aa42e1800e273a16fc20d0886507216ac9670b26483a167c87b000e4452166c05910fd0b2e99d957720510b160bb8acc856b268493042ad8e82059c4d642a789325c3c2b7415983220ca40ac429780ae3be46758e86803700bc00d42958b9a59ea142cd0313f2525a141c0591de10a0631d835e84e7081c8a5426f9dca0314745421da41e080e3f6830483f322f482541f79d4a07d678381631d7107ce2f594ee83e300ec21f945683df5c0c3c6872b08f907ae0348775091a16d443c81d926f621d412985eb2052167421641e78a660f940eec4990835076603485b509321dd4440887926f6232c43a85eb215210b4233859683ab016476f41cf88a253020e6d28b0b9a13342b98ea48393006477f40cf819e4dda0e3c0b10b810716438896a83871b94080415982da05620adc15b1df506b6082928a8357091c20b418da2b20c8a0aec4951965006e00d818c82a315340f541478e120fc2046c2e10119051624587ac826712244a0410b8bba17ea081c49b1881039e2448f6081bb190452940d98102508206bc7010989032622086d4817b0f9489540b58f2e1c7a046c2eb0db502163d68faf09363c82019c925035500c60188ed080331a2400c403182ca3aba015c77d01b223ba00cc0b50066006434685e5011a190404280310cbe28d42f280492ca227940f181e90622043414e89cd23b1006632080b50066021401880bd0eca023406b82a5003200ac064868d0289035e32080b50066021401880bd0eca1d3c046872d18621a3432f81b51dee2db45b8879f16cd02f605e80dd2362190405a8033010a00c405e809301ba195c046868d0e5a18d4085845b0cbe197406b892103b6043414e89cd028e152c07340dd8c8202d40198085006202f40ae80330c8202d40428031017a195c046868d012618d432e8921109e037406bc65f03c60ddc22740bd811a190405a8033010a00c406b868d0206010432b8133042a197c0a8837703e21c1405e41518cbe0a544de88d7135607c205ec0410ec21d441bb83cd08e602f2099c6570082197c32e8150820702d4019868d01ae19040428031011a1cb431a810b08b62ed449386571762184c5a58311202a0a744e681dd0ec21d447e8865d120254d432340d78c8202d4019808500620234396868d0192040c103865f01ae06d477b8ed103ee2db45b48ec10c22268c77640d78c8202d401980850062023434680d700820324081865f0ea20ddc61881f081af1cb432080850216116c5da86571762184c3858311053a27347e89312811b035c8b6918f0a3a190405a8033010a00c4377808d019218d477b85b902d25bc4323867b2a69035e04680d72362035c020868d011a032432080b500660214018865f0cba05440d680d70c8202d4019808500620324046868d0082197c32e815113b204cc3828168835b382c099c12f0265054631a81e303ca1bc456c802b03861b7c49a40d78192190405a8033010a035c01841478cbe1acc3b08983036a172c64c410d85ba0bb411040e78d9a54d42fb902f07964a14ac040d788b6042c5ce8ef70cbe039c06b89d91769035e3d58bae811b023434681470192190405a8033010a00c451a89d9139a49a40b48ef6811b190405a8033010a00c432f80b500660324046868d0c8202140188765028e27640da8ef7091218d43468641016a00cc04280310eca3b440a880d7021a0f04382867b13da54d47b041518fe63b02046c641016a00cc04280310cbe1a3432080b5006602140188147011a3bdc0a881b5035a190405a8033010a05720d6c9d90216116c4e68c9d191e49a43d08c9e82a302340a88641016a00cc042803102bb197415641518c8202d4019808500621d443b0868d011a051c4ec80c90c6a116c4e6926903ba072416e8317250a19744909007205e54d40d6408d8d1a02d4019808d036a3bdc7688ec107822d82046c641016a00cc0428031011a0e0477b8641016a00cc0428031028e27640b4898d0375023631a80b5006619040428031028e1a3432e8151025e032417c804103d2070c01587510ec2276456c847d0d9a057425b84bb0a5610bc046415193b2081c085845b139a49a45da8b9d17721e847d98f9d1cca3c940a6c03b1641051e32080b500660214018865f020603240248c2503c61fe43468147036a28d4024858e828f) (q (ReplayFast.packedGroup 6 0x14e422192cb094e4e2c5fd825f10f621e41078a5b222a438c8728beb02120fac1f483250d59035686388830fcd014e398847c8087091c77e401d801e428c0078457231e010c040800f003a0d3c06a86a0808742d4096805301fa003c0218081025e115c3f484ff06ca130c02c8ef11dde08cc3ee412d81fa0d4c00787cf01fa0b3402c8ef11d0a12a477940fd81fa42d477640fd825a03f4007812d1dfe17bc35084a31d0d04b66d585bf001e428c007801d069e020409680d51df504b67618019052e3bf207ec6a1003a003c2f2824f14a2063206ac043025e115c3f48781033a5bd495e87150259023e9c7860103fa103c175914480ab05844b0853d07d9014e047800e806f11b49e2401d801e010c860834f001e020422b812f0fd2428c02196d510560074047806100be2ad457781bf02fe064c0c8837f006d003e0078053042a072407e8055025e073c1398019001e0d3c1b49375140a58a406a40fd842a003c0e78369069e07248d895091d7a0f941398019010204bc7638ecb01fa3b143ac96ef2b463aa4b158e9481fb46c47638d8b0a6616c44c880fd1d2909ce00781c92d1e014a10ad58b0391074e11f906a8393003c75f834f001e073c10a8019064607243ac848928aa3aa421e86c91cfe3af40e98e9502c201642538ec110f2482c13941d38eb21224a2a8ea91cfe05e4ace90610986074c7634323839e003c21e821500321b247628059094e3b0443d885722de2292139cfb91d8d08560e7800f1cfe11e476441cf801e3b0a029cf6500b242d47b1400f80a6016400790b51dbd014e770800f80a6003c02e804112b20854040958b00ba2abc02c8da32359014e029800f018a006477f958b1dda46c4429834f298a07242f788c51da5003e0078053069e073c0e490b50861073e029834f0f2e003c1f28041039e09cc36486a104ee12243ac945506463a3c7408e7d0c5e10f44b088171036405c41a85312d1215d40bc84c325b239ea191c25900de04bc228914b040e10f498f8cd917ce220443c88251fba0a2c147809f06ae20c2139c063010201bc00c8a95096a09cc3538e8123ce18a445a8a3b200a001401e928f1cf60c8415c8e7c84e701042488259263e22044128272839f003c0e784bb0d41073e02994c5001e0064458805905d23ccc1f8833e801f014c743825901020d3c0078ed303923bf452190b50e21072600c81ce801f3a1c12c81c906463bf400c84890eb23bfca2a849d1d62258440d88150fd6230c259877304b2027c00781811e6a3bea191c2411b5601048f38629116a401411c914b06420c8c75841c99d0e0964776871114863bf44cd81c886bb1f9426194f283eb12341d441cf89121d64040824f28ce4dd44a58c8d22d2151c2a294810f861c0c9be415b8e6a2a7a08bd0a928ca33d202ac17b0ed60d3a029c0532b1601540ea815a80ab0d3c02980c50032015402e8081025e36cc0e7405580a6562ca62834f00a646c4062801902b632b402e8081025e01540208aaf12b2400410a811703ea45bc42e9017119621f493094ff1de107d63cb91b1010235fc74d8ea114fa17bc2d8853324c2489c0de81b7187a220443c82530f7e057c46588610ce635345a088fb2355045e77a8dc71e1a0e7c7528a7d075e569c0fa4055825e46c4040806f01864214103900101fa368c6db80551b8d03f6842821500ba2abcaa940558f2e16c4930887b110221e442b87cb10c217bc8d5809117da045c30e405381fa3b8c0ad80fd1d06105c774834f04ba016476f8d951b3204bc90584511dca16c49bb853319ba220443c8ead104a3f748618ff7241e3a64006805500a606040c495e1056e569c3158ecf02ce1f744d684c3099e131c29788d10f8223bc3e3835d2771105e0ad80fd1d06006477380591dbe482c2548ee481fb12f420b815b1d3e3a240978491098a3c1c12e80591dde482c781803d08a236b46d883e5069e10f498f945325ae21e42e885d7098613247ee82b70a5e483c42487b50f7609dc47c8cdb19a203f466c44c58032541478244bd882e056c25e80190d92131427787bd1cf513be36487bd1d4a097421e920b08a23a8413b85b119a1131602c8e9b298a34620b8c5b702e112f620b815b097a13147468e7b2a0a482c23d44c589221ef43bc8ea2897b016474d8e8517fa3bca218c05908623bca20bc417140a0d3a20bc41702b6430c25dc05900321b247428ed11dea1d1c98f4417807e056c86084b9007e430420b44b980b23bba25bc5391d6912d61218fa6882f105c0ad442b8bea1a1a20bc0591da2016472088b100b21d0c7794027a206009a0adc15b0f2e0d3e35280190d45056e770842b003204bc040815b00ba3c046d581cf80822abc4ac821514fa4804913415b87ca10ac00c812f1e023be47438eff04ba127420b920b1df6073c2998cd723763a1c0ad834f013d10ae3508ee1096a1a94875920b07ca3bf42158eed1df23ac424b85d50b4112d685a8efd08563bb477c8efb1dc20f9c24b85332ab5128e8c7842f11b5119e2b28fb708ce4e7c251447b89221234745447989220164a8288a51d8111ce2ea89468863531402c8b3d1d0910ae2af8e8681ab01647b18f711e8e3ce406a88fd07b63af21e6c3d5079a0bc21f8c4a710f6215c2ea871907f21cd41f84423884e4e5c563442187ce125ca75441b8baa) (ReplayFast.packedGroup 6 0x7a4b6f8e351c6638943a08165135907a67148e351c660ab4711414f893e006471b407b8096472202dc0811c42016c719866900d5016e247937710f23f7413193cb23d100de658814e803f03f402d803700f6020400f82bd03d1014e397805283d3112499d84f5292e17aca0d86690aae413c129818d03d208cc2d88f0a846723b40c09359091e08ca0c6d04f26b2024c354868103190af627483c502620af2170c38505830c340df427380d2024c99d842d0d52409c34086c72dfe11f40608403006908ce7858eb711423a8a0f4d579119607a20ecd377110221e4465887505c613d40c8418dadfe466a0a7c4870bc2063200fc069012619a42ab934f078a4d64a56904f07ba40ac1298449292e011c606817f1ba2007c76e8ed703b21b82023c449008e13a44fc840c803f2c7458d82db029e0cec1a08b1916560b0400f824b0e4a1dba112c9f9085907a644087e6806f00dc03d8225091e0354740874114920e0445d8e7d1ffa579474586d702be059c5618e7a806f089401b807a80d711245448505223e32c400b806d22ce17f420586c108da28242d3819d0f1e56fc08f8ad0806f112431186410cd203546bb8443009209241198e9104e63a2c544911f272e01b4035916703d207941e58037081509ce2d88a932c9908ce334849f0f2e1a72112c07b0892463c068c0d51d1901ee040822504e601ec068924f08720f9c311964d1dae500451f8a4881a33b4422180d1249e3bc2068c45524c101ee112808104e6188c03d924f08720f9cb268db70e3a0a5c25b407b810208941398623091e110c6d1924f052e3bc41d885b124c248d443d889514b601ec400810907d200441f580071d5e16c46d08d9d07ae0ce42ab824909e23a6c119913f21c215acb8a831f064a1cd41c388d10566213453a8d4301a10a5e1eb818f2c525ca408f94ad004650ba139c273052e493c21c818b0d2e05c214bc439031616c452342739de6110c9278ef124c221e443a8881119614cc2d8848f0c5e1a5c77b8775215248f42cd42618a9e523c7e9922e844b016406a8e84831b469c1cb405b81fa016c040818d04c209cc9a783c51e1a1234476818126b23ae411283811d4a3b6c13dc1232c0d09ce51e8ef50c5210e44b44261875a4d3c78688ed03024d641e282191e223ae42ac8225057e3a92112c5b1091a228427a8994832312342d8944c831b02049ce90cb2466063c0c88443031a3bc46db8eb5091602cc1c082491dad0636865818f273a12342d8853324c221ec43c889514b60634124822506e259a4768422594923aaa0c6d0cb031e029c9ce8891031a368c6c18621298d08563a082148323432c0c79233273a127c00c8ef31d6e36fc785848b087202cc2d882490d223b6446c8f1280b703f414b805b0092016477a804d0922112422184a710f23f7404d818103223c34544911f044a28220c8c19100b2098477a422580da459c13d419180b23bd4b688f10819708d42248cb080b7127c00c822501963c2c2d8849f00320164779804d09220204221926110f621e443e88951fba23fc97f809b262e097c0c081871d6e094c6de8db908920b4c76c81911e260f8469182fd00b60f220c8c73d11ca06447514261889212442218272832343ec29892ed2d42221a065c0810d22110c24884a710f23f7443d889500b206447788ef7262e5c5442d86291d5e0b841308bfb01963a6a0c8c1710886124425388791fba21ec52d88950892064419f87390c520c8a19fcf0f262e3aea191c6490b9a29e42618183096e159a0c8c4490922013422184a710f23f7404d8181093e00642ab82d30ee2110c248862903223b5c76e964d0e722a82169c449196205b416985df0bce461452c858b2cb90b4e2248049293a102c071846d02b1089624f801900b202041128ef31b7e08d205dc58b017e43b405d42258102089205dc2490a9e056405d942c844b12440268443094e21e47ee809b030221ec4008a5b259601643489563046a3bdc39c862903221934768822507ae13c474d803921c22fec757810f2b490a5e07e82971d1e127c00c8e8c852f0a5c74742cf8492571a166c7390ff50a5e02c80811d0a35dc2248443046a11ec7458273894e14cc43d8929222908d62248b4d0a0a447c4cb85f5023e08d4a05426180b2368c24883a103223b420e4c539091e18bcb6e87e5100221b400893a2831b02cc13692ea8317500478d94a681fb062c04080fd1c560984741804d0392063477441c989220724767426180b23b7c1308ee9091e3b3c1e2935911da0f7415f8ead065e29fc4b586d304963b9a130c059273a3b7a10ac44308cd07f61258069078a459482783dd0432048c15f89f9063a26dca4b41cf81aa3ba20c6c4910319072624f80191dce0646221846a831703f402c8249093e38ac76f94b707ae05dcb0e87271a1204b47568e830a721244026818b00323ba40c6c26324d61f9a0c5c44309223b9c20e8207094e0b3c9c5412da6b24f8c82740fd810238ac07e8ee90c5e04b406a8e82825b493c77285b11266273a07ec0591dbe3a649ce8e8301fa04d402c8edf273a3a0c248804d093e006477380391b2a366422192cb094e4e2c5fd825f04c221ec43c820f022222547ee82d301361a444078eeb0316216c065971481fb124424f80191dce18a474c80391b2a36642ab8ead080e))) (q (ReplayFast.packedGroup 6 0x11c00c801f0076040409b8e852b7a0ba209bc49f003200ec21f81371d1a1244af28505275a3adc867818123c23c4c2db88d90ad2515c0a68ed92b823a8a09bd54308c21244166935c8203127c0238019003e00ec74495bd1e0903d6a348ef0808f020400f804701ea040409b8059087e07b477a934f26b20f144768cad1e1a3ae40c085b12c5e1a5c78a80f311b23b6a0f6c0f50102007c0238101026e016421f83e5249e07b4ab28ef083db493c125848f012600ec21f94af00d20f140fe94ad07ba086434b94530f264a2c2e684cd293a078c2278ea70ff22a0a09bc43f1e220164779934f01be3c2a080cf0700b23bbc1f2862f047a21e4a2840f58202007c78386c91d1e37040268dc5087e129c0a6813710f64eb4181820910ae433c97f81ed01ea16f2080c01f0202016411a8e848203011c00f82b9087e0f9408080d52aca3a2a080c48f07ca57940808e7d246e5142080c505091e0344125803b087e515c945814d026e17342618207021e078c29486eb0d2e04021a2c18121fd0ae611a8e88852f06040879300846b013424782631449011e00f8081046a011c01d843f07ca01647778ef51b46123c446928b1d5e133414b8bbf1d3508d600f82352a864d3c656423da69e4d6478195871d6508d600f80478d92550a00fc047003e3afa01bc0370845007e023834b003d05160bd84a0803f011c00f8ec4808f011c7158047028a053a0e7c62f2bc50516023801f02735104718409f84c6188c248926524de21ec43c800b102a3f7495b823d0272027a023c047003e051477181cf093e006477384fb273a48cc7568edf16ca3b9429e83e7091618a491a85b50d223baa0e7c01f008e051402c8edf1d0612446cd8ee30886129c43c8fdd219e06048588ee5262e3ab415c816f1d3200e484d8bfa828b05140e7939d093e00648698017014e1214270932d139208d423b863d249615d40bd86ed0d221da211ad28321961214136809324f61a1c34888e2839f127c00c8f05273a432c9198eef031e3c0c1f3848b08723acc29e8629246a16d40e7414581020d2411a837f028a0d14a0984e100b23bc475793171fba21e41c28e9b01622e640b08ed125fa3bdc2218cf4870b2a0421784a686ff138424f801905d212148ee84a10e6a05ec1a2849100b23b44314824508864f3425343498102510411a42d39d2e551c753423589723a240268491093e00642218f05094e21e47ee809b030218a443d8a5b1b6608d478193171d660b4c76a82450c9a1cec0e7c6911e11011e00f8081008e0d240e7436989120da21b8c17b196d0d261a48ee286d3024c2a186df08fa18dc28289fd26a226121a4cee906d23b9c24483491dca0dfc76f8c8506e10dfe6cd80a31d5a14f41e2904f11da0f740988253030240d4232862f1d323b3c05883210286201c46590a906e31a5c77543498126150c4df834886d3123c6cd862306923b940518ead0a7a505c76f83c511da0f740989035037e11941c488271d9e11a4190891e86934d3c5998edf0ee605720e7c0470207073c74140af89ca176c0bc95a31aca25cc092924b043e1fe429480e72302107ca9a4047803e040c0238081069245ec1d680810692121427684dd249e1384a098fed260e10bc2ef80af1de636fc7518f0b1d6e18bca0085ef07ce014482680390a7a02c4431886921b637cc00a815f044608b440e40af89c23fb4217849f0102493c31180af06d250040c5815d10c6161490d43698c4636dc26d9400815f121427093070bbe3fb4a098081249e13742768da31de23a6c757904d24ae14f46f988b502be05ec7ec905b015d0d9629e871c86933bbc7838349249e3c0c34b8c851e110d26a008867119610e4782818b0c465aec0ae825328ea3c0c2c2871c808f011c08142bd891e546a142c4490509011e034809326b2413c0248449008e108a081c103068a016406a8ef482070af408142fd8326533a081c01f0102040c25c82fd068a016477a8da31de2188c27094131d5e4c5c3f2833f94b6495a17ec4b900b245ec7794103803e0cfca20844903ea3a247838f03009a188c0818f090eea5c32081c6230f2e0f84221804d1b5a36c4253926f10f23f748369317030e3accb6f8e9f00724e2c17e8a670206348a1a0c70906910cfeb6894411e090986a1682608677152c02dc049261243b4288840a803f007c02d8352864b2204465861680b7016c00f8ebe864705ac535430d9d9607ac76342e38aae2cc474a42ad87b61d341c542738eae4c5a02dc01f04e60ab402d42bd810201aa156c5330b62123424f80191d924ddc43d8933222909ceb688191893e1a8202dc08100d63b1a00fc01f00b6053a0c6ce291c4a0e0471a414f80b238b207eca1f086e3e2a02dc0fd003e016c9ce808101fa007c02d8557269e0f149ac904f11da0b6c0c0814f057a09cc27a818d1c9a39d44608e52831b4d3c9ac88ed0302155c1e2814f057a413c16d827309ea123c0c6823304a61124a4b85eb2af2231c44e81911c6508ce7398e51116e392a0c6c557269e063459a414fa6b20f742ab814f02fe462a0f4c899117a29220a7d04f008f1124023949681971d9c196838480b7020402d80cb029e38dc7108e3503d201ac71941e981021244299937710f23f74868800d22fa026c712818105a5032e0a781e900d7032c03541e99c52) (q (ReplayFast.packedGroup 6 0x65c0a680ab008e007c21e8e251c6614f4246832107ca07fc71a82450c5211a410481fc83ff38cc29e848d07ca127c00c8e370c5e48d42da86971c71065e0a681ff032e05bc0c982fd1fa62cdc2d6924d28aa1454acf81b883ff011c7144197803e065c02381fe8413568c6b290350e6a0acc1de884706c507fe1228e25064218a451d96611ffd065e0a680ab008e020471a814f0496127c00c84890a862b5434b9249216214140ce81970c0e585c3c790610c721b7c0d786670042089415141fd9c4a0584711418d8c5243443274187848a18a401e8a3a829b0534023801f1c62061c091818d1c6611ec0f6c5b10a6610f40e4d5691c69063600f80470156048c71483f5093e4d6471a8e3304f20bdc5df8e22830f011c055814d010238c40c38e33091a06320c3d24f1c4212440c6414d8156011c00f843d030e053471841c79cea56b4b1841878246127c00c8e311c5238dc71281650a721a5c9d08e3881bf037c719414d9c66127c00c80df1c6d048e02c95e51c59035629c80d4815f18a45ff40ab808e389a039c1871665011e24f8047069e01cc023849f003e02ac062803b087e0fd40a680af2516130c97e8ebd03921efc0f68123093e03140e341eda06a01ca0e4c49f018a56742bc81c782de3b1c7648e7f1d2a0d1c754418982f204949d3414d80e6011c05581910afa14141a940ab808e0624039801f0156127c00c86a3038e12243ac94551d8e3a5473f814d1d51071e24f80192e261a8a055c04700b23b04023849f00323b2c023849f00320624039801f087e07b40e4849f003202ac01d843f2b6a12243ac945507ca4bf410f8ebd02be3b1c75481c71d2907b6023849f003206240558073003e00ec21f818b03933b34186926483171d64ada959c8313127c00c80471d9601cc02c804703123b0424781fd1cfd0626023807300b2127c5998ec1030f0064b4e83b704ea0804439414d807610fc98b80b1030a1f945cc9611260102be24f8491091a0f42039c04700e6127c1a74073803e011c0578073093e006421f8ec51d96037c76340ab891e12347bf40a38a0a5a7443985ad040225d2039c073015e011c0cd8059093e006476080690a0a5a742d6842d0f0a2af2039c0af008e007c05583db14be39fc21f807302da028a055c0ab1cfe3af421f8ec51d8e16c4299827326662644754818106463a52055c0591d8210fc0558e7f1d7a3b14af2849f00323b2c0e48ea8815f011c057801e824701cc73f40af893e0314764803b2b7a39fa055c3db080a297c051cec51d5223f474a407383760a5c0df404780e6011c00f80810156127c00c80af075a127c00c924f07ca0fd40578853087e116c34b84890bb6028c09196212011048e06480510316500c2da88631d7614f490d40c9893e3bdc0ff8eaf0c5e0e72051c03b087e0f947878ea11de236dc0648cf70c5e01440c585ef01461e7c125886710d2436c75a87cb016218643e6822319390326778862f02b903061349280815f127c00c924f087e1a5c0578cad007607c494584c30b9a127c00c8cad094e21e4244809303de0f949ac83c507ba356c125821903c623bc0b48f0f1e2a520c75d40ab80e6011c00f80810156030417480c107ca048c246814d030e13ec3488fcf019221542da94fb1d75061e1f28dc70c523f3c051885529423ae20a6c14d014645346d1414d8c4645341f295731d5d048e01d8ef11b6e45347868629096228ea060c0c1015e01a4a5783e529224e741e294ad11da0af416c83dd023e06040df815f1e163a8c75b8f110c5e3d7a06ac3e523325142068c17b295e32da060c0af00d252bc1f29491273a0f14a5688ed195a0b641ee811f030206fc232815f01823a943148eb91ebe3c32060c03b087e188c06080d122ea3aaa068c3e52ae503068ba8ed6815f139403494af078a52b40bc812305b225c2055c9fb00e701cc023801f010202ac7458d771aea35c423d803b087e0f9424f81ed1d1a00642448e8f0d2e3a4467a87750b6a21ec43c818b10ae21d474283fb07fa02bc26185d11cf6493473e853d056e49e42cd84d11116233a05cc53d252d02ae039847b008e007c01d843f093e02ac00c848901aa3c3405c8eb92b6a4932055c01f008e01cc01d847b01820344026843f07ca08246dc8f0b1b7a02e49d68eb7219e4bfc265825f0312061c75186911e2633d443d814d03e24a2c055820f0ba213443e34209803e01cc0f640d1a5b63c42060d65501a101ce0398047003e00ec21f849f01823a3400c84890d920164742928b09864d4492490b10c0e4772038c78f2c2e01c436f40c180e6011c24f805901aa030424881fda75a24e2060cef500320ba2039c0470412007c040805900e635dc7478e852b0a18a42ea8fcf24e607f442e823f048a22f4740864902f60f5c39a94b30af252dc348906105763a443fc8471238e1ea43d28d2f2162579426a8917032e0302104d655003d04de431928c820306044974073ada6007a023c01f008e01cc9198101273a04da0fec03b087e11ca09bc059093e006421f8ef1091a14cc930887b28be3bca080c49f003200ec782953f1e0501ce24f80470032007c01d843f020204dc0f68e8d1e1602e42d892611d6e01cc43d810f10ae0fec8b784c32b723a8a0f6c47b2a8504de23d849f008e006400f803b25b63c12080c059093e) (ReplayFast.packedGroup 6 0x1f9c01c938b10fa3a1447f80932c8e26c436f804b22a2023c08540cf806e00240ea4037819e00dc71a40a3814638ca067c0372da200247154047841a011a064c53303b900de004801f006e032437d8e8c81935b440644037819200dc22488e8806f00dc004801f093e09fc35040378192127c00c822b0092112499d85030ef6121c0348093006e102a064c0091dce0024064849f0032040a064c0091dce002424f80191dd203242218009003e096c24780691dca0834932888103d620944658eeb051e0a2ca6584b3077a09042f587731d9e525c216875b2a310326247806928fa0c94253409f8516094c165404780722c7a019c4a710f6215c1f2896e8013002421e809f167a011a004c033001238d2023c0090066127c04f827f018a3882019c03b008e2e4c064402f82f240d42728125008a25cc07581b7203a00bc1d580328193011c064803b087e559a064c009008e127c13f89d6809f029400b85d88013016402780091c59013e24f80190012013c71b4073848218bc05c404f887a0024027807328ce38cc04f848f24ca21e47ee80c91c42097440591b500023894105928a81934994004804f00e6519c7198489091e07ac71c92fd12965884261854702fa06b2039c43d00e5028e7118e291c4a07f49624073813e00240398e210e9638a2039c43d0012127c04f827f009e01cc7198e290912499443d81eb102a38e43ac945512c23892027c0091c62013c0678e32809f10f400483e51c62499443d848f10ae45bc7119243129d00260238009009e016401d843f093e00641f28ef5091e4a2c26180a3044e4bf4a3380c91de1028e21f849f0032016477a92651102232c412848f03e209fc0da80d4809f011c02c80091dde10fc24f80191dea123c01d928b099a3a6c932887b03e2173443c804f0ae63b42027c0f51d36205492189611d5d0026004804f02a5002606880a30012127c00c8cad0eca00ec21f8cae81a352bc00486410456127c00c8368814752bc00486410456127c00c80a306d232b2051c04f093e006476d804700120904a57803b087e190411583e52516129c261887b10f2028c75283691e1a034478a820d129103464008f8f043e14c42a4815f10da3ae49ef82311025028e21f8047094e2204412804f093e006476d824101463cac78a40a3801200ec21f818a809f10fc023926510f600ec247928b0986002413f849f00320f94317886d0a623e3c3514009808e013c091804f008e377c744843f008e123c01d928b099a130c932887b1bbe002402783e51cf6521c4a68e7c8013013c0048117008e377c2e9404f893e00640278f07008e013c06f8009047e09fc21f849f0032034475284cd014606b2068c49f01a1013e0ac843f008e499443d88570076037c004823f06aa3a7c21f803b091e4a2c6d68db124ca21f447f8881119607c443c83e50c2e3c0c2e88f8713620444089804f056e13443e387770965056621f803b24ca21ec42b80df001208fc1aa843f0076123c94584cd1102232c43c861728d23a8206fc0df0012045e023849f0032090476d40df81be011c00482411da9037e0238009087e499443c824101be51a476b40098012045c0a9c047024700ec24f801917263a3a004c009022e011c13f849f00323c1c09180a3995a066c0514123893e006401d843f039a07c2004c117008e048c034827f093e006476d8009255a32b2004c49f003200ec21f84a7251621ec43e84c3099a200447f8ea5024a01148778eb9274600244d84123893e00647834117808e10fc247926503e2220441288cb01a9037e21f92651102232c24780690a0a24ec21640d584b65374a6540d1803205dc09282c32b8e15cc07685c31371027e04f8047029d02ae248848d1c79027e08b80ab008e007c040809f01a2127c00c93591c42037c71880d503fd037e248812303da38ca068c43d01a24d640b683e51ac61b2471b8e3524ca5354124887b0a62215c9c281591536585c0828e23035a515c8b784c30b9a0dbc71840d1887a588406840d589960412068ce311c6e048c06f409f803e10f424f8081003e011c055811701aa027c00c80d11c4a388424881531c6614f40e485b50d2238e20a9c047093e020400f80ab022e0354068809f0032388424890b103fe06040009239094d027e21e80d102a638947108e37013e38d20a9c17b0eca519c1268697087a07d4712815310f621e442b8fdd252638841a18e3282a751442528e750b6a39e2068c069209e582c13280d081ab02ac023801f01aa4e74718843d093e00641f28e251c4238d429c849129b5035608b80ab008e007c1f2808101aa38c40a98197085e071c7128e210d9238dc71a853904c6188cabd911e838f38cc7128e211c6e098c66e41539c62024c9a794af00d223b41e2960b1c6606042468153085e4cec27a827b0466076471b415384920864a4e82bb02a61734a1d810527c1035608b80ab008e007c04081c71c4a38c436480d51c6d071e9a783c50d2e580c73b843d020a071c082848f094a21ec42b95f307f9071e73781f7038d07fe71095bd1c69065e1f28e251c6e223471a414da3da426208bc0ab008e007c0a6819703fe045c7148e35048a18a426581051475045e21e8489201215240b79689093e00647198e211c6e38e43178263022d07fe02381ff1c51082613191b483ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1a44789873d0b620f94930964d10f6220443c86310c66215c44f886101224c8c2bf84f709f217c446887c70e1a0efc3d7402780820bc409582bf0a3a009a061c00f1e0a3b6406a80c302ce0ebc07b8f0a81eb001c007822b1b7e127c10d80412bb225648508ef301aa10f4097968f1d1a3b641d281bf037a3a8c0af816f030200f475b80b1064204ec401901710ca0ff41fd93230b9a130c27a932f20d60c0429440d5800e127c080800f003e001c02c8f992bb23daa057d0052419003e003849f010200740848103000e04bc85b8023211610bc02090c10436127c07a968f001e11ec1f2801f0baa035405784191b220444261810d07f1044600f849f1b22001ca23942902be044461482b48223547c75940d58baa001c09790b700c20094010908b085e0104860801f093e00f406a83fd1b22405c222824907ae4eec43e92611b660ed483940af8baa02bc74f410d90ba22f410841098206001ca1f849f01ea5a3c007802f211610bc2ea81090f2e33d443d8a5b10ae53c41694109800e50fc24f80f5003e01048608d91030e007c00380412182127ca1f8d9101ea5a3c007802f08f60f9475390a502be05bca8f8e928207003c003804121820a0a057c533015d03d624f800701ea040613f801c81eb001c00f8ebf0082086c02c914b1dbd003e24f8007001e007206ac5d5007a18a4122908e80670edc59b400f80b2001c0409159001e035410b920b085e03d40198eee81ef001c0978081003e471485090732d8206fa07ac48b1c7d03ae09096b122150356003920b01a9037e124821b22b20b6416b83d322e101fe324954f07fd009e18e910a801f001c90580272b0a150c56a801f093e001c00780810082047410d89f112b2008c850807f287e1a4483992a5037e36440c0815f01aa037c39d82450baa03ac328803d116a3a4c7ec9005047503ae2ea951325e9037e0c38ea681ab007c0ea40d185ce4f52013c49f0d3a001c00f849f001e50fc3cb8007003e127c00780410436256401192a5074a46c46c8802701a2061c75240d1803e127c003800f2362086c1d2804112b2008c9528797004e10f42ea83e100c243f40ce827d054608fc8f894ed007a3a6a013c01f093e364476f8d991b2a3a0c7748e991d5a10dc0134031966e00c2055c3d72d8605dc090819d22e6008c093409f891e03f2013c8db0be6098c058862307ce123c0b0824508d20c849ef853f0a8208e445a881710322054adb952b10ca201446186d9264604ec013909880f3456400e405b893e0074003403784c619c200fc007093e0026406801c800f0024003801f1c5500c62d585ad0a9600c200fc01f000e053a00fc007006e002400f805b00f202ac71080d11c62027c68140d180f2001c02d8e331c42002400f84a9006d03367ee82d4813f173412c83271fd501e60038d5f00d5016e0038139283601e433480071c6612346ae8d61006e002400f85b126ee21ec440887914b6209443a82431fd6016c30a842f013d016e01b8009003e4ddc43d881514b614cc2d8848d048618a47f5904b29b6448c08485cf0e6e004c1f4823711a2094c12b88f72052351c0804007801201640038edf000e002400f805b0df63a0a02dc0070012110c00f820d006e09fc320805b00f20334772848d094e21f447f87d515fa094c4a88ead0a7a0b7ca6d40cdad3a21cc342924880f3002400f827f006e19040c8405b800e0024221801f041a36546cc803704fe1904771805b1dca12349bb85b10a6621ec440887910fa2004412887511fe01e43ea8afd0522094c1ca82ff205225440c08ead0b3244fc07b81150fea09543e8405b800e0024771805b11563ba202dc097000e0024221801f006e09fc320849f01a209bcb4e887304a617acaf440318a9a016a003c009003e001c06680590df63a12003c4430012007c0668059006e001c778848d094e21ec52d8031188e42aa018c009003e110c01b8059019a001c778848d094e21f447f8eef0b6214cc12180311d363d044d8800d29b500c677784f12dbe3b44018821481a314cc2218009003e00dc24684a710fa23fc17c8878800f002400f8059019a110c04980370c82127c0038eef090a13842a1857724f6188406884a702f622c2068cd9f1b460cfc43d40078012007c02c80cd1b3e368c221820d006e001c77a824302a2066c068888110fa209447f828b04a65604011804b00ca019c03a80391d3613c4a9b84e91da204ac984856305e22cdc3c18ef681a3002402c80cd000e3bd40cd81511b3e368c221842909563bdc571833b23c1001e004801f00b2110c106803724ca21ec43c887d14b623fca7080071da23abc7238e9b1e8211d44d840cd8012007c13f80370c82127c106844308922d2c04086a1069e273414e810d169a1e5c7f680e320420f2c532831116162e0c5da8b9d05f64d2c06688dd1756258c27384fd27de2edc19c8ce32c6d033e06788be800f123c01b86230012007c29c855d256e001c4d840cf86422072047c0172b0100de02c808f006e38b2047c059011e00dc779408f811e45ec067408f893e006401b808f10a6033c8c7842f22da130c2f2848700b208acb288eef1b463bc474d915303060eec39a93cf1da1023e24f801900b200dc77a80cf231e10bc8b68049090e127c00c8009003e016401b822b2ca214446d18e9b041a) (q (ReplayFast.packedGroup 6 0x1104b7d86931d824a8c27a92a11d520b8c29c94ab0a7606048f0883a81fb03f4126827a81fb3f3c42a88611fba217445e96fb010200ec1f2804d0d263b047628d8b254609bc27a8ea9212e02c40c086290f8a4b7c1118ffe8137092c05e809b02861414af284412df608ac07e853902c652ac20d81810e724784766422b8456262c091422b8baa45bc42e88bd0aae1ce4115865102fa19120a1c0bd0496026c14780f681370a4408b95e500760f9402690b103023f3c42a8fdd1fb2048c05887c5009a026c974845f045a050a148c06f16ca03dc08b854326ce55120d0c1a127f90a3e21a916f10aa218495184f5092e01341f28629256909ce9098fe3237a2694967424b849602f41398282851b18a41154283adf63b1a139c69304e5092e13980bd049609ec140c53309360f9413c427badf61a4c762427986b63f3a139c111049602f424d83e51f9e215408b853321a1092e05e96fb017a092c3498ec70102362c7e7826f10aa0abc754424b8496020405e80eb022203dc7e7885501be126c1f286292942048c260816f05023f3c42a849b07ca18a4a50812321a214c40b793850982217445e85d501be1a447ff82110c9208fc0b8873507ae563ca598c8d09c60aec4af832d0d9a57dc215424b817a092c3498ec7092e02041f28d8b1f9e215413794fb1d5109be240809528aa493411289091351092e05e83e502223f3c42a886125463f7424b835f20d902f605e824b1c55099645a822a849702f471a8265017a092c0828e2d1896389a132c693024e02f605e810701e9097e2ea8ab8817b041c05e42578e2a14ba05ec01d04ae092c09c810901ee045c01e84970c52097c08894c50baa0ff405e885d10aa048c45e886104564c8c08e84f512ad097e07b941910aa53148b7425782720424125803d298a17541fe885d117a0844a1f8170849b113480f8021090249242a188f28497092c12b810704be38ac7118e35049a389a12fc257020e38ac1258257020e11347188e351c4e120412f8e33203e150c924802111e5097e24d832a84af092c12ac01d024d093631482430baa4422125c6932bb2049a123c16504b24f7a11ec04d047508c612182308477083411c40bb8326020405d41f983f2226211cc243276108de675811684630964118423589022412119cec51d823aa42108ebc84630a2c410881f104620547ee88ff280e4b3a115c7390c9108a610689c6844f0f949124225812a152423e41cb839611f210fc2471c51086e71596fd1dc90866106824316a1085ea2f8138819b226c0664215a1da1172107d7011dbd082e1238b5a83ff097431189670c9a4ee41468d4510964f9a066c49d01990186244806083eb0f5417041f188665472007c433001d07b613f84b483d71254a7f40e18a960382046c2d90119006e014801a838f071c49041dd8d1600620ecc495118907560248408839b3b3ca758eac83930e040b840bb8a9e02eca1641c7890600620dac03b0882343a0d6c2eb0bfa4b320c8c5d514b6215c0c895ce832f47b4b5d419187f21cd4ad54043952207bc6a04007800e010a0c5c0070451052e003814a830f001c7ad4183800e0e8a0bec0071a0d05c60038ed282b3001c6d34153800e36920a7c0071dfd04ee0038da88273001c77e412f800e380a095c0071c25049e0038e2e8247001c758411d800e3c0208bc0071df104560038e0c8227001c7de4111800e3bea086c0071f3d04260038e9c8207001c6f04101800e3d6207ec0071e9103de0038eec81eb001c77040eb800e3b0a06fc0071b5503660038f2681ab001c74340c39a8227bc69f409f9dd63afc1e08ece81231754048405984c60162048c3e50c463f3c42e8855117a20ccae785312ba5018604a854901b2515202fc53d030a44a400380b1027a050c0b0831f28e23b4a02dc00702be05bc75880b1030a44a45224059893a1f9446180a12132009e0c087731e69003e2ea9632800f127c0038101093e001c03c800f1cfe003c00380592bb23a1200fd4af1b45003e24f80070202016c24f800f00323b2c00f805b093e003c00c8ee9087a092c003821b1b8e010424886970122256478a8f07004a16dc0f0948d1d4a0afc013405b80b6003c00380410436092caec89590d2e00940f0805f00c20afc01384911b46372c2db80fc804f003c320822b000e428401382a280c3003c00395d904361a5c845842f003e127c00c804112b2017c0308557025e1904115809f02e2471407b90a101be4a64885409f8922523407e8e9a80c3007c76f8eeb0b6e027a02fc00f000e086c02095d912b2422c217804b092219041158061012236cc131805f1ddd024600780070436092c24f8019008257644ac906b0bc6173401281e1211610bcb29810b00961244320822b09120e94a1f91a514820b7415190730cae413412981810aea0d740504061801e001c845842f00961244320822b003e098c6cd8edf00bf42849d2907310d206043ca4027800e003c320822b007e03aa007c05b004e0924003821b00820354007822b1b7e11141eb88df1d4600f4aec943f1de6256478282d100460084012805f1d6e50bc9dd81fa804f003c76c800700b6086c020849f01aa5a3c1158db91b7a36fc74684912bb204bc845843d1de62564011806100be428407a8f0501863a8c013839125323c2c2d880fd1e22) (ReplayFast.packedGroup 6 0x31ea2d84330ea9018e040845100c6443c1a090ba810b274caa8401d81260d32005c20d001600146b5400b84b608341458d6b1046002c48340038006422400e402b9e0602ec762401d803204e4042802b003a000c0ac80eb024e01ac026821901ed02ee24d823c813b13c40b8402b80060204042806b0056048c07b84970176045c071802b0246000c042808100d603dc05d8117092e07241eb802b024604240588003010a020403580f700ae02ec0be81170a72125c1f3862910ee202409e818120e6027409340bb8032121427091dd028a13b43488769023a16e44aa40858006031c01581170246044424d80e3000602148a18127022200ac09180c7021205f45c740858176000c04280c70056045c09180e389e2072205dc0c7005602ec08b40c78006020426e80030212510401580030246044404080f72146049c21d80b1030a037c27084850c16229c514817102be17ac3b1924b09a502ee084812302223f5c07b402b80560074063854f2bca000cb6f810901d603dc07781268057031c95084f50326153c57c811b2bca160400196df026a27ac09d8153021203dc0938039005610bc99188690fc21fb4139402b8326153c2d587872542140457c811b03423f9c05d90ed2c2e3f4cb11928700560742063c0190272031c00e80032826044408b80eb2dfa049a063c691018d032e91d9445023d031e0018081018e03dc08e81112826045c39c84490c5204a4065815f02da5c540f481708197504cb6f801901961dc40a5899e81971124a0983d70196038ca17832904d6575c01180f0819709241eb949d0576179c06594b2825316cc39c85330936026c14a9246818f006409c8129018e015c0888ceb01d5031e09481110d22000cb6f8109101a049c01c8533092e0f9c08e8739018e062e3149252818f047439c85b30a66015c24b83e70c5244548688877248e1f944498fe32e2a088c06387cc8253000ca0981168237153cafe40ef807208c204ec039016218a488a886f10ee1f943e48809013a08b440940ad8fda08ea055d0c3024d006e22c8129007e1394ac893c70ff2006c0774099820e0072042c097092e0212001c11b0156026409281dd0d1e000c22685052816447c80f852d149e13ac44287f9265d000e055868f03ba062c04c811b0372490c2c08107015a000c0c68ee71dbe3b8c1f38497039906360a1849725e6085c7648f131db207b42b640039c5638d47138d5d043e38a47168e251c620f94b6385d50ca2059424b84330a7222d445c88ad1fb2218441990172646189431383fd01ae000c89340ad815607740c580990236041c0c680ad1dce3afc1148ede815b049420c80ad2a42130c97983e50076050c21a915d07f6215443092a309ea125c7ee8fe3045e4ad20c6c18d1c55085eb7d8232837305e427287b2831b08ac71a411b823606340ee8ee6831b0264022811b031602ac0ee8107024a3c2c7648e35093600ec10684412272061475b96e521dd046e04c80ab031a041c0c58ebf023619040dc821a831b046c320818b0156041c04c81b9042e06340ebc2810505063608386410372085c1f28e331c4e087c714849b0a6617543a0818c837305e46b284e50902568c1648f1d125a1a3c3b4411b813202ac0c5811b1d7e041c092930f0435046e04c8641031602ac0838125012e548498784c3042e08dc09284190562008c08d82c329a205dc1638107089a32c48078b4d110a0f340eb81b91376088211bc3e50c8208ac01d82830286126c299843506b60fea115ce2705e638b210bc22b1c61084e7198ceb1c4d062e34980ab8156007400c80f501d604e4b7d81268157026410b92430246037c00c813901ea049402286290426045c29c80ab024e08dc0b8818b048a0c8440e885f049508de040817707ae046c16781b9033a585a055d2430246037c040920b015603dc21081708427011409281791aca561427289f104e225c40118267042640c434887f90bf2116c2974217842e007400c8099012e04440758139024e01340178236842f03d41f2809904ca085c093804d0246006409c89890221085e08881230a7a126c00c803f218203dc10b80570fca45f2137c3e51311099608880df0132099409384cb022e006409c8d0902e21d041f2853302d6126c00c8139024a011487784c30c52445492387e50b6641b41a2811c84cb05ac092897f037d09360228129268a43143fc93432511092e7e7813884770f9487b42399f9e3b22115cec52df63c120a1cec12df63bca05ecfcf1e09026e60582648133077404d8ee7028602f404d80f51b36365c115809904723b7c22685051a3e407c88f8997023e02dc01086750bea14b44aa8897122108e61148ebe8133026c05e814304563afc106804d08da0262118c43b12f10266121825904720a2c24b881f1dbe3f7404c8a0884571a4c07a4229841a10ec11841438136050c772421b84363b8a0a1c143017a026c24d804d04763afa0a1c693013603d207ec21b1d7d026e04d8ea3028603f404d80bd007611041148f05099a5b8c3498ec8845309343498ef312fa3b220a1c0fd013602f401d8f0b08821a4c1148ec881fb04e404dc0fd013602f434996fb1d2903f6084809b8136092c05e80fd0aae050c2268505203e2d3465889970102471c08f8c810a4e14b4650830f265d050e7e7885510c2))) (q (ReplayFast.packedGroup 6 0xc02380f91c6e389c7158e33093a0bba07cc04d008e010c10981d7008e010c05680fc81a338dcb1e8e38808702b402180031e2238d477380d1036a3b22068c00d00860344779844d0882010c00680470d363c2c5d785b31e25034621a80430006266c78840cb912622d4b1e8bc510b502be57289ef15bd02b6844800c8087000c0568043008e026471980ad0086011c76380af001a06d499f8ee48087160405780ad001a120c04c933f0196389c75f844101a202fc76087970eea16cc22680428197032c006933f015a0264057862f0a66038c1f281b503fe38e2071ceeb1c561dd40c640d18a6607ac05740cb8d2a003205fc6951d9902be00680af267e3ba2057c0471e1a02b404c8e3706363b2a056c699001902ae1f3849d242230aa009d46912f5004621d8a28801b064c023811100260614299800d03d203da006c193015a04e431180470222004c24e800d01561f943f688010aba08ec00880f50c5a0272055d317015500360c981390c46011c0888013030a04d424e8557021205f489f8f5f100a003489a40ad808e04440098193093a098c31780af02121dec05680f4815f064c131804702224b04009c0130245025631190a88027064c07181390c46011c08880030d42004c07a83e501f21754a028855049643a4055810880270124071820f032604e407d8253012a011c088853301be056424e8003012e5834068801302e205b412480af04fa585c0fd8c25017e177c876832d055902be0b682e50195004e3a082451492062c45a8013015d038e02381110326038c0a98047022214cc0c980f507ca04ec08e81ff893a18bca1281ce82771a5c071c0fb0006038a07dc19301f604ec0758099024e06d441480f502975b4407b413b81f6011c088819302a603d4a3488550276342422281091386049a09dc193008e044407d815301ea0f940b8813b0e7a052a0a9c009231e1a5c0938449023a321407b413b832603ec3178047022214cca028893027603d40a984c3099a465c08441538326127407d862f008e044429992470b66052e34b811c8277155cb6f916d0296398a07dc047022214cc0c9849d0272188c07d8835117a0c143f6820301d6098c5248171088a07fa07dc139040603ac10783e10f2e011c0a9813b03260fac1f480fb0e7e1cdc3a088d1109a0f1c1318a0a81f70f9407a83e701ee112400681390222127410a821904c6286450787bb0b1a2884050861101f61f9210ac2150433098c51342158f62098c515420f80061a72101c047022214cc0c9827f04ba02640938915040507fe83a812683e7003cb5d41978baa573a056c0ad2369064e001814e827b098c0cb920281f7296cae740f981ee1274a62819281e3049c035d20b01ed011e03580470006053c078812324860424af2839b01ed03c6035804701f2049c90580f700ae03c207cc06b008e0134078c003029e12741f282630c5e157488c40d7996256fa035c0d700d6011c01d80f10882343c02680fb1d5214e407c40fba486579474a80c71d8103e6023806b007603c4220849d07ca03e462183fa81f3035c023806b007603c42208d0f0986133474a81250e3a584c76040f181ae011c035803b009a000c76580f11e22110410696e30b5e4b3c26685cd0fb23a942b992431db63ae4120824681e301ac06b80031d965bec02340d780d6011c1f280030b021a6407881f31b823bd47888497086a3f3c2ea88551fb2218495186c509ea17b49508eb90a7220cc31380d71db6580c1eb88fd1d49035e29c874102ca22b406b80fb01f204f20f9c00301e21a64035804d008e07cc77980c71d46490c5978eb683e7000c078806b008e45347e785d510ba22f4b1e869b1ded01ae0838047000638dc24e806b0d3238d40788e2d0866064e615855b10c503c6226850526a628242d3819d01e101ae0838003008e0f940c995e5209201aa0c9ce372e2238b2035c0031c6e389c12e849d089a447c2f59538808f011c844804700d6064a0d0c43b2e0101ae001814f02b201ac4b680f68327011c0048126808f011c07a414d84c612740a680a0831b013412e9398808f011c2418ee7020e38ac0f980031dd2365c236855703263b7c2828a09031a169c0ce86c1042a06820c9c623282e057429c87731d5a064c59b41f380063ba4217844d041d011e00181ff01ea041c7748e2b1d3201340238ee70c460864217844d1dbe48c40f9815c843312bc07a41f38a6214e43b985ab03263ab2023c1071c5600e40018ee9093a1a6475f95992202011c76f87eb085e07cc88f41ff81ea000c77481ff2486041c7158ead1d7e14e434c8ee726c6505c76f41ff84fe0264092953703fd085e226911e83ff09fc92185811b2e366c7158ead22021f943f58a5b102a209446589611d9e085c3ea81ff1dcd085e0bb82c318fe1b8c36f937c842b113480f806d1962141450485a707721e3cadf90cd15a107b6282835083d7486c92a41e984c60e4c3014029856200a405f9185079d07467e087eb119607aa0e6c097005d06e6a2a95a1299d04a680f802102510686226901f002e447c2828cb10d7e0634adf9355151e4d02078c44d223e32c4040869b01e106368fb84268237114c08d41458e2e1484613409b8c46026a094d11f203e5964482411b8092085426b836681e30f0cadf40ef8c4632d2071c09704ed) (q (ReplayFast.packedGroup 6 0x4006802b2d46045c8518126805709fc000805b000600dc0158173020e38ac71b8e2507ca087201bc27f04a9003e3148f5e800f252c94d92fd0a3e4d4a000c001001a045c038806102de504c07a805b001e05c40038003029e126c01b812725a64294031811d01ee1dd402b40378002003408b807100c205bca0980f500b6003c0b883e50006053c311849b014202bc0518835119600da057c001001a045c038806102de504c07a805b001e05c405080070006053c2c080af0e6a02aa057c05b001a045ca0980f502de000c0a78623015e0f8484980ab06c20d5c60e40af801a045c02d8003023a1cec6a991692616533a051c00d022e01840b7941301ea016c007817101420134001814f0b0e0532050c00707ca016c001814f0c4619043ba811d07c2092c84980ab10aa0d841ab95e10b0a3072003c05b0006053c311864101d60264003812701420bd4880818d0fca161452d83591649003e0068117282603d400785d500b5003e00681170146049ca0980f500b63f3c007885c814750fc04c400f80b6000c0a786230b0222f4465864b0486073c075800f023901de2ea924d28aa130c39a83ff2032065a030c00d022e016c001864100ee03d4030817102f616ec34e406182460184305812680ef048c0308127009a09bc02d4061830a016c001814f0c46003408b849b013250fc851817101ea05841f28f5e801f003408b854901be0564001814f07b205d4a64875d04920e3c6f9838b057603d48b483292e221f0c07b91c7255d0006000800f0132018403b407f88765af2030c05b00c2016c04c802b0c820744716814328863b7a03bc05b0006126c765823d1c6d018609e8ec08003003c04c802b00e2160402d80030c821a7c0008e371d965bec77484e128264bf4030400180b6000c320802b0d3e02640008e2700ee3afc270941325fa3aa43058ebc80ef0264713804d00b6188c015849b07ca0244912816f1d51000602d8623013200ac12e80770bd604fc33788c3119a296c42b87ed1fee46d4a2180011c4a38ac0b785d500fd01de12e805b0c46000c320802b0d3e0264040844d1962126c04b95eb084a4b3400b804b00da0ccc9cc8ff7156a1dcc3f2905700ee0f94436858504a209dc1218c7c80ef016c715820b1d9d00ae2c0805b001a02640158e30801f041c007800d1c6201dc02d80031e0e126c05182632131028e00680031e0e1dd434d8f0880ef016c320800d1186215c84480bd1dc5015e31180a2801f1a6c240807100b6000c083800f1c6e00e4a218ee908823f3c42e885510be22f47ee8fd910c21f84a158ef5264615fc02b807708ca084476d4077800600e4026810f0a3e01dc92682071d72061498d92df02c2094c5648eda80af17ac27a804d0b02016c0018641012e4d4c02b810f0262051403b8525040e18346308d3d20461624360878d1a91015e293852d09c621ac4ef81bf023206f2007c071020e015c3ba805b0c46126c057942b1c5a17bc336800f288638aa057c10700ae510ca15849b00b603bc76f80ab01221cec0bd8ed080af38e401c942b00ae510c77540a38bde003c336405780b63bdc02b945b0baa10cc90b407180e20424a21800d1d3d028602d969f019a207a038ce9900b6000c7528109001a3a7c0838e232856453474d406b88ee18dc31c86552b61018676d8e371d4a3ae43058f0c80bf013402b80f080b7018409c800d022e122406f815900b603e40b8405b812e000c02d814f04c6003408b848900be0444035811d0eb200bca2a81092586048a035c0eb0006053c3178775031a095202fc05b01d6003408b917b01ea000c0a781b5024e5c44035405b801a045c8bd80f50912037c001814f02b21a5c08e971101ee5764093804d00b6150c504924907ee0674038405b801a045c001814f0c5e098c24e8489012e044401790a90212233402d87ed00be02840918181037101d61b9889680c301840018f11001a3c14a158ef328865c447734061801a000c99f80611e0e3b8c34c8ec5036a041c7184061820e1a640578075267e000c2418d631abe389c12e80d11c5a113409480610bb6028c07cc9f501c71b1c35985dd19a50346b888e2a815f000c03a81071c6d01d600180af0d323b2c99f8003015e3ba4220803b09060134001820d00ea1f647ee825911c21f8c77a80ad1e1902fe4fe8c26815f01bc99f862f015e1a6405f81b51dca1a5407140bf84c618bc0268ec72baa02fa057d33f0006120c0568699015e06d44148ede815f3afc7608441133502b62268128813717bc0ec407b8c460572023c54d00871ca423e40138882004a006c00d020e011c021809b0c46127403d804d015a03447728533015e21b43f29082815f02b4068800d01f202bc34d8eea815f02b40238ee50136010c00187970e721dd42d980ae81a3011c021809b0c4601ec07c800d07ca3f3c05588550e72501434d8f0e8137000c0568ee9008e026c78640ab832e40647e7409b89360f94021853304f201ee0568e2b1ac6000c71b8081008600342ea809b00f614c429c8e250156034445a8861185638b42268505223e4cc40d340ab801a1a6c07c407b801a026c02180ad1c56000c71b83e50c461274055886d1c5a1f94461844d203e01ec86b409b808602b471585d507ca000c71b80f9001a38cc04d80fb8d3638e207cc043015a) (ReplayFast.packedGroup 6 0x23e040819b2ac6038404985431e6a12140568683011d02b6049854309c241743f886ed26590056121801901c2066cab18151010248cca0d801502e2094419a8321180643b4855817e802b0194033804b0336558c8d883cd199a05ec09380f7022e14e4121862907ce042401c80b120de08343ed87df286a0054412822d0515007603280170046066cab18131015a056400e40ad8f16265c59b85190de9002e00587a90f4631e2051c1fd1c5102860498481046a150c822863b0cee169c33c90070a22008cb20409785d60194183407fa91e0ecc0d240218f1e06a40104079824e03dc38e814e80e3052464a87a3197101b619080d480bf020402f4063a922020411f8ec91b1603740bd80072db24a0c1ea81f505760cdc3a9838e80bf017c000400782f61204003869e80c35cac05495510375017e0bd8481000e1a7c05392831b1632da021cdcb1b6e368c0778d62806f38a476c8edb1da245347674027876e0e62010c3b70151006e0498000801731743cd8c5a800711040054001806e041c05080ad01460004057801b00c6453484480708003006c03180ad0146188c000800300be01e401b8027012e01c423f8049088e4d5c22e83510b9a177c0a381ad07de07b428980a100c2010c29984990d36008403f806d041a57ac2f585c30c36275441988ae812f006c0318027006e113404b81070142010c34d80f100fd025e01b844d015a028c00d80630c46085c905901f0bd6028403688d32126459c10381d28087018405680a30036018c0008003012e1ce43ba85b30185009e01b80ad017a028401383510191009e21780ad0146006c0318001000600dc27a850500c214cc24c80cd08fe010c01380970eea522c0654027806e033423f804926ae02b4051801b00c6144c03c805f023610bc22e80010006141403085330a12009a021c037019a11fc02493570a2610bc056807900be046c22e80010006141403085330a12028c00d80630b66025c013c69b00fe008403680272bd500868b38ab52bd6008448487c30e56010a066c0bd014203262208070817b10bc01b801b00c602b40518001000651649c9920b00fe17ac0308533054d02ee7e7849306b502b601b868f006e041c050801b00c602b40388fcf10ba22f42ea800100060a3404b40ada11200da03bc2431621006e01b801b0d16028a01ec6c726b5006e01b933f00e219a4000800300be006c0508441007a02bc2268695012e1a6403f820d04ee096c62289cd03ce01842828c8101ad00f601b801b01421a64414807e803700dc99f80710082116434c801b015e17bc21980af00fe19a412d81d904ee02ec66a824f2ca5006e01b869900fe0004001933f00e20f94905869500c2032404b4001806e0004051944300e20f942408107014200ec00d80630c463f3c8a6807710aa02bc05e80ad2b0e018200dc037020e028434c80370002028ca2180710882120403f8695012e006c05780ad089a01843ba827704b628340f78cda8037000441480a28003000405080370d2601fc0ee806301fa02bc0289443283e01c2000c0fd015e00dc2ab80010d1e0774349806300fe006c2a18c4b007a0334272959320f20944126401b806e1a4c03f80fd015e155c000843303ba018c347801b2a2e033207ec03701fa2a9405040fd806e510c22680710d26077403f806301e30834a0f90bd11a6012ca9980ae81d3090407540d98126241206ac629149214e4b7c40d180d22322000c001146103360008e7a817b000473e40bb80023a02057c0011d09028e0008e8e81430004710409780023a4203fc0011cfd01e60008d7680e30004741406380023a32030c0011d15017e0008d7280b701e401b405981d6090c09c404d96aa0a1c5b6403780020352017c131037a06dc1ea817e8057008c00b80e8804f17ac153400d9c6202640008e3122b2041c06c4009833612bca3a972b194609d4aa885192531000e74480018006000407b802b00b6003407a80090342049a006c003000200ac02d80f7298a5c02000c003001a0004088969901ea0f9402d920b024e141402f802b0c46127432092b5002321541254003801a0004001801128563bc2008c0010006003400894431dc90046b88802a80070034240802b00b6000c50b80ad25e600bc0088433006d0046017800d288600ac02d80031c5634a403d8027002100de86f819110c500be02d8003001a120405692f3288600ac7168edf0882064402c402b801a00040018f0d029e120401580ad1de900ae02d800300023c340a794431dd2120450b8e371f9e571442a400d80060034783800d005638c402d8263005e01fc777402f80b60034131802b1c62045c0008f030c46127410b85eb23de41d2015c00d022e0004781920b21123bbcb888ee2800300ac00080bb00b50006000800d006e00bc040811709ba03d2017c001006e160400680972d4600bc771403780021604001800d012e00dc0178f06806f0134000812500b600dc0158581001a025c01796031d663b540b580ab24761cec784404d80c2016a01bc02b009a000402d8003001a03ac7628ecb2d4605cc3118ebf044e3aa2015c02b0002126c02d8003001a00dcb5180631d8a3c1c7188ee30d363c24861877500ae3bba031c0010b020732030c53d07ca0c143f68208806f00ac000800d022e049c20a80ea8057)))) (q (q (ReplayFast.packedGroup 6 0x5bc86440578012012c34881170096015c299811080af00049ac804b22b201e2025c69b0002015c822800900e2023c03f8081009602348448693015e26d405b91672939015e000807f011e1134229804b0d2601dc25680710102015c34c808d015e0894ad787230b8a18fc35d949d05e102be0009159000a3c240588f07229a3bba038c01b015e1a6434984ad00e21dc4484961f044901c6000807122d5026e772809b1dd502c67ca8fa501de3ea2038c001015e1a4c229844d0d32456401b80010d2601dc0258793011e01fca488070815b02b47754071853201c478440af8002023c03f86990096411400487710d263c2476a8793031e02a414c80718e760a4c1228070813702bc76f408f8002155c34d800900fe020402b86990096023484486930f26023c82382f10d5e1aeca5787670bd2026c058829905420a7c9cd40b18e721c0c6a58a970baa16cc6fe40af81de3ba204dc00122b200147878533013602b677b914d1e29026e7ce94171f59024e1f29220811f00040c788e680ff000404080570d32012c046818f1b7e23aa03bc07f0001015e0008065033e0292027c36d02a9012e0008269034602a2019c0dd1f4d0076000801b0902036431b86df0a862b54040801c804b11242fc80b7023e095a002c0050001003604d9125031e05ac02796d8800b024c71c800d00ee001497e8e30800b00247198533006638d40498e3900ee015c71186290096389c1218d5f1ac6049c1ed80a31c4a02c40b18025227e060405488ed26be094c716810f07ce124ca0c91050fde001406984cd011d00960198e350096389c0938807117a422401240a3831e0fca049c0571c4600cc71a86290096389c12180091c66024c7188739224622d445d94191ffa38b47c8806902c64a447124093824e4114217848100ae388c0198e350c52012c7138243210e54b4715407780ae388c019804b04a201dc71c8093292238a4711804b1c4e002471980331c6a3894051853d01620c840a088430355024e71480331c6a38e439d804b1c4e090c0048e331c621dc429981670b66280c7db818a80ef01dc0498e25009600cc02b8e231c6a18a47138243024e0034240822516461c8ca218e2b020a54b4625842f0d1e38b42e3949680ef024c7128e29006638d40048e331c6214cc3a080331c6a012c7138243001238cc093818f11da38b41f3849329ae01da049ce290096015c7118e27001238cc093853d01620c840b08141100e206c4b080778d1e38da02bc0331c6a18a40258e270486002471981272d4638ac03b8e3100ae01a47169419220d01de09381731c4a12040198e352d4638ac314804b1c4e002471991e7116a531c0494057806638d409396a31c560f94314804b1c4e002471991e7116a5534a0c8e371c5a1134af5937100ed003600681270902015c049d3631c59015e00684e509c238ac08280571c6e00cc71a81f101250036093808f00ae38dc0198e35001238cc24c800d0a66557c049409b88964a440c794e88127012c713408fa11238aa03bc7f7209d015e2618009009600cc71a81271c66389c02b8e310d1e38e403b885a80af015c2708e2a80ef1ce40fc405780ae38c40198e350986175403b8e390d1e049a03bc04b1c4e0024719803300ee38d202bc0331c6a012c71384c309ca041419e404b806638d400480010096049c02b939d209e00341298e331c6e023c03d8e2a811f126429983e516f655f203dc47f26c5015e02b808f024d015e0048e3300ae422409340579c5612640938e2d00ae1dd407d404b8126012c000826d04a601ec019869d090241149b184531c5a07cc71540938002012c1368e36809701ec0008009209e049c8039045009610bc04786231c6638e471684990eea17bcb1290de811f1a4c71b407b8d36049a03ac053066d00ce093868b09064d8c34c8e27095e10bc0198e371c52026c7164033801200cc7194049890603e2019c127090600cc51784770a8a151c7ef82051ac64df2019c1270d2a4cfc715869903ba389c0068e3703ce38e2018d04d0de6520200ec01d0eb202fa012d1e71c5500260048000803b04cc04084810a8611f403a8944802b05ec0fa400993f60094a3a801d002a066c01880330011009600e89fb069d00760cd9563003a0094040935f108a4f1434d8031a8ea066cb95801504e9009600e80250336558c0ac851526bd009600e819b2ac600548d8802522da14140248127011e00c43b9813901ee01ec0a7408f9fce04ac0818115025e58fc7084049804a066c07080492ac63cd4996877f02b243b2012c9fb015e4d448d8923f00d2008c00e84f5002a098407a8127022e053c09180f7092a14e421a921b026d00764fd923f033616b43c28015275251d200ac0810336558c049923f004600c43c3878b015a024c8448019027248cc0499089011e00940be80eb247e007400a8122815b153cb114025817a11b4a5c8093090e48fc0338025002e008c91991b101c2054404082c50d7a094487680ac817b024c0ed80c3017a52e4070808109bd030e8438092817b152c0ed809301be056426f40938126006405e40938126153c236808f247e005c011819b0d1e12bca3a95630102328c28c85112db206dc0de956107aa41da05ed233015f031407a4093833641fa047d23301260a9483180c5011e03d2056c6cb03c9) (q (ReplayFast.packedGroup 6 0x214c02d8005086a00ec02884c307f6215443086c5018a016c002801922b6044a019c179006603d40628a01017900ce26e82b105564c0a008c0c50219002e0058964801b004401940018002004400640538146000200dc01b00a501d600d80748043008400040a18142000209fc011060e000209ec9b50001001e008800680c30044030800082771b440004137a9120002074c01101d1036606c800080c700040088062808f006c02340598022016209ac0110d410266008809882670044b43412f802208e2042c011010904b600d81ca82570dc4000401f803e000204fc011013d037600880dc82530044aa84127850a000208ec01b03dd046ea71800082330cc4000411580221f52089c011030500b6008802c821f004483341078022274a073c01b01cd041600d892a820732dc00041019906000207ed291000103ee0e3800081f35cac00040f180223b32077d491000103aeb6c800081c3525c00040d7ac16000206ac01129820002062c00100220312069d4af000103468b18000819f006c48640cda09e0002065c5610001032600d890881874a0c00040c191da0002053c0a70001019e0338000817f004476440bd80220d3a05dc0111d7d02e60088d8a816f004476240b3803611f2058c01104e902be0088ea8815b00441f140ab80220942054c0110441017602e8000806b006c01a40a58152000204dc0a50001025e8038000812b063c0004093832a0002048c1990001023e0088ec6811b0044765407f80223a5203cc0111d8101de00880ea80d301a4000407180221a7a036c00125c61804033900680cb3c544148ef680bf00040088c2520d60c1a025c0010022025a021c00100ce104a01bc01100bd009e00d800114c6009c0544015830e044c29e81008023004434980110d3200dc00a80091e1500de00080150022012c01b80430932019475b8ef30a7a26d482785eb04a6422431780931dcd019634c8010808700540218010806f0054008803700871a64788403780221a6c00080370096456400283651d7500de0009159190a001200ac01121120004008869b0d2600240259159000a18a400a8eeb1e2a3aec78783e52afd0056000803704a600443499159000a005403280430e721cec03680951186215c7e78ecf02f63b8a036cedb02f63c1a021c00100ca057c00a808100860f1401b80110d2618a41299159000a01dc038807902f605dc7748f071d4a11043b64065800200540408043078a00dc00886930c52094c8ac800500ca01b403c935d1dd101e604a88c31146527203bd0930c9a3ba445a889b012901b6000801500ca020402183c50022023c01b829305321a4c0259159000a40ac03682c1180901c6122806d9d9e02ac76d4065800200440218081078a00dc149869322b2001439a87390e76019476a8ecf1db612640484065857652ca00ac0010036020402183c50022023c01b82930d2600240259159000a01fc036873b09023b5c03a80148087000401b80110d2618a4129869b00124564002809b07ca02b47e7885d10aa232c03b8ef12d763c3201bc0010022023c34d8693010200248ac9007209e019403880370086585a038c0010022413c34d808f0d260204004808d22b20f740219162806f0a8c11f800101620044827869b0c821a4c8ac8005037e057c0388465006e02b40009159000a004434d86930012026c1f2873b00fe01e4311952b00ee22d2038c00122b20014008869b209e1a4c004809b00e202bc39c825f00fd02be008869b0d26002405740b1800200448278009011e1a4c34d8081011a456408f80438086371a047c0c1000101fe77280ab1e1901ee77a8ee907ce02ea03cc00107ca012c8ac80051d723bd429e80ba80ef00040259159000a01dc75780ef1d7101dea6395871de901c600080110d261a6c0259159000a3aec78a8f092c7e3bda036c00100221a4c34d804b22b2001475a8f0f1e1a3c0c29c8739282e02ac778807b1dc9015e0b2806c802300040088057273a03da02bc00100ae004409c915900e21a44025812301020004314800502e2091484980f5023a1cec06f8009022214f42498381022e075427684e1215610042e6815f019e1942008c07102e2012c091814f0012044403b80f700f20044084407987ce00241d3811080ef000402b807102e2012c0918139029e002408884990642091431488ed209e0cbc129829313d202e2038c0010096015c09180df0102092403b810900f201c407b806911da413c1e28181293a1734b65842d292e144434e92fd022e44bc22480f480f302cc000407180e2000203bc001001204441eb8249296e5874393812d002101b6122806c802303dc02581230a7a124c00880570272020426e84f10392045a008c00122b2001407a805702720f9c868801080e3053c02581230012044429e91590e3a001202bc00100ae045c02581230012044429e8019029e1a5c08e87750b6618bc03b80d101ed015e000805700e203da03bc00100e300240888019029e45640028697190a047202bc01b0002122402581230012044429e8019029e126406f808100d20f14476904f011a0f740c082530c5e1a5c08e87750ce2231c44e859f052601ac09884f508fa06fc216857122ce5202025c00100ae012c8ac80050012063c9ac8111023a03dc8658c85029d015e0008057031e) (ReplayFast.packedGroup 6 0x1560018025001206bc0d987970202001c1bc80ad062a030416d804d0536002c04e80992112015429485831862020a02ac7970a1e1b0c618820d156d013e07580a2809b000c332404980061abc35c876680834f644c680a4807f00fc5d48ba70f362e7a01fc03f17ca1ea45e8403f8f3a1e8c5e74005816e00fc002403b804a002c00480812112366c77280eb0eea3ba201cc0031dc63ab40b28ece805b026c011804e8043009c010878b020a19fc2d180a4800f000c012808121121e5c004800b013a001c5b8870512be028c01380c301d6120c9348b6f016a0f541c38b6106160c3c3d3804c800f1dcc0034011812a165407e400796ce2dc43cf87a30f362db45b0872d16dd000e001803b002242240038ee680230044012c797017900460089089017a00448448003026a004404084e1005a034c22480e1004a024408d402d8022422427092fd02e2504c004809901ee016c0888123007200b2008c011000600ea008c011090203d2008c0e91dd6010400180070021010604c868f26c63a6401c80488037006c1c6403b80160312018c037008e2c4a001c09900820004020803b01a602f4244875928aa048c004811100b607740a7801d010201540018171047e563c4a580af0061010601d804101ea07740348127012d0106a15803b8082077401d803900b6422476f808b1dd101060ee80410002012602090891dbe023c7744041829e023c07b403d80ce0174942906b061601ba01bc059062e424200fc7f700e200f412b400b81320006004801d0016000401d8441003e0034af6808b1de5007e000866900161a54032808b0102007c77884990eea079c2598eef00f2230c024881512c23b42005c0010cd200da000c00b000201040ee80891e0901060ee8041011236fa020c48101de030c03a81dd001a1a3c04080eb01b202ac0208eb71e263b640238321078230fc1888c88801700048448f0d1e0e03bc75c853d00fe002c03d8f10801712046e3808100d602cc2a286951e2a028c03680470096143c04682e505ae0244080806f00c215c4005408d8902371c040806b0166151434a8f15011a025c03380d1023e2a3408580ce811b1a54040810f0092042c04280e7001501fe000942b1e0d00060008051006d000603f8435011200040ee80c7010207746df80eb05b6029c09d83cd1d46014c05c40018aae3c3478885330d2a3c542d980011db602347528ce902be07dc04a8060811b049451680f300b100066e382410e7a264475280011d72032c0b292a680ff3bd40ee80891de501e677780ef1d5d018e08083df01a10166021806e800f001c00680418c52424c04c40078082016404080071b36036202cc041013a03bc0048ee51d5a02c4767862901d20e2474c8e6100aa3bac3478ee88083031407a402d811a14f419087db100254ea006c00900b2422408a80791b7636fc020844100c63c1405f800d1e1601fc78981e71e22030c09d80a7020600b40af876c80ff01e402c9089022a36ec6df8041088201fc2268ef301163c4403180791e0a36fc6dd80592112045400683db0276014c01680b991fa3ada03fc07900b236ec6df8041017e1a3c06a8f1110523bca03cc2430172020402c9089022a0224020c05d00fe02ec02080790135018e02c800d00c6001c12180dc80c7018c02c40dd9b7e36ec00680d98186029c095401b803604da063c0ab001a029c76c8047168601bc16b8311061607140ab405180a20332058cecf06423ab2054c2d905ae02c203fc05d012d017e087805e80f301e407f800480df01bc054400580fe001203cc079000902ee22c8004816f048400240998132001201fc03f00090106020800480bb0174002406580ca0072035c46f00d5000e001801c8043008408e40af8d76038a050d0bd0039023e0238a98811b011c7f94015802a05f2045c82900390226a30801c80ff0174044407980ba022a02dc0150211011e106801d803a01dc066804700a319f409e4047803a01dc01bc44d01a900860238020803b00dc0ee801d016e027403c8009011e14cc24983e5017e0d6c0974037811a007405b8009011e14cc38e8078803b00dc03b80b900f202741f2801d018e02fc097885502e602bc028805b011d014603b8481013a020406c80a10c420374849401d80ee01fc0788079011a0144642801d011d01fe03b80bb00f100de01b807e81d304cc0c495a2818f1a2c03b4037806e0024047403780f201dc01b80f101771a543478051813a02348a680be806f014405d80b703ba027401b800d243e02fa01bc07703ba00da05dcc850119028e98593e901490146004808f0a660274266803b07ca01e4028849322222154063808d03ba434405f409d8176422403b405b892653ea00ec1dd0039015e07d813e806711240704015802a03140198139022e03d4b6f812300ae027200ad6510012044401981170032053c24c801500ee0494022952121de05c42318122802b006400a805b0179005600a80e501b603dc039c06900e6409c01a407380d2270202dc077024a06dc94d8095001205c400c801501ee048c07a814f022203341f2849904a601ca00ac05b01ea00cc00483e708225944b6f84f1002a05c408b813900ee1d041448a5480b702f40928033018a00640228cd702e2016c87780e9022e048c355814e80b7031400484110032))) (q (ReplayFast.packedGroup 5 0x35c066869501024224004844d027a04643478201138a140c08f87151ba2007c95c80e501b601ca006c00301ea00640a781170222004c02d4007826a02f406280f50272037c04080eb000e19f401980030012044408b853300ee03dc1f3849314aa1c540ad40078006002409c811100b6033405280f7030202541f38493002a003c0914005800a08fc0128797002e003424181dd004200f4008809701ae010c02f81e3008a1fe40b48003004a026c0039089001603f40d7840723bd005e002823f004a001c3cb800d090607742f18021004e008c00b81df012e026c09f80a90052041c0d780fd003500a63cb89df02d1009e3cb8025000a00342418021000e077402189e7027e017402c83111505008e0018025000a08fc00681dd0096120c8448797004e04fc011805d20d200743fc802902020c24094807d015a029420c8375001602542038b1680531e5c0108168804f0094002823f001a07740258797090617742f1806705da0b640e08097006a277c0f080290016009c25f86530165009e3cb8025000a00342418021000e08fc0ee908905860c4c01c8085013e2b12008c1dd007a04fa003c0250f2e00140059089004e04c408a8003000e0044004823f0906195c32a80b3025a070c56e40278f2e009400280270012010438b8168804f000c0038011001201040058081211204041be837707aa009c0d8802d058e03b401584d9005e0bb435c804920ca015a017c003001202040068483234e04b2016c0032112002c0188098804f000c00480f9036e034409287091bfa101c5f74011812a00b402940078006002411f89d10ee2120c06486570caa26ac096928501f900160128797000e009c008800506f60132008c08100c20f540274005804e1e5c0128011024a001401d8177058e21ac01b802e8077009c0038797004a04040088005015a0a6c18a802f808e2b02013c011004a001c3cb8a5f005d001605d80048023001c01287970022009c017c04d00c200fa013c003002200940058009000e42243cb8053080e009c0208383005e2cb43d18b24805f06fc098803b1845009e0018011004a014c00480810f2e015454180270146013c2568051026200bc154852c80ab00948448011001202043cb803f004e028c027848301860c64389830f0f221b042f4932f0cfe025a008c003004a002c04c800721120154032836b002200c62038030809f0024382804e80cb001c3cb8025020202b414d804d062a01840418099008e021a030c009004e120c05540558006009400590891dc600240d787970202001c1bc80ad062a0294026829b013201542d98ed70e7a011c63a867f0145) (q (ReplayFast.packedGroup 2 0x2c000800d0d2a001a001c003000d002e0058006802704f400340118d1e001a002c0051ded00260048ede801f0024774400d8012003a000c009000e00047734009a112001e0048099002200340034011800e00640a7808b0295001e09a80a7017a020406f8063000d003e0028eea8007000c060809300d2) (ReplayFast.packedGroup 1 0x4c80070006000400680a10009001e005800300120044003400b81120002001c01d002617ac00580d30005002e000921d0019001e045800e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39219 : (runProg 6 (evenMask 217) (s39219,get4 s39219 0) p39219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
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
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h52 h70 h72 h80 h82 h85 h103 h108 h112 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4362,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1750,Z5089,Z1750,Z1750⟩,⟨(R Z2645 u116 116),Z6564,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z177,Z3694,Z177,Z177⟩,⟨Z1202,Z4542,Z1202,Z1202⟩,⟨(R u101 Z1933 101),Z5428,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2845,(R (R Z6890 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3976 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z4724,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2197 108),Z5602,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7015 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,⟨Z1545,(R (R Z4827 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2382,(R (R Z6038 u6 6) u70 70),Z2382,Z2382⟩,⟨Z3245,Z7688,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u116 116),Z4411,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1800,Z5146,Z1800,Z1800⟩,⟨Z2700,(R (R Z6713 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R Z326 u5 5),Z3757,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u120 Z1245 120),Z4583,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2016,(R Z5481 u112 112),Z2016,Z2016⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z6912 u6 6) u70 70),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4004 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u21 Z1455 21),(R (R Z4759 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2265 108),Z5700,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3132 121),Z7137,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z763,Z4184,Z763,Z763⟩,⟨(R u27 Z1570 27),(R (R Z4853 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2420,(R (R Z6067 u6 6) u70 70),Z2420,Z2420⟩,⟨Z3271,Z7746,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3596,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1097 21),Z4450,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u52 Z1834 52),Z5321,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2753,Z6754,Z2753,Z2753⟩⟩,⟨⟨Z455,Z3818,Z455,Z455⟩,⟨(R u82 Z1348 82),Z4628,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2112,Z5516,Z2112,Z2112⟩,⟨(R u121 Z2939 121),(R (R Z6973 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4040 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,(R (R Z4783 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u37 Z2296 37),(R Z5773 u112 112),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3178,Z7264,Z3178,Z3178⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4244,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1621,(R (R Z4878 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u57 Z2490 57),(R (R Z6093 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3308 120),Z7810,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1162 21),Z4510,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1880 37),Z5376,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2795 120),Z6851,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨(R u91 Z1384 91),(R Z4668 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2154 108),Z5572,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2955 57),(R (R Z6993 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z677,Z4088,Z677,Z677⟩,⟨Z1520,(R (R Z4802 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2342,(R (R Z5955 u6 6) u70 70),Z2342,Z2342⟩,⟨Z3202,Z7637,Z3202,Z3202⟩⟩,⟨⟨(R u82 Z930 82),Z4308,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u80 Z1652 80),(R (R Z4901 u8 8) u72 72),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2584,Z6262,Z2584,Z2584⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z999 52),Z4370,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1760,Z5100,Z1760,Z1760⟩,⟨(R u52 Z2651 52),Z6598,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1223 u56 56),Z4550,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1939 101),Z5443,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2887 120),(R (R Z6895 u6 6) u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3984 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z4732,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2205 108),(R Z5656 u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7026 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z744,Z4144,Z744,Z744⟩,⟨Z1549,(R (R Z4837 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2388,(R (R Z6055 u6 6) u70 70),Z2388,Z2388⟩,⟨Z3252,Z7699,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1047 21),Z4418,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R Z1814 u103 103),Z5171,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6720 u6 6) u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3762,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4590,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5492 u112 112),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2917 57),(R (R Z6920 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4011 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1476,(R (R Z4765 u8 8) u72 72),Z1476,Z1476⟩,⟨(R (R u108 Z2272 108) u112 112),Z5715,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 Z3142 121),Z7158,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,Z4200,Z770,Z770⟩,⟨(R u91 Z1584 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6071 u6 6) u70 70),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3280,Z7757,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3613,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1132 82),Z4466,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u108 Z1846 108),Z5335,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6759,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨(R u82 Z1353 82),Z4642,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2126,(R Z5535 u112 112),Z2126,Z2126⟩,⟨(R u121 Z2943 121),(R (R Z6979 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z648,(R (R Z4048 u8 8) u72 72),Z648,Z648⟩,⟨Z1508,(R (R Z4788 u8 8) u72 72),Z1508,Z1508⟩,⟨(R u101 Z2311 101),Z5787,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3184,Z7335,Z3184,Z3184⟩⟩,⟨⟨(R u82 Z913 82),Z4254,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1631 u16 16),(R (R (R Z4883 u8 8) u72 72) u112 112),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u121 Z2529 121),(R (R Z6098 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3321,Z7846,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1182,Z4516,Z1182,Z1182⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5400 u112 112),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2806,Z6858,Z2806,Z2806⟩⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,⟨(R u91 Z1389 91),Z4674,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2158 108),Z5578,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2975 121),(R (R Z6999 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4096 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1527,(R (R Z4807 u8 8) u72 72),Z1527,Z1527⟩,⟨(R Z2351 u38 38),Z5994,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3206,Z7647,Z3206,Z3206⟩⟩,⟨⟨(R u82 Z934 82),Z4323,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4979,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2588 u116 116),Z6462,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3514,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1010 u18 18),Z4386,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1765,Z5116,Z1765,Z1765⟩,⟨(R u52 Z2661 52),Z6618,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z193 u72 72),Z3724,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4562 u112 112),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),(R Z5457 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2894 120),(R (R Z6900 u6 6) u70 70),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z567,(R (R Z3992 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1425 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2251 108),Z5666,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3090 108),(R (R Z7034 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 Z753 80),Z4156,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1553,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1553,Z1553⟩,⟨Z2395,(R (R Z6059 u6 6) u70 70),Z2395,Z2395⟩,⟨Z3260,Z7704,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1057 21),Z4428,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1819,Z5184,Z1819,Z1819⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6725 u6 6) u70 70),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3794,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4602,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2064,Z5500,Z2064,Z2064⟩,⟨(R u121 Z2931 121),(R (R Z6924 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1495 u85 85),(R (R Z4769 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2276,Z5741,Z2276,Z2276⟩,⟨(R u121 Z3150 121),Z7166,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4210,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1591 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,(R (R Z6079 u6 6) u70 70),Z2437,Z2437⟩,⟨(R u120 Z3292 120),Z7774,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4478,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z1853 108),Z5354,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6776,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,⟨(R u27 Z1372 27),(R Z4650 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2137,(R Z5544 u112 112),Z2137,Z2137⟩,⟨(R u57 Z2947 57),(R (R Z6983 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4068,Z657,Z657⟩,⟨Z1512,(R (R Z4793 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u101 Z2320 101),(R Z5851 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3193,Z7348,Z3193,Z3193⟩⟩,⟨⟨(R u82 Z921 82),Z4270,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u80 Z1642 80),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2544 52),Z6128,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3333⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,⟨Z1194,Z4524,Z1194,Z1194⟩,⟨(R u101 Z1893 101),Z5405,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2830 u56 56),Z6873,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨(R u91 Z1393 91),Z4688,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2163,Z5588,Z2163,Z2163⟩,⟨(R u121 Z2979 121),(R (R Z7004 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z703,Z4112,Z703,Z703⟩,⟨Z1536,(R (R Z4812 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2365,(R (R Z6029 u6 6) u70 70),Z2365,Z2365⟩,⟨Z3210,Z7654,Z3210,Z3210⟩⟩,⟨⟨(R u27 Z945 27),Z4340,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5066 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2604 52),Z6498,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1026 82),(R Z4395 u112 112),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1787,Z5135,Z1787,Z1787⟩,⟨(R (R u52 Z2668 52) u56 56),Z6702,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3747,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u120 Z1236 120),Z4570,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1972 37),Z5467,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2901 120),(R (R Z6907 u6 6) u70 70),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z3998 u8 8) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),(R (R Z4755 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2258 108),Z5675,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,Z7118,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z758 80),Z4168,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1560 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,(R (R Z6063 u6 6) u70 70),Z2404,Z2404⟩,⟨Z3265,Z7738,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4440,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1825,Z5221,Z1825,Z1825⟩,⟨(R u101 Z2734 101),(R (R Z6730 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1331 u18 18),Z4618,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u121 Z2100 121),Z5508,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),(R (R Z6930 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z634,(R (R Z4028 u8 8) u72 72),Z634,Z634⟩,⟨Z1500,(R (R (R Z4777 u8 8) u72 72) u112 112),Z1500,Z1500⟩,⟨(R u37 Z2285 37),Z5752,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,Z7229,Z3172,Z3172⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4224,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u91 Z1598 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6089 u6 6) u70 70),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u120 Z3299 120),Z7789,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1151 21),(R Z4486 u112 112),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1862 108),Z5370,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2791 120),Z6839,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨(R u91 Z1380 91),(R Z4662 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2147 108),Z5549,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),(R (R Z6989 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z668,Z4078,Z668,Z668⟩,⟨Z1516,(R (R Z4798 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2332,Z5862,Z2332,Z2332⟩,⟨Z3198,Z7371,Z3198,Z3198⟩⟩,⟨⟨(R u82 Z925 82),(R Z4286 u112 112),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1647,(R (R Z4893 u8 8) u72 72),Z1647,Z1647⟩,⟨(R Z2566 u18 18),Z6158,(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3351⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3689,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1198 u85 85),Z4530,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1902 101),Z5417,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2836 120),Z6883,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3883,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1397 27),Z4702,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2188,Z5596,Z2188,Z2188⟩,⟨Z2998,(R (R Z7010 u6 6) u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z710 80),Z4120,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1540,(R (R (R Z4819 u8 8) u72 72) u112 112),Z1540,Z1540⟩,⟨(R Z2378 u112 112),(R (R Z6033 u6 6) u70 70),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3232,Z7665,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z971 91),Z4350,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1733 u38 38),Z5082,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2639,Z6536,Z2639,Z2639⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4363,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1751,Z5090,Z1751,Z1751⟩,⟨Z2646,Z6570,Z2646,Z2646⟩⟩,⟨⟨Z181,Z3696,Z181,Z181⟩,⟨Z1203,Z4544,Z1203,Z1203⟩,⟨(R u101 Z1934 101),Z5431,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2847,(R (R Z6891 u6 6) u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3978 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z4726,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2198 108),Z5603,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7022 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z735,Z4138,Z735,Z735⟩,⟨Z1546,(R (R Z4828 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2383,(R (R Z6040 u6 6) u70 70),Z2383,Z2383⟩,⟨Z3246,Z7691,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1043 21),Z4412,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1801,Z5147,Z1801,Z1801⟩,⟨(R u37 Z2703 37),(R (R Z6714 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z347 u72 72),Z3758,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1248 u72 72),Z4584,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5487,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R (R Z6914 u6 6) u70 70),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4006 u8 8) u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u21 Z1461 21),(R (R Z4760 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2269 108),(R Z5710 u112 112),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3136 121),Z7140,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z764,Z4188,Z764,Z764⟩,⟨(R u27 Z1571 27),(R (R Z4854 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2424,(R (R Z6068 u6 6) u70 70),Z2424,Z2424⟩,⟨Z3274,Z7747,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1099 21),Z4458,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u52 Z1837 52),Z5324,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2760,Z6755,Z2760,Z2760⟩⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨(R u82 Z1350 82),Z4630,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2117,Z5519,Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R (R Z6974 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4042 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1505,(R (R Z4784 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u101 Z2304 101),Z5774,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3180,Z7282,Z3180,Z3180⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4246,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1627 u16 16),(R (R Z4880 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u121 Z2516 121),(R (R Z6094 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3313 u112 112),Z7834,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1164 21),Z4512,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1882 37),Z5377,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2796,Z6854,Z2796,Z2796⟩⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,⟨(R u91 Z1385 91),(R Z4670 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2155 108),Z5574,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2956 57),(R (R Z6995 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z678,Z4090,Z678,Z678⟩,⟨Z1522,(R (R Z4803 u8 8) u72 72),Z1522,Z1522⟩,⟨Z2345,(R (R Z5956 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3203,Z7643,Z3203,Z3203⟩⟩,⟨⟨(R u82 Z931 82),Z4312,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1654,(R (R Z4902 u8 8) u72 72),Z1654,Z1654⟩,⟨(R u82 Z2585 82),Z6276,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z1007 52),Z4379,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1761,Z5104,Z1761,Z1761⟩,⟨(R u52 Z2655 52),Z6600,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3718,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4552,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),(R Z5447 u112 112),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2888 120),(R (R Z6896 u6 6) u70 70),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3986 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R (R Z4741 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2207,Z5658,Z2207,Z2207⟩,⟨Z3052,(R (R Z7028 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),Z4148,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1550,(R (R Z4838 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2389,(R (R Z6056 u6 6) u70 70),Z2389,Z2389⟩,⟨Z3257,Z7700,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1051 21),Z4419,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1815,(R Z5177 u112 112),Z1815,Z1815⟩,⟨(R u37 Z2712 37),(R (R Z6721 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z352 u103 103),Z3763,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4594 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5493 u112 112),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),(R (R Z6921 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4012 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1477,(R (R Z4766 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u108 Z2273 108),(R Z5735 u112 112),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3143 121),Z7161,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,Z4202,Z776,Z776⟩,⟨(R u91 Z1585 91),(R (R Z4859 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6072 u6 6) u70 70),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3283,Z7762,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨(R u82 Z1134 82),Z4468,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1848,Z5337,Z1848,Z1848⟩,⟨(R (R Z2776 u38 38) u56 56),Z6761,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,⟨Z1356,Z4644,Z1356,Z1356⟩,⟨Z2134,Z5536,Z2134,Z2134⟩,⟨(R u121 Z2944 121),(R (R Z6980 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z650,Z4052,Z650,Z650⟩,⟨Z1509,(R (R Z4789 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u101 Z2313 101),(R Z5841 u112 112),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3187,Z7337,Z3187,Z3187⟩⟩,⟨⟨(R u82 Z914 82),Z4256,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1632 u16 16),(R (R (R Z4884 u8 8) u72 72) u112 112),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2537,(R (R Z6100 u6 6) u70 70),Z2537,Z2537⟩,⟨Z3326,Z7848,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,Z4518,Z1183,Z1183⟩,⟨(R u101 Z1890 101),(R Z5401 u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2824,Z6862,Z2824,Z2824⟩⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,⟨(R u91 Z1390 91),Z4676,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2159 108),Z5579,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2976 121),(R (R Z7000 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4100,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1528,(R (R Z4808 u8 8) u72 72),Z1528,Z1528⟩,⟨(R Z2353 u38 38),Z5996,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3207,Z7649,Z3207,Z3207⟩⟩,⟨⟨(R u82 Z935 82),Z4324,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5000,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2594,Z6474,Z2594,Z2594⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1016 82),Z4388,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1773,Z5124,Z1773,Z1773⟩,⟨(R u52 Z2662 52),Z6622,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3742,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u120 Z1231 120),(R Z4563 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z1969 37),Z5461,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2895 120),(R (R Z6901 u6 6) u70 70),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z579,(R (R Z3994 u8 8) u72 72),Z579,Z579⟩,⟨(R u91 Z1426 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2252 108),Z5667,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3094 108),(R (R Z7035 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u80 Z754 80),Z4160,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1554 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2398,(R (R Z6060 u6 6) u70 70),Z2398,Z2398⟩,⟨Z3262,Z7733,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1060 21),Z4430,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u52 Z1821 52),Z5199,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6726 u6 6) u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3799,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,Z4612,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z5502,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R (R Z6926 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4023 u8 8) u72 72) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1496,(R (R Z4772 u8 8) u72 72),Z1496,Z1496⟩,⟨(R u37 Z2278 37),Z5745,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3155,Z7172,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z815 80),Z4212,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1592 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2438,(R (R Z6080 u6 6) u70 70),Z2438,Z2438⟩,⟨Z3294,Z7775,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,Z4480,Z1148,Z1148⟩,⟨(R u108 Z1855 108),Z5361,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2780 120),Z6777,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,⟨(R u27 Z1377 27),(R Z4652 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2140 u44 44),Z5545,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z6984 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z660,Z4070,Z660,Z660⟩,⟨Z1513,(R (R Z4794 u8 8) u72 72),Z1513,Z1513⟩,⟨(R u101 Z2322 101),(R Z5852 u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3194,Z7364,Z3194,Z3194⟩⟩,⟨⟨(R u82 Z922 82),Z4272,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1643,(R (R Z4889 u8 8) u72 72),Z1643,Z1643⟩,⟨(R u52 Z2552 52),Z6130,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3337⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3666,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1195 u85 85),(R Z4526 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1898 101),Z5409,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2831 u56 56),Z6875,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z511,Z3880,Z511,Z511⟩,⟨Z1394,Z4690,Z1394,Z1394⟩,⟨Z2168,Z5590,Z2168,Z2168⟩,⟨(R u121 Z2980 121),(R (R Z7006 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z704,Z4114,Z704,Z704⟩,⟨Z1537,(R (R Z4814 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2374,(R (R Z6030 u6 6) u70 70),Z2374,Z2374⟩,⟨Z3211,Z7655,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z964 91),(R Z4342 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5072,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2606,Z6500,Z2606,Z2606⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1027 82),(R Z4396 u112 112),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1788,Z5136,Z1788,Z1788⟩,⟨(R (R u52 Z2670 52) u56 56),Z6704,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3750,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1238,Z4572,Z1238,Z1238⟩,⟨(R u37 Z1973 37),Z5468,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2905 120),(R (R Z6908 u6 6) u70 70),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4000 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1430 91),(R (R Z4756 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2259 108),Z5677,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),Z7119,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4178,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1564 27),(R (R Z4848 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,(R (R Z6064 u6 6) u70 70),Z2406,Z2406⟩,⟨Z3267,Z7739,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4442 u112 112),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u52 Z1828 52),Z5282,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2738 101),Z6731,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1344 82),Z4620,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u121 Z2102 121),Z5510,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2936 121),(R (R Z6931 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4030 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,(R (R Z4779 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u37 Z2290 37),(R Z5768 u112 112),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3173,Z7232,Z3173,Z3173⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z4226 u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨Z1603,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1603,Z1603⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6090 u6 6) u70 70),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R u120 Z3301 120),Z7790,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1152 21),Z4494,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z1867 u116 116),Z5371,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2792 120),Z6840,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z492,Z3858,Z492,Z492⟩,⟨(R u91 Z1381 91),(R Z4664 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2148,Z5550,Z2148,Z2148⟩,⟨(R u57 Z2952 57),(R (R Z6990 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,Z4080,Z669,Z669⟩,⟨Z1517,(R (R Z4799 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2335,Z5907,Z2335,Z2335⟩,⟨Z3199,Z7372,Z3199,Z3199⟩⟩,⟨⟨(R u82 Z926 82),Z4292,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u80 Z1648 80),(R (R Z4895 u8 8) u72 72),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2573,Z6162,Z2573,Z2573⟩,Z3352⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3690,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1199,Z4532,Z1199,Z1199⟩,⟨(R u101 Z1903 101),Z5421,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2837 120),(R (R Z6884 u6 6) u70 70),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3885,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),Z4704,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2193 u44 44),Z5597,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7011 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4124,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1541,(R (R Z4823 u8 8) u72 72),Z1541,Z1541⟩,⟨(R Z2379 u112 112),(R (R Z6034 u6 6) u70 70),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3233,Z7673,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z973 91),Z4352,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1734 u38 38),Z5083,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2641 u116 116),Z6538,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z4364,Z985,Z985⟩,⟨Z1752,Z5091,Z1752,Z1752⟩,⟨(R u52 Z2649 52),Z6590,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z187,Z3708,Z187,Z187⟩,⟨Z1206,Z4546,Z1206,Z1206⟩,⟨(R u101 Z1936 101),Z5432,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,(R (R Z6892 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3980 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z4728,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2201 108),Z5606,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7024 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4140,Z739,Z739⟩,⟨Z1547,(R (R (R Z4831 u8 8) u72 72) u112 112),Z1547,Z1547⟩,⟨Z2385,(R (R Z6053 u6 6) u70 70),Z2385,Z2385⟩,⟨Z3247,Z7695,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1044 21),Z4414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1812 u103 103),Z5159,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 Z2706 37),(R (R Z6715 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3759,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1254,Z4586,Z1254,Z1254⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5489 u112 112),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R (R Z6915 u6 6) u70 70),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4008 u8 8) u72 72),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u21 Z1467 21),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5711,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u121 Z3137 121),Z7144,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z765,Z4190,Z765,Z765⟩,⟨(R u27 Z1572 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2427,(R (R Z6069 u6 6) u70 70),Z2427,Z2427⟩,⟨Z3276,Z7754,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3602,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1104 21),Z4462,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1840 u44 44),Z5330,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2762,Z6756,Z2762,Z2762⟩⟩,⟨⟨Z463,Z3821,Z463,Z463⟩,⟨(R u82 Z1351 82),Z4632,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2122,Z5521,Z2122,Z2122⟩,⟨(R u121 Z2941 121),(R (R Z6976 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z645,(R (R Z4044 u8 8) u72 72),Z645,Z645⟩,⟨Z1506,(R (R Z4786 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u101 Z2307 101),Z5776,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,Z7332,Z3181,Z3181⟩⟩,⟨⟨(R u82 Z910 82),Z4250,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1629 u16 16),(R (R Z4881 u8 8) u72 72),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2519 121),(R (R Z6095 u6 6) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3317,Z7835,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,Z4514,Z1180,Z1180⟩,⟨(R u37 Z1883 37),Z5379,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2797,Z6855,Z2797,Z2797⟩⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,⟨(R u91 Z1387 91),(R Z4671 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2156 108),Z5575,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2973 121),(R (R Z6996 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z681,Z4092,Z681,Z681⟩,⟨Z1524,(R (R Z4804 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2348,Z5962,Z2348,Z2348⟩,⟨Z3204,Z7644,Z3204,Z3204⟩⟩,⟨⟨(R u82 Z932 82),Z4318,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4903 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2586 82),Z6454,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 Z1008 52),Z4382,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1762,Z5109,Z1762,Z1762⟩,⟨(R u52 Z2656 52),Z6606,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z191,Z3719,Z191,Z191⟩,⟨(R (R Z1225 u8 8) u56 56),Z4554,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1960 37),Z5452,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2889 120),(R (R Z6898 u6 6) u70 70),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z560,(R (R Z3988 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1423 91),(R (R (R Z4744 u8 8) u72 72) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2209,Z5661,Z2209,Z2209⟩,⟨(R u52 Z3070 52),(R (R Z7029 u6 6) u70 70),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u80 Z751 80),Z4150,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1551,(R (R Z4839 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2392,(R (R Z6057 u6 6) u70 70),Z2392,Z2392⟩,⟨Z3258,Z7702,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1053 21),Z4422,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z1817 u103 103),Z5178,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 Z2714 37),(R (R Z6722 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3783,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4596 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u120 Z2049 120),Z5494,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u57 Z2929 57),(R (R Z6922 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4016 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1483,(R (R Z4767 u8 8) u72 72),Z1483,Z1483⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5737 u112 112),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z3144 121),Z7162,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4204,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1586 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6077 u6 6) u70 70),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R Z3288 u56 56),Z7768,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,Z4470,Z1136,Z1136⟩,⟨(R u108 Z1849 108),Z5338,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6762,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z475,Z3825,Z475,Z475⟩,⟨(R u27 Z1363 27),Z4646,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2135,Z5537,Z2135,Z2135⟩,⟨(R u121 Z2945 121),(R (R Z6981 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z651,Z4056,Z651,Z651⟩,⟨Z1510,(R (R Z4791 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u101 Z2316 101),(R Z5845 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3188,Z7341,Z3188,Z3188⟩⟩,⟨⟨(R u82 Z918 82),Z4262,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u80 Z1635 80),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2541,Z6122,Z2541,Z2541⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,Z4520,Z1184,Z1184⟩,⟨(R u101 Z1891 101),(R Z5402 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2827 u56 56),Z6869,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z508,Z3875,Z508,Z508⟩,⟨(R u91 Z1391 91),Z4684,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2160,Z5580,Z2160,Z2160⟩,⟨(R u121 Z2977 121),(R (R Z7001 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4102,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1530,(R (R Z4810 u8 8) u72 72),Z1530,Z1530⟩,⟨(R Z2354 u38 38),Z5998,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3208,Z7650,Z3208,Z3208⟩⟩,⟨⟨Z936,Z4326,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5037 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2597 52),Z6482,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1018 82),Z4390,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1785,Z5125,Z1785,Z1785⟩,⟨(R u52 Z2663 52),Z6678,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3743,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1232,(R Z4564 u112 112),Z1232,Z1232⟩,⟨(R u37 Z1970 37),Z5462,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2899 120),(R (R Z6905 u6 6) u70 70),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z3995 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z4753 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2253 108),Z5670,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3097 108),(R (R Z7036 u6 6) u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4162 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1558 27),(R (R Z4844 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2401,(R (R Z6061 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3263,Z7735,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4436,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1822,Z5214,Z1822,Z1822⟩,⟨(R u101 Z2729 101),(R (R Z6728 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u18 18),Z4614,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u121 Z2093 121),Z5506,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),(R (R Z6927 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R (R (R Z4024 u8 8) u72 72) u112 112),Z618,Z618⟩,⟨(R Z1498 u85 85),(R (R Z4774 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2281 37),Z5750,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3158,Z7182,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4214,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1596 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,(R (R Z6082 u6 6) u70 70),Z2443,Z2443⟩,⟨(R u120 Z3295 120),Z7786,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1149 21),Z4482,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1857,Z5362,Z1857,Z1857⟩,⟨(R u120 Z2781 120),Z6823,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z484,Z3840,Z484,Z484⟩,⟨(R u91 Z1378 91),(R Z4654 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2144 108),Z5546,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2949 57),(R (R Z6986 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z665,Z4072,Z665,Z665⟩,⟨Z1514,(R (R Z4796 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2325,Z5854,Z2325,Z2325⟩,⟨Z3196,Z7365,Z3196,Z3196⟩⟩,⟨⟨(R u82 Z923 82),Z4275,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u80 Z1644 80),(R (R Z4891 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2553 52),Z6134,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3339⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3668,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1196 u85 85),(R Z4527 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1899 101),Z5415,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2833 120),Z6876,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3881,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z4692,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2170,(R Z5591 u112 112),Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R (R Z7007 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,Z4116,Z707,Z707⟩,⟨Z1538,(R (R Z4815 u8 8) u72 72),Z1538,Z1538⟩,⟨(R Z2376 u112 112),(R (R Z6031 u6 6) u70 70),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3219,Z7661,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z967 91),(R Z4344 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z5073,Z1712,Z1712⟩,⟨Z2632,Z6526,Z2632,Z2632⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1029 82),Z4402,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1791,(R Z5141 u112 112),Z1791,Z1791⟩,⟨(R (R u52 Z2672 52) u56 56),Z6706,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3754,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u120 Z1240 120),Z4580,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z1974 37),Z5470,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z6909 u6 6) u70 70),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4002 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1446,(R (R Z4757 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u108 Z2263 108),Z5685,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3112 57),Z7135,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4180,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1565 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2407,(R (R Z6065 u6 6) u70 70),Z2407,Z2407⟩,⟨Z3268,Z7740,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4444 u112 112),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u52 Z1830 52),(R Z5293 u112 112),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2740 101),Z6743,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R Z4622 u112 112),Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z5511,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),(R (R Z6971 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4032 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,(R (R Z4781 u8 8) u72 72),Z1502,Z1502⟩,⟨(R u37 Z2291 37),(R Z5771 u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3174,Z7238,Z3174,Z3174⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4234,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨Z1606,(R (R Z4874 u8 8) u72 72),Z1606,Z1606⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6091 u6 6) u70 70),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3303,Z7803,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z4502,Z1158,Z1158⟩,⟨(R u37 Z1878 37),Z5372,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2793 120),Z6847,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z497,Z3859,Z497,Z497⟩,⟨(R u91 Z1382 91),(R Z4666 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2150,(R Z5566 u112 112),Z2150,Z2150⟩,⟨(R u57 Z2953 57),(R (R Z6991 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,Z4082,Z670,Z670⟩,⟨Z1518,(R (R Z4800 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2339,(R (R Z5953 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3200,Z7387,Z3200,Z3200⟩⟩,⟨⟨(R u82 Z927 82),Z4304,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u80 Z1649 80),(R (R Z4896 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u82 Z2574 82),Z6166,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3353⟩⟩,⟨⟨⟨Z175,Z3691,Z175,Z175⟩,⟨(R Z1200 u85 85),Z4534,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5424 u112 112),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u120 Z2839 120),(R (R Z6885 u6 6) u70 70),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3891,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),Z4706,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2194 u44 44),Z5598,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7013 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z716,Z4130,Z716,Z716⟩,⟨Z1542,(R (R Z4825 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2380,(R (R Z6035 u6 6) u70 70),Z2380,Z2380⟩,⟨Z3234,Z7675,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z977 91),Z4358,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1735 u38 38),Z5085,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2642 u116 116),Z6552,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z4366,Z989,Z989⟩,⟨Z1759,Z5099,Z1759,Z1759⟩,⟨(R u52 Z2650 52),Z6594,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3713,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1212,Z4548,Z1212,Z1212⟩,⟨(R u101 Z1937 101),Z5441,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2858 u103 103),(R (R Z6893 u6 6) u70 70),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3982 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z4730,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2203 108),Z5655,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7025 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z742,Z4142,Z742,Z742⟩,⟨Z1548,(R (R Z4836 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2386,(R (R Z6054 u6 6) u70 70),Z2386,Z2386⟩,⟨Z3251,Z7696,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1046 21),Z4415,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1813 u103 103),(R Z5165 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 Z2708 37),(R (R Z6719 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3760,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4588,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5491 u112 112),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),(R (R Z6916 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z605,(R (R Z4010 u8 8) u72 72),Z605,Z605⟩,⟨Z1470,(R (R Z4762 u8 8) u72 72),Z1470,Z1470⟩,⟨(R (R u108 Z2271 108) u112 112),Z5714,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z3138 121),Z7146,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z766,Z4194,Z766,Z766⟩,⟨(R u91 Z1580 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6070 u6 6) u70 70),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3277,Z7756,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3604,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,Z4464,Z1110,Z1110⟩,⟨Z1845,(R Z5333 u112 112),Z1845,Z1845⟩,⟨Z2771,Z6758,Z2771,Z2771⟩⟩,⟨⟨Z466,Z3822,Z466,Z466⟩,⟨Z1352,Z4640,Z1352,Z1352⟩,⟨Z2124,Z5532,Z2124,Z2124⟩,⟨(R u121 Z2942 121),(R (R Z6977 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,(R (R Z4046 u8 8) u72 72),Z647,Z647⟩,⟨Z1507,(R (R Z4787 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u101 Z2310 101),Z5780,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3182,Z7334,Z3182,Z3182⟩⟩,⟨⟨(R u82 Z911 82),Z4252,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1630 u16 16),(R (R Z4882 u8 8) u72 72),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u121 Z2525 121),(R (R Z6096 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3319,Z7836,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,Z4515,Z1181,Z1181⟩,⟨(R u37 Z1885 37),(R Z5397 u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,Z6857,Z2804,Z2804⟩⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,⟨(R u91 Z1388 91),(R Z4672 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),Z5576,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2974 121),(R (R Z6998 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z690,(R Z4094 u112 112),Z690,Z690⟩,⟨Z1526,(R (R (R Z4806 u8 8) u72 72) u112 112),Z1526,Z1526⟩,⟨(R Z2350 u38 38),Z5963,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3205,Z7646,Z3205,Z3205⟩⟩,⟨⟨(R u82 Z933 82),Z4322,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4969,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u82 Z2587 82),Z6458,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z1009 52),Z4383,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1763,Z5115,Z1763,Z1763⟩,⟨(R u52 Z2657 52),Z6610,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z192 u72 72),Z3722,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4558,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1961 37),Z5454,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2893 120),(R (R Z6899 u6 6) u70 70),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z565,(R (R Z3990 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1424 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2222,Z5662,Z2222,Z2222⟩,⟨(R Z3075 u44 44),(R (R Z7030 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u80 Z752 80),Z4152,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1552,(R (R Z4841 u8 8) u72 72),Z1552,Z1552⟩,⟨Z2394,(R (R Z6058 u6 6) u70 70),Z2394,Z2394⟩,⟨Z3259,Z7703,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1055 21),Z4426,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1818,Z5180,Z1818,Z1818⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6723 u6 6) u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4600,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z5496,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2930 121),(R (R Z6923 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z4020 u8 8) u72 72),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1494 u85 85),(R (R Z4768 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u108 Z2275 108) u112 112),Z5740,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u121 Z3149 121),Z7165,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4208,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1590 91),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2434 u103 103),(R (R Z6078 u6 6) u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3290 u56 56),Z7771,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1139 82),Z4474,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1851,Z5339,Z1851,Z1851⟩,⟨(R Z2778 u38 38),Z6773,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨(R u27 Z1369 27),Z4648,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2136,Z5540,Z2136,Z2136⟩,⟨Z2946,(R (R Z6982 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z654,Z4064,Z654,Z654⟩,⟨Z1511,(R (R (R Z4792 u8 8) u72 72) u112 112),Z1511,Z1511⟩,⟨(R u101 Z2317 101),(R Z5850 u112 112),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,Z7347,Z3192,Z3192⟩⟩,⟨⟨(R u82 Z920 82),Z4266,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u80 Z1640 80),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2542 52),Z6126,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3331⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨Z1193,Z4522,Z1193,Z1193⟩,⟨(R u101 Z1892 101),Z5403,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2829 u56 56),Z6872,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z509,Z3876,Z509,Z509⟩,⟨(R u91 Z1392 91),Z4686,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2161,Z5587,Z2161,Z2161⟩,⟨(R u121 Z2978 121),(R (R Z7003 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4104,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1533,(R (R Z4811 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2362,Z6018,Z2362,Z2362⟩,⟨Z3209,Z7652,Z3209,Z3209⟩⟩,⟨⟨(R u27 Z941 27),Z4334,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5065,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2600 52),Z6486,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,(R Z4394 u112 112),Z1021,Z1021⟩,⟨Z1786,Z5127,Z1786,Z1786⟩,⟨(R u52 Z2667 52),Z6688,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z300,Z3746,Z300,Z300⟩,⟨(R u120 Z1234 120),Z4568,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1971 37),Z5463,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2900 120),(R (R Z6906 u6 6) u70 70),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3996 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1428 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),Z5674,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3100 u116 116),Z7113,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4164 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1559 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,(R (R Z6062 u6 6) u70 70),Z2403,Z2403⟩,⟨Z3264,Z7736,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4438,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u52 Z1824 52),(R Z5215 u112 112),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2732 101),(R (R Z6729 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3811,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,Z4616,Z1330,Z1330⟩,⟨(R u121 Z2096 121),Z5507,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),(R (R Z6929 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,(R (R Z4026 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1499 u85 85),(R (R Z4776 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2284 37),Z5751,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3166,Z7186,Z3166,Z3166⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z4218,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u91 Z1597 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2449,(R (R Z6084 u6 6) u70 70),Z2449,Z2449⟩,⟨Z3297,Z7788,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1150 21),Z4484,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z1859 108),(R Z5366 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2790 120),Z6829,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z488,Z3841,Z488,Z488⟩,⟨(R u91 Z1379 91),(R Z4656 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2145 108),Z5548,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2950 57),(R (R Z6987 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,Z4076,Z666,Z666⟩,⟨Z1515,(R (R Z4797 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3197,Z7369,Z3197,Z3197⟩⟩,⟨⟨(R u82 Z924 82),Z4278,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u80 Z1646 80),(R (R Z4892 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2555 52),Z6138,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3341⟩⟩,⟨⟨⟨Z165,Z3670,Z165,Z165⟩,⟨(R Z1197 u85 85),(R Z4528 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1901 101),Z5416,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2834 120),Z6877,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3882,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),Z4700,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2181,Z5593,Z2181,Z2181⟩,⟨(R u121 Z2982 121),(R (R Z7008 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4118,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1539,(R (R Z4816 u8 8) u72 72),Z1539,Z1539⟩,⟨(R Z2377 u112 112),(R (R Z6032 u6 6) u70 70),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3231,Z7662,Z3231,Z3231⟩⟩,⟨⟨(R u91 Z970 91),Z4348,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1726,Z5076,Z1726,Z1726⟩,⟨Z2633,Z6534,Z2633,Z2633⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z4404,Z1032,Z1032⟩,⟨Z1799,Z5145,Z1799,Z1799⟩,⟨(R (R u52 Z2673 52) u56 56),Z6710,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3756,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u120 Z1242 120),Z4582,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2011,Z5472,Z2011,Z2011⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z6911 u6 6) u70 70),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4003 u8 8) u72 72),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1447,(R (R Z4758 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u108 Z2264 108),Z5696,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3118 57),Z7136,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,Z4183,Z761,Z761⟩,⟨(R u27 Z1566 27),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2408,(R (R Z6066 u6 6) u70 70),Z2408,Z2408⟩,⟨Z3270,Z7745,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z4446,Z1095,Z1095⟩,⟨Z1831,Z5315,Z1831,Z1831⟩,⟨(R Z2748 u85 85),Z6748,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z450 65),Z3817,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1347 82),(R Z4624 u112 112),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u121 Z2109 121),Z5515,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2938 121),(R (R Z6972 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4038 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,(R (R Z4782 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u37 Z2294 37),(R Z5772 u112 112),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3175,Z7251,Z3175,Z3175⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z4242,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨Z1619,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1619,Z1619⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6092 u6 6) u70 70),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨(R u120 Z3305 120),Z7807,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1160 21),Z4506,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1879 37),(R Z5375 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2794 120),Z6848,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,⟨(R u91 Z1383 91),(R Z4667 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2152,(R Z5567 u112 112),Z2152,Z2152⟩,⟨(R u57 Z2954 57),(R (R Z6992 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z671,Z4086,Z671,Z671⟩,⟨Z1519,(R (R Z4801 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2341,(R (R Z5954 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3201,Z7634,Z3201,Z3201⟩⟩,⟨⟨(R u82 Z929 82),Z4306,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u80 Z1651 80),(R (R Z4897 u8 8) u72 72),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u82 Z2577 82),Z6246,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3357⟩⟩,⟨⟨⟨Z176,Z3692,Z176,Z176⟩,⟨Z1201,Z4536,Z1201,Z1201⟩,⟨(R u101 Z1932 101),Z5426,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2841 120),(R (R Z6889 u6 6) u70 70),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3974 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z4708,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2195 u44 44),(R Z5601 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7014 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z722 u70 70),Z4132,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1543,(R (R Z4826 u8 8) u72 72),Z1543,Z1543⟩,⟨(R Z2381 u112 112),(R (R Z6036 u6 6) u70 70),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3240,Z7680,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z979 91),Z4360,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),Z5086,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2644 u116 116),Z6562,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39219 ok39219)
