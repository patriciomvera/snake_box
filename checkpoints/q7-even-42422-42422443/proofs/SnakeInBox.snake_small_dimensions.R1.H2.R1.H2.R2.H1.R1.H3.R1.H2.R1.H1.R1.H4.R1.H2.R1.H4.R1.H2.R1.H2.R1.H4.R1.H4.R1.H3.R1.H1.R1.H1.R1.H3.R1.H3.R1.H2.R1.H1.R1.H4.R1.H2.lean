import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s29630 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 141303956119745) (lf 8560136017098110894116) (lf 90119)) (node (lf 125905692598437) (lf 1144030863786229784) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 1117018065336205412) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 6936696422425988169736) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2877899257575230226438) (lf 109961363521547) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 59926672416781) (lf 9298239962830412316700) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 1112510063367127048) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 5903651734897633214476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 32437673631771) (lf 1008913530995081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 963886879764824104) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 806241100657721370) (lf 8255152219) (lf 8255152219)) (node (lf 8121131109) (lf 1152998479011627020) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592731) (lf 1144050657881211000) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548349) (lf 1080980470479323182) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 103366106398780) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180221) (lf 8117288053041151606810) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 8117459201921619902512) (lf 11074084997)) (node (lf 11745435815) (lf 6346436651858344083484) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 9371954913417183887446) (lf 141300197744801) (lf 141300197744801)) (node (lf 136905372803303) (lf 9445471630853560107016) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879424137) (lf 1026927927893983260) (lf 11879424137) (lf 11879424137)) (node (lf 103915728511141) (lf 8855220868584682405918) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079631) (lf 1112473779751305228) (lf 16175079631) (lf 16175079631)) (node (lf 4132570630350539702318) (lf 8191075021639542636556) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 2214830107) (lf 963877535526600768) (lf 2214830107) (lf 2214830107)) (node (lf 1098979476296319140) (lf 9298239969427482083368) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605853) (lf 1112510064977739808) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040503) (lf 8191075022739054264334) (lf 1040503) (lf 1040503))) (node (node (lf 53328528777241) (lf 900806797093486616) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311901) (lf 9298185932829023305780) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821471) (lf 127555362209896) (lf 17248821471) (lf 17248821471)) (node (lf 9445872510601273245884) (lf 990876587799576602) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 8707863105269526151228) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 8855220867485170778140) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 56080865017927) (lf 9372081032898448162936) (lf 56080865017927) (lf 56080865017927)) (node (lf 9150666052579048063176) (lf 8117459179931387346952) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3557007385) (lf 878296496611885096) (lf 3557007385) (lf 3557007385)) (node (lf 11745419407) (lf 8264916056523206393896) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 1112516660705427468) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132188991536) (lf 8191147079233580695564) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 4093878285) (lf 138551888470140) (lf 4093878285) (lf 4093878285)) (node (lf 2023591) (lf 1008922876307046444) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 990882084149420068) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 8117360104038119899150) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123708011454623) (lf 8264916047727113371672) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 1144024269400817728) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315726437) (lf 7305541231908302716936) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808625) (lf 8191147090228696973344) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 7379454317793297612932) (lf 3424633) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772016813) (lf 8855301932278463594524) (lf 15772016813) (lf 15772016813)) (node (lf 1695949) (lf 806229004821676040) (lf 1695949) (lf 1695949)) (node (lf 68727060930661) (lf 9445777875628221857800) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 878307491996762156) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 9297996775047603634216) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951430) (lf 846754799298174990) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 891789699415851020) (lf 2023669) (lf 2023669))) (node (node (lf 990879889489084556) (lf 1035951072684589152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622837) (lf 7084387489496965791790) (lf 16711622837) (lf 16711622837)) (node (lf 3542202753600629358622) (lf 1112510066051481648) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 9372081034554964132026) (lf 8191345238716696985614) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1859747) (lf 900825488791437336) (lf 1859747) (lf 1859747)) (node (lf 4362592287) (lf 9372062987713613070400) (lf 4362592287) (lf 4362592287)) (node (lf 1099008067021611172) (lf 8707502788712033533960) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 4759827490548327645248) (lf 9445624766435030515744) (lf 4759827490548327645248) (lf 4759827490548327645248))))) (node (node (node (node (lf 1106053) (lf 9482770506746634698944) (lf 8191345250811324891172) (lf 1106053)) (node (lf 125906229502117) (lf 9150593950447406153752) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 1144040762612105318) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500754985) (lf 8560009900915381501960) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892968591) (lf 1008913529116033048) (lf 13892968591) (lf 13892968591)) (node (lf 59927477723149) (lf 6346436652957855711262) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181903) (lf 1062947927477813256) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167116) (lf 7305604284502109274124) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3320675158540593283082) (lf 1135014320561684532) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 1532083) (lf 8412724196293774934056) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 1062947928685772826) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 6936669404126758780942) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 6420169582758764707864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 7084387492795500675124) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 1062958375723958342) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 8560027925209495666714) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 8191345257408394657840) (lf 1006706695)) (node (lf 15503515811) (lf 954855490448588828) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 9298240000213807661152) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835915945) (lf 8191147077034557440008) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1450125) (lf 1135014318951071772) (lf 1450125) (lf 1450125)) (node (lf 103915460010125) (lf 9150449838557864919070) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843405) (lf 1112477078286237708) (lf 1843405) (lf 1843405)) (node (lf 62129856946281) (lf 9445453618654073847820) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946378253) (lf 1080971125838446656) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 900815594528817196) (lf 1515699) (lf 1515699)) (node (lf 558499136593936412) (lf 1062947929088426016) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 2089207) (lf 9445453619753585475598) (lf 2089207) (lf 2089207))) (node (node (lf 432363708182921240) (lf 8855148807692109463576) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 68723570745373) (lf 9150449853951027707962) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101304993) (lf 129749754937395) (lf 15101304993) (lf 15101304993)) (node (lf 115457138711704186634616894) (lf 6493992592248802672672) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 21991843241990) (lf 3514795) (lf 8707854103567829532742) (lf 21991843241990)) (node (lf 101716705222821) (lf 8855247889082935050268) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023044231) (lf 135800423866400) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579047833768) (lf 9445624753240890982408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3489890328) (lf 109964250382376) (lf 3489890328) (lf 3489890328)) (node (lf 26941189365801) (lf 6641611585233067819048) (lf 26941189365801) (lf 26941189365801)) (node (lf 14765695186) (lf 1153019920293822476) (lf 14765695186) (lf 14765695186)) (node (lf 17248952557) (lf 9445525676248111906828) (lf 17248952557) (lf 17248952557))) (node (node (lf 85837127663781805736280076) (lf 125358553464843) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825639465) (lf 9371909854331165917228) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 1062947929356861476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 792711607125147662) (lf 8523849851) (lf 8523849851))) (node (node (lf 15100813469) (lf 954858788715085848) (lf 15100813469) (lf 15100813469)) (node (lf 139101174472877) (lf 9150593972437638709312) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280612) (lf 8707493781512778776584) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023743041) (lf 9445525687243228184608) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 15772115107) (lf 1008916278163537948) (lf 15772115107) (lf 15772115107)) (node (lf 1695939) (lf 1112477078017802248) (lf 1695939) (lf 1695939)) (node (lf 558507933760831588) (lf 5682236762817187397644) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 2214797321) (lf 1026927928967725100) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607919) (lf 8412580081105698816040) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 990890333842407438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 8707854071681992327180) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 954868685796278318) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 1044931877552939056) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 9445723835731228196878) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528357437477) (lf 116561655562264) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 131955624050800) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616103) (lf 6051225685288554807304) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304359002305) (lf 990879886334459936) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 8560289139485441769508) (lf 1204359)) (node (lf 8412490009117514285188) (lf 9372026936926361485336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288241712) (lf 1144052857240010876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66528037642281) (lf 6493992579054663139336) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805698701) (lf 1135014318682636312) (lf 10805698701) (lf 10805698701)) (node (lf 11879686285) (lf 8855193846986918133790) (lf 11879686285) (lf 11879686285)) (node (lf 1695943) (lf 135798813736968) (lf 1695943) (lf 1695943)) (node (lf 9298226494919463764140) (lf 8707556834106585333772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120409073885339) (lf 116561320296506) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074917) (lf 9371954888128416448552) (lf 4094074917) (lf 4094074917)) (node (lf 14967070931) (lf 806241101060374560) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 8707556835206096961550) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 900805697581842456) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 9150422829054728552500) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 1044956071842349148) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527069) (lf 8560081968405024210970) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 8560289146082511536176) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545760) (lf 8855473108646722584676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789388457) (lf 9445525674049088651272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1450145) (lf 109964250300446) (lf 1450145) (lf 1450145)) (node (lf 8707709976289488437388) (lf 1144024267119116318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974473) (lf 846775145632071692) (lf 1974473) (lf 1974473)) (node (lf 62129856913457) (lf 8117306059743079727116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 51129237069837) (lf 14228717579) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023609) (lf 900818893063749676) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 1153019921635999776) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121131113) (lf 8117306060842591354894) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805829789) (lf 954855490180153368) (lf 10805829789) (lf 10805829789)) (node (lf 106115557187741) (lf 9298167921729048674362) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 140749501890670) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 8191093047033168429088) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10268778631) (lf 3441009) (lf 999920070938050652) (lf 10268778631)) (node (lf 128104447385737) (lf 954865386053386268) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466157489704943750) (lf 630578718045208584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255299691) (lf 990866692194926600) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838725143) (lf 1026927928699289640) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 9297942731852075089960) (lf 62125695688745) (lf 62125695688745)) (node (lf 16376365269) (lf 806232303759261710) (lf 16376365269) (lf 16376365269)) (node (lf 16175145137) (lf 8560136003903971360780) (lf 16175145137) (lf 16175145137))) (node (node (lf 103914386186381) (lf 138552693776508) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543129) (lf 9150666019036560490540) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034719) (lf 1153057305299779620) (lf 53332690034719) (lf 53332690034719)) (node (lf 16980599019) (lf 8191201123528620867598) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454617) (lf 8264952076524132401176) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971869) (lf 9298185939426093072448) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081112293) (lf 5903597689503081414664) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590849) (lf 8560136014899087638560) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 128655344107682) (lf 8265105201110486532124) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925315) (lf 792708304630841352) (lf 1925315) (lf 1925315)) (node (lf 132507057873125) (lf 6936615359831718608908) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 3825410057) (lf 109964250431534) (lf 3825410057) (lf 3825410057)) (node (lf 12953460909) (lf 9371810772940340330536) (lf 12953460909) (lf 12953460909)) (node (lf 8120967193) (lf 1062947927880466446) (lf 8120967193) (lf 8120967193)) (node (lf 2056419) (lf 8707863078881247084556) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 1144039662764933220) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 116561655742510) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122610245099679) (lf 98418102747184) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658288700) (lf 8707908115977032499214) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 450388552724029474) (lf 1080973871933161496) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 12953575611) (lf 1026938376207237206) (lf 12953575611) (lf 12953575611)) (node (lf 127008828350631) (lf 8117261021547782684680) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304358904001) (lf 9445732852826087604256) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1153011673151160356) (lf 1597587)) (node (lf 3154452519) (lf 8264852999531353325596) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228420168508112928) (lf 1117015867118256224) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 540493534982864936) (lf 8191093033839028895752) (lf 540493534982864936) (lf 540493534982864936))) (node (node (lf 11879587983) (lf 109964250284060) (lf 11879587983) (lf 11879587983)) (node (lf 15906218149) (lf 8855211861385427648542) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 806222408020246540) (lf 13893165199) (lf 13893165199)) (node (lf 62129856897071) (lf 6493974566855176880140) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 981886983952629915) (lf 1116999922454822970) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 134702859460773) (lf 9371972902526925963304) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 891800691847618592) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 6493974567954688507918) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 8855139800492854706200) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977629) (lf 9371810779537410097204) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838113) (lf 120953661784115) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131196) (lf 8560136011600552755226) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 8191246184813662093372) (lf 13355786375)) (node (lf 57727112224777) (lf 954857689471877148) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 9372026979807314968678) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 8560136001704948105224) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403111059) (lf 1080971123556745246) (lf 10403111059) (lf 10403111059)) (node (lf 61027123585039) (lf 9371954882630858309662) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430150867) (lf 990890333708189708) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186161) (lf 9445471633052583362572) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6241394717) (lf 125357748936804) (lf 6241394717) (lf 6241394717)) (node (lf 1564839) (lf 8486367059599694495788) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 792723702357032996) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 738668411596603406) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106113677910169) (lf 8855193843688383250456) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021045) (lf 1008916280579457088) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772475619) (lf 5903588682303826657288) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 9445471644047699640352) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11342651529) (lf 3391859) (lf 1062977062791118952) (lf 11342651529)) (node (lf 8560118005452542083208) (lf 900825489059872796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012041) (lf 639585917299965960) (lf 15638012041) (lf 15638012041)) (node (lf 1925347) (lf 999873891449683976) (lf 1925347) (lf 1925347))) (node (node (lf 14429659287) (lf 1135014319756378152) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446957) (lf 9297969753449839362088) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376054807) (lf 1112479277443743758) (lf 6376054807) (lf 6376054807)) (node (lf 974947) (lf 8117459182130410602508) (lf 974947) (lf 974947))) (node (node (lf 121506840682637) (lf 1117010368419266646) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639513) (lf 6862999539014284247086) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 891811144321777712) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816731) (lf 9445579720543152078862) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 7896044216647034552344) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 9150666030031676768320) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008067021611234) (lf 7305550239107557474312) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926621089889) (lf 8117459193125526880288) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 207182076540174342) (lf 3441023) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 26941055082509) (lf 9371954881531346681884) (lf 26941055082509) (lf 26941055082509)) (node (lf 1941709) (lf 846775145363636232) (lf 1941709) (lf 1941709)) (node (lf 130307900350637) (lf 8559928838321111941132) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 101165338640520) (lf 878304193998700596) (lf 101165338640520) (lf 101165338640520)) (node (lf 16174817457) (lf 1035937876733116456) (lf 16174817457) (lf 16174817457)) (node (lf 8053768216) (lf 720660606197432346) (lf 8053768216) (lf 8053768216)) (node (lf 1859763) (lf 1044912086746726412) (lf 1859763) (lf 1859763))) (node (node (lf 122608365609119) (lf 1117024662070427760) (lf 122608365609119) (lf 122608365609119)) (node (lf 16845873339) (lf 1080973873409556526) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161194702) (lf 999902483382517820) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768237) (lf 6051252716781923729434) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99517413499043) (lf 1008922874964869144) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 1117015866312949856) (lf 12819325103) (lf 12819325103)) (node (lf 1108013067185733798) (lf 693629116787933192) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 141304224751809) (lf 9445795903220870905888) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171700960) (lf 8707709969688055742500) (lf 155655)) (node (lf 125906229469349) (lf 8412724187497681911832) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 1144039663100477540) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 7305631303900850290696) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671480967) (lf 109964250251288) (lf 10671480967) (lf 10671480967)) (node (lf 33538124849165) (lf 9298275991627431346204) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1112511162878771208) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 6051225687487578062860) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50029859676187) (lf 1026927929504596020) (lf 50029859676187) (lf 50029859676187)) (node (lf 417827) (lf 1008922876038610984) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 846761396367941658) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 5903651735997144842254) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218043535) (lf 1144052856904466556) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026805) (lf 9150620984139798331438) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 990900775847247923) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067049149) (lf 8560009910810986151962) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074117765) (lf 3522857) (lf 8191246178216592326704) (lf 11074117765)) (node (lf 11342766215) (lf 6420223628153316507676) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728441) (lf 9372026971011221946454) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404873) (lf 6936768480020026228744) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155209) (lf 1035935127148740636) (lf 1155209) (lf 1155209)) (node (lf 130304007577765) (lf 900825489194090526) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843407) (lf 720652909616037900) (lf 1843407) (lf 1843407)) (node (lf 4649083970763082022958) (lf 8560009903114404757516) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 18143888236557) (lf 1008913531800387648) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098981675319574692) (lf 9372026945722454507560) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725987057693) (lf 999887084515123232) (lf 68725987057693) (lf 68725987057693)) (node (lf 974951) (lf 8560009904213916385294) (lf 974951) (lf 974951))) (node (node (lf 53330676293661) (lf 954849992621932568) (lf 53330676293661) (lf 53330676293661)) (node (lf 33538661785629) (lf 9298239976024551850036) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321377) (lf 1153049056546455603) (lf 15101321377) (lf 15101321377)) (node (lf 2089087) (lf 999883787054333978) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 999902478752006204) (lf 13356032135)) (node (lf 97318121824421) (lf 6862999529118679597084) (lf 97318121824421) (lf 97318121824421)) (node (lf 47284235067398) (lf 135798813253640) (lf 47284235067398) (lf 47284235067398)) (node (lf 9150666052579048063144) (lf 8191246156226359771144) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1879244818) (lf 878300894658461736) (lf 1879244818) (lf 1879244818)) (node (lf 12819226767) (lf 8855211866882985787432) (lf 12819226767) (lf 12819226767)) (node (lf 14698569875) (lf 1062947927746248716) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347177) (lf 8560081960708442816524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6241361933) (lf 139651400097918) (lf 6241361933) (lf 6241361933)) (node (lf 2023575) (lf 1080980470345105452) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 999889283538378788) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 8191147080333092323342) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805813401) (lf 8412490000317058220056) (lf 10805813401) (lf 10805813401)) (node (lf 106115557138589) (lf 1008922877649223744) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971941) (lf 8117197971152999383048) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808609) (lf 8560081971703559094304) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 15772000419) (lf 9150449837458353291292) (lf 15772000419) (lf 15772000419)) (node (lf 1679555) (lf 1112473779482869768) (lf 1679555) (lf 1679555)) (node (lf 62129722662957) (lf 1062924286232985608) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429642887) (lf 109964250415148) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 900825489865179176) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951382) (lf 846775145766289422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056437) (lf 9445624755439914237964) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615939724) (lf 1080987068958376032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526441) (lf 9150422825756193669166) (lf 12953526441) (lf 12953526441)) (node (lf 4649011904371877330974) (lf 999895880608145456) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 2072701) (lf 8560280120191559106574) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 954868684319883288) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 9372081002112122585152) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 639585921259388936) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 8191345248612301635616) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204357) (lf 9482770504547611443392) (lf 8560280132286187012132) (lf 1204357)) (node (lf 125906229436549) (lf 9298167903037351002136) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567457) (lf 1117024662405972080) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642341) (lf 8707583853505326350344) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113811198828687) (lf 1035935126880305176) (lf 113811198828687) (lf 113811198828687)) (node (lf 90673421238059478307602444) (lf 6420223629252828135454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449862223) (lf 1112518859460280328) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167084) (lf 8117261023746805940236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421711769747) (lf 1144021519816441908) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 8855446054063609479208) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 84669777731610) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 7305604285601620901902) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104918) (lf 6641530511643681980440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 954865387663999028) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 1153030368271532102) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 7305703371390492999706) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 8560280138883256778800) (lf 4764803079)) (node (lf 11745419399) (lf 8264898035527627112476) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 9372026976508780085344) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608430249) (lf 8560081958509419560968) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11879587977) (lf 1144021518205829148) (lf 11879587977) (lf 11879587977)) (node (lf 130304812884133) (lf 963880282023968798) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974477) (lf 806234502648332300) (lf 1974477) (lf 1974477)) (node (lf 70926084202605) (lf 6493992581253686394892) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4093878299) (lf 1116999922857476160) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 8264925065921484406828) (lf 1564857) (lf 1564857)) (node (lf 68175962783772) (lf 1112518861070893088) (lf 68175962783772) (lf 68175962783772)) (node (lf 2023655) (lf 6493992582353198022670) (lf 2023655) (lf 2023655))) (node (node (lf 432380750814494744) (lf 9297870665461944008728) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 2361457992901419434012) (lf 9371810782835944980538) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 141302345474209) (lf 129754385465452) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358756543) (lf 6936714450018637217824) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1610686470) (lf 3391845) (lf 9445723866517553774662) (lf 1610686470)) (node (lf 128104984289445) (lf 9150395794262824747036) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466157489772093634) (lf 135802302988339) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052578913616040) (lf 8191345235418162102280) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1237015) (lf 116561320149032) (lf 1237015) (lf 1237015)) (node (lf 35737416622125) (lf 7084333443002902364200) (lf 35737416622125) (lf 35737416622125)) (node (lf 134155184283858) (lf 1153057303689166860) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347121) (lf 7305757406889440149516) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521223397517) (lf 125358554243172) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639449) (lf 8855446056262632734764) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 90167335870500) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615675) (lf 9445525677347623534606) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454621) (lf 8264925054926368129048) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472861) (lf 9298167925027583557696) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132963) (lf 630578722004631560) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023611969) (lf 7305757417884556427296) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1879154698) (lf 3391869) (lf 1879154698) (lf 1879154698)) (node (lf 102266259734690) (lf 1144024266984898588) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794255) (lf 738665109102297096) (lf 1794255) (lf 1794255)) (node (lf 504463088763568172) (lf 5903597691702104670220) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 270361) (lf 1080971124496269356) (lf 270361) (lf 270361)) (node (lf 16174686383) (lf 8855301938875533361192) (lf 16174686383) (lf 16174686383)) (node (lf 8120967255) (lf 1112510063769780238) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 990868891218182156) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 1080989267981631588) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 8265006131814288850990) (lf 16711622825) (lf 16711622825)) (node (lf 123710025097375) (lf 1044933531652653104) (lf 123710025097375) (lf 123710025097375)) (node (lf 68726792364093) (lf 8707863079980758712334) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894308389) (lf 963880281621315608) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 136353670561912) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 6493947543058389352456) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969585) (lf 9445723845626832846880) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 999889284612472868) (lf 1335431)) (node (lf 8412526037914533249156) (lf 7084261378811794538524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241696) (lf 1008923978503028822) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 540493534982881380) (lf 6936714436824497684488) (lf 540493534982881380) (lf 540493534982881380))) (node (node (lf 1171597) (lf 878294296783290396) (lf 1171597) (lf 1171597)) (node (lf 15906250925) (lf 7084324430306089467934) (lf 15906250925) (lf 15906250925)) (node (lf 1827023) (lf 1153019920025387016) (lf 1827023) (lf 1827023)) (node (lf 9298240007367613317292) (lf 693631315811188748) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073901723) (lf 1008913531397734458) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593337380) (lf 8486529186987256873000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 1112485875721568288) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 693632415322816526) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 954848893110288408) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860077) (lf 8265006135112823734324) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 1044956067815817308) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527037) (lf 792718204194914330) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 8707863098672456384560) (lf 9597689991)) (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 9150621013826612281444) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899593) (lf 7305757404690416893960) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 792721504878035080) (lf 116561320067102) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1433647) (lf 8265105202209998159902) (lf 1433647) (lf 1433647)) (node (lf 1974497) (lf 1112492471449255948) (lf 1974497) (lf 1974497)) (node (lf 70926084202545) (lf 8560027917512914272268) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51131384569883) (lf 14228717763) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564851) (lf 7084387488397454164012) (lf 1564851) (lf 1564851)) (node (lf 123709890977949) (lf 1153057305031344160) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034793) (lf 8191093037137563779086) (lf 8658034793) (lf 8658034793))) (node (node (lf 106113677910173) (lf 8264898033328603856920) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472891) (lf 9298185936127558189114) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181492323) (lf 140754065293422) (lf 7181492323) (lf 7181492323)) (node (lf 1153061708849987774) (lf 8560027928508030550048) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11342520455) (lf 3457393) (lf 1062970465721352284) (lf 11342520455)) (node (lf 6789194545579406164104) (lf 8264979100320919928860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15638012103) (lf 806221308240166920) (lf 15638012103) (lf 15638012103)) (node (lf 15906726115) (lf 9445723832432693313544) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893331) (lf 1035935127954047016) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446959) (lf 6862999535715749363752) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1112477078420455438) (lf 1761367) (lf 1761367)) (node (lf 17248952497) (lf 8707709956493916209164) (lf 17248952497) (lf 17248952497))) (node (node (lf 121506572230797) (lf 139652205404286) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 9298239971626505338924) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 846773490995847216) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599003) (lf 8560136005003482988558) (lf 16980599003) (lf 16980599003))) (node (node (lf 15101075617) (lf 9297969744653746339864) (lf 15101075617) (lf 15101075617)) (node (lf 139100905906333) (lf 8855473088855513284672) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132901) (lf 6051171642093026263048) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889525345) (lf 8707709967489032486944) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11611119757) (lf 3359103) (lf 11611119757) (lf 11611119757)) (node (lf 128655344124066) (lf 9371909845535072895004) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925339) (lf 806241099449761800) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 7305550241306580729868) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828750302635278472) (lf 1080971124630487086) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607917) (lf 116561655693352) (lf 132504104607917) (lf 132504104607917)) (node (lf 8053850198) (lf 1112518859862933518) (lf 8053850198) (lf 8053850198)) (node (lf 2056403) (lf 999876090472939532) (lf 2056403) (lf 2056403))) (node (node (lf 86441664369572614550798358) (lf 1080990367493259366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 1008916279371497518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612319) (lf 891816085010481203) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672121417788) (lf 1062927584767868942) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 450388552992464930) (lf 1117002668952191000) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 12953575599) (lf 1080981571735781462) (lf 12953575599) (lf 12953575599)) (node (lf 1108013067185963206) (lf 8191047997842755108872) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 141304358772929) (lf 8707908125872637149216) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597603) (lf 3375401) (lf 8191201142220318539824) (lf 1597603)) (node (lf 6912548903) (lf 8855148809891132719132) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 1080990368634110054) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404901) (lf 8560027915313891016712) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1319055) (lf 116561320050716) (lf 1319055) (lf 1319055)) (node (lf 12684992653) (lf 9371720695450234617886) (lf 12684992653) (lf 12684992653)) (node (lf 14966972559) (lf 639588120886624268) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574767) (lf 6936696424625011425292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 981886983818403986) (lf 1144021520219095098) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571364) (lf 8855473075661373751336) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9224371956933029675162) (lf 1112497970349654048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 6936696425724523053070) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 9150287705672744402968) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311925) (lf 1026930678283665460) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321437) (lf 135804450881628) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513900345000124) (lf 8707709964190497603610) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 8191345264005464424508) (lf 10134610055)) (node (lf 57727649128457) (lf 6641611578635998052380) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 9298276037806919712880) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 8707709954294892953608) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 1116999920575774750) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 6641602578033813061672) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1112510063635562508) (lf 14698586323) (lf 14698586323)) (node (lf 70926084153393) (lf 6936768482219049484300) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 33537319477261) (lf 126457260564582) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564823) (lf 8855301941074556616748) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 846766893926080548) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 9445471634152094990350) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863954585) (lf 9371702677753190219800) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399599773) (lf 1035937878343729216) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 6051162634893771505672) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 6936768493214165762080) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13490135177) (lf 3539315) (lf 9445795942803289505896) (lf 13490135177)) (node (lf 8560118009301034123400) (lf 954868684588318748) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127556839325832) (lf 806222407751811080) (lf 127556839325832) (lf 127556839325832)) (node (lf 2056427) (lf 9445732839631948070920) (lf 2056427) (lf 2056427))) (node (node (lf 10671546515) (lf 1144021519011135528) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 7084387486198430908456) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 792711603165724686) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007715) (lf 8191246158425383026700) (lf 1007715) (lf 1007715))) (node (node (lf 121508719763613) (lf 1135024766928781398) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526453) (lf 7084360467899201519662) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 1112497971423395888) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816699) (lf 8117459183229922230286) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351843) (lf 8264979098121896673304) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 9298239982621621616704) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040484) (lf 8117206978352254140424) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926621089857) (lf 8191246169420499304480) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 351297264616030214) (lf 3473791) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 59926672416805) (lf 8855473069064303984668) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679501) (lf 891787497708085256) (lf 1679501) (lf 1679501)) (node (lf 139104127639725) (lf 8707502790911056789516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 828750302635278472) (lf 878307492533633076) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497320616) (lf 1080973873006903336) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8053850136) (lf 806232304564568090) (lf 8053850136) (lf 8053850136)) (node (lf 1728691) (lf 9445777877827245113356) (lf 1728691) (lf 1728691))) (node (node (lf 87421577519247) (lf 1135039060579942512) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 1117002670428586030) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 1112511166368432188) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768221) (lf 6493974574551758274586) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125906229436579) (lf 1080980469002928152) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 1144037464077221984) (lf 12819325087) (lf 12819325087)) (node (lf 1108012517094375590) (lf 9445426594857286320136) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224686273) (lf 8117360116132747804708) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 286727) (lf 9482770506747171700928) (lf 8117459195324550135844) (lf 286727)) (node (lf 125905424130181) (lf 8486511163792654336024) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 1080990367828803686) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 8117288043145546956808) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222791) (lf 116561320017944) (lf 11745222791) (lf 11745222791)) (node (lf 59927477723173) (lf 9372062967922403770396) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 1044933528968298504) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590605) (lf 6493947545257412608012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3320549056651515281418) (lf 1080971125033140276) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 417811) (lf 1080980470076669992) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 891797393312735258) (lf 8255168603) (lf 8255168603)) (node (lf 8389566565) (lf 6051225688587089690638) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592719) (lf 5829873772398985314328) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026797) (lf 9298194936729743179822) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 1044943977214443590) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 8707583863400931000346) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 90169349832837) (lf 3522861) (lf 8560181059691454447664) (lf 90169349832837)) (node (lf 15503532199) (lf 7084306414808068325404) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 8855464099248444571744) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789404841) (lf 7305703361494888349704) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879587981) (lf 1080971123422527516) (lf 11879587981) (lf 11879587981)) (node (lf 130304812916909) (lf 8265006123018195828766) (lf 130304812916909) (lf 130304812916909)) (node (lf 1974479) (lf 806232303625043980) (lf 1974479) (lf 1974479)) (node (lf 4649083970762813587502) (lf 8707583855704349605900) (lf 4649083970762813587502) (lf 4649083970762813587502))) (node (node (lf 33537319477275) (lf 1026927930309902400) (lf 33537319477275) (lf 33537319477275)) (node (lf 516153) (lf 9298275998224501112872) (lf 516153) (lf 516153)) (node (lf 68176164135002) (lf 1044923081459916832) (lf 68176164135002) (lf 68176164135002)) (node (lf 974935) (lf 8707583856803861233678) (lf 974935) (lf 974935))) (node (node (lf 53330676293657) (lf 8264852997332330070040) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 8265006138411358617658) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 1153049059969204328) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726687) (lf 1062934181837635610) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 1153024867290693692) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 7084360458003596869660) (lf 92919941079177) (lf 92919941079177)) (node (lf 56080328089606) (lf 135799215906830) (lf 56080328089606) (lf 56080328089606)) (node (lf 8855486620552901755048) (lf 8707754990291166740488) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3489857554) (lf 878304193193394216) (lf 3489857554) (lf 3489857554)) (node (lf 855780697969049742) (lf 9297933724652820332584) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043744303020015894674) (lf 76973196337164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177961) (lf 8707655913298387664908) (lf 16175177961) (lf 16175177961))) (node (node (lf 6241624093) (lf 117661972848726) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361316282518) (lf 1117009267364134956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265136760400524181660) (lf 1044933530847346724) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 8560081961807954444302) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123705863938201) (lf 8855211858086892765208) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472885) (lf 1080980471687282752) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047258149) (lf 8190984947447971807240) (lf 7047258149) (lf 7047258149)) (node (lf 70927023808577) (lf 8707655924293503942688) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 122891) (lf 3473785) (lf 122891) (lf 122891)) (node (lf 15772115117) (lf 9371810766343270563868) (lf 15772115117) (lf 15772115117)) (node (lf 1794253) (lf 720650710592782344) (lf 1794253) (lf 1794253)) (node (lf 68727060930605) (lf 9445795890026731372552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 116561320181804) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 954868685393625128) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 1112492471583473678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007267) (lf 8191345237617185357836) (lf 2007267) (lf 2007267))) (node (node (lf 990895282651873420) (lf 1117015865977405536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 9297996778346138517550) (lf 12953526425) (lf 12953526425)) (node (lf 4649011904371608895518) (lf 999897535378866224) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 70926889492573) (lf 8707854072781503954958) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 24741763391523) (lf 8265006119719660945432) (lf 24741763391523) (lf 24741763391523)) (node (lf 4228341807) (lf 123159531028576) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616163) (lf 9445372551661757775880) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304359002353) (lf 8560280130087163756576) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335429) (lf 9482761497348356702400) (lf 8707854084876131860516) (lf 1335429)) (node (lf 6641602578041397330052) (lf 9371954879332323426328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862469153) (lf 1144046260170244208) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454227497) (lf 720650714552205320) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 927837191354310790) (lf 1080971123154092056) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879686309) (lf 7084306415907579953182) (lf 11879686309) (lf 11879686309)) (node (lf 6375989263) (lf 74774173081608) (lf 6375989263) (lf 6375989263)) (node (lf 8855504637150434525356) (lf 8191048000041778364428) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008792731) (lf 878307492936286266) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 9150593959243499175976) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 738678303241830432) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 8117261024846317568014) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104910) (lf 6862891440528599253016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504349) (lf 8264979113515059462196) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 1153057307581481030) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 8117360110635189665818) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 8707854091473201627184) (lf 4764852231)) (node (lf 15503581351) (lf 8486258964412544385052) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 9298276029010826690656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136905372803301) (lf 8707655911099364409352) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1319049) (lf 878294296917508126) (lf 1319049) (lf 1319049)) (node (lf 130303739076749) (lf 1008916278297755678) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079625) (lf 806241099718197260) (lf 16175079625) (lf 16175079625)) (node (lf 62129856946225) (lf 6936714439023520940044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6241361947) (lf 1135014321366990912) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 6862999537914772619308) (lf 1515687) (lf 1515687)) (node (lf 68176164134940) (lf 87968312614944) (lf 68176164134940) (lf 68176164134940)) (node (lf 2023639) (lf 6936714440123032567822) (lf 2023639) (lf 2023639))) (node (node (lf 432380750814478360) (lf 9371657641756916432920) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 106115557187765) (lf 1008916280176803898) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821409) (lf 135805524623468) (lf 17248821409) (lf 17248821409)) (node (lf 1153061709118619870) (lf 7305649331493499338784) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 2684428294) (lf 3457381) (lf 9445795924111591833670) (lf 2684428294)) (node (lf 101716168319113) (lf 9371756723147742019612) (lf 101716168319113) (lf 101716168319113)) (node (lf 7896134315035445444742) (lf 135802974158899) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 8560280116893024223240) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 963877533915988008) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688749) (lf 8264925063722461151272) (lf 62125695688749) (lf 62125695688749)) (node (lf 16376307922) (lf 693632411363393550) (lf 16376307922) (lf 16376307922)) (node (lf 16175177905) (lf 8117414146134136815628) (lf 16175177905) (lf 16175177905))) (node (node (lf 103914654638235) (lf 131955624009840) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639541) (lf 9150593961442522431532) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 98417297440804) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523833403) (lf 7305757407988951777294) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953329817) (lf 6862999526919656341528) (lf 12953329817) (lf 12953329817)) (node (lf 103915996946589) (lf 9371954901322555981888) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108474425509) (lf 9445363544462503018504) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590897) (lf 8117414157129253093408) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2952896522) (lf 3416479) (lf 2952896522) (lf 2952896522)) (node (lf 128654538801314) (lf 1008922875233304604) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925327) (lf 806234502379896840) (lf 1925327) (lf 1925327)) (node (lf 558507933760831532) (lf 6051171644292049518604) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 204809) (lf 1144021519279570988) (lf 204809) (lf 204809)) (node (lf 106114751766697) (lf 9150449844055423057960) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272537) (lf 1044933529370951694) (lf 6510272537) (lf 6510272537)) (node (lf 2023635) (lf 9445723834631716569100) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165851) (lf 1117018065000661092) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 8486367060699206123566) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 1044931878560006192) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 999877189984567310) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 55528894341157) (lf 1008916277895102488) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 139652205445246) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 6936669400828223897608) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969569) (lf 8560289137286418513952) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 8707908128071660404772) (lf 1597575)) (node (lf 8412526040113556504708) (lf 954849992890368028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288176160) (lf 1117010369560117334) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 504460889471877160) (lf 7305649318299359805448) (lf 504460889471877160) (lf 504460889471877160))) (node (node (lf 11879440521) (lf 878304192388087836) (lf 11879440521) (lf 11879440521)) (node (lf 12684992677) (lf 7895981169550786134046) (lf 12684992677) (lf 12684992677)) (node (lf 1695887) (lf 1153057303420731400) (lf 1695887) (lf 1695887)) (node (lf 62129856929839) (lf 9445426597056309575692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 837756402579759250) (lf 1035935129162006586) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 8855464068462118993960) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 846764694902824992) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 9445426598155821203470) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 7895909108658213191704) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860061) (lf 8855301945472603127860) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 1112516666074136668) (lf 6510321697) (lf 6510321697)) (node (lf 139104664395965) (lf 8117414153830718210074) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 999895881682239536) (lf 10134560903)) (node (lf 26940786647049) (lf 6862963500321660567580) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933327044768) (lf 9150666049822886068324) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899561) (lf 8117414143935113560072) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 963877533244899358) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 8486511167091189219358) (lf 61026184060943) (lf 61026184060943)) (node (lf 1080987069697327304) (lf 891811141905858572) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 70926084186217) (lf 8707601870102859120652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2214830093) (lf 117661167542358) (lf 2214830093) (lf 2214830093)) (node (lf 1466535) (lf 954868685662060588) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 792723697793630244) (lf 139103053766869) (lf 139103053766869)) (node (lf 8121032761) (lf 8560027918612425900046) (lf 8121032761) (lf 8121032761))) (node (node (lf 123705863954589) (lf 8412471985918548705304) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399665325) (lf 9298239979323086733370) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 5239505895649074839560) (lf 15504023779) (lf 15504023779)) (node (lf 1148555360443547838) (lf 8707601881097975398432) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10268778629) (lf 3482023) (lf 1062971565232980062) (lf 10268778629)) (node (lf 8560118009301034123428) (lf 8855274910680699322396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512009) (lf 630578722608611336) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 8560289124092278980616) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671562903) (lf 1080971124227833896) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 7084360464600666636328) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054867) (lf 738668407637180430) (lf 6376054867) (lf 6376054867)) (node (lf 1153054011597586608) (lf 846753703142064140) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 121508719730843) (lf 1008923977362178134) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825541145) (lf 9372026947921477763116) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 846775148047990832) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 8707709957593427836942) (lf 16980598971) (lf 16980598971))) (node (node (lf 8265006124671624773784) (lf 900822190256504856) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697964) (lf 9298194946625347829824) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705812644005) (lf 6493893499862860808200) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889525313) (lf 846764698258341920) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 1053962173398220994) (lf 1112485874110955528) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507057873069) (lf 8117206980551277395980) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87971199107208) (lf 1116999921649516590) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953460905) (lf 1008916278968844328) (lf 12953460905) (lf 12953460905)) (node (lf 6443155480) (lf 98415821045774) (lf 6443155480) (lf 6443155480)) (node (lf 2056371) (lf 9445732841830971326476) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615247) (lf 1117019164512288870) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819341499) (lf 1026930677881012270) (lf 12819341499) (lf 12819341499)) (node (lf 140202699579599) (lf 990895278289027123) (lf 140202699579599) (lf 140202699579599)) (node (lf 114852565098911132447113276) (lf 9445795893325266255886) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 450388552992489509) (lf 1144024266716463128) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 12953575583) (lf 1117010368754810966) (lf 12953575583) (lf 12953575583)) (node (lf 1108013067185963174) (lf 8559982879317617229832) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304224751857) (lf 9445777888822361391136) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 873787397950718084) (lf 3408169) (lf 8707709976285125509168) (lf 873787397950718084)) (node (lf 6912598055) (lf 9297870667660967264284) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744829) (lf 1144046260975550576) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835916005) (lf 8707601867903835865096) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1450127) (lf 963877533110681628) (lf 1450127) (lf 1450127)) (node (lf 15906349229) (lf 7084333437505344225310) (lf 15906349229) (lf 15906349229)) (node (lf 15101190345) (lf 1112467182681440268) (lf 15101190345) (lf 15101190345)) (node (lf 69826438291503) (lf 7305631306099873546252) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983952621714) (lf 109964250579008) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9002857885867424759972) (lf 9150620980841263448104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 990879885126164512) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 7305631307199385174030) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293663) (lf 6198817661073102192664) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221912093) (lf 1144024268595511348) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490653) (lf 1112516666208354398) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513899808129212) (lf 846761399723458586) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 990895279497248828) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 7084333436405832597532) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1859779) (lf 9372063014101892137072) (lf 1859779) (lf 1859779)) (node (lf 132506789159081) (lf 846751504118808584) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 945853788618670227) (lf 1135014319085289502) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243183) (lf 7084324435803647606824) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 999897532962947084) (lf 14295916691) (lf 14295916691)) (node (lf 13577380161132323242088) (lf 7305703363693911605260) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 51129505521677) (lf 131954818703472) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023615) (lf 9371810775139363586092) (lf 2023615) (lf 2023615)) (node (lf 139103322218701) (lf 846775147242684452) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284712) (lf 6936768483318561112078) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12953329823) (lf 900814493674995736) (lf 12953329823) (lf 12953329823)) (node (lf 139100906021037) (lf 1080973874617516096) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 6493884492663606050824) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841377) (lf 7305703374689027883040) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13490266249) (lf 3375481) (lf 1153051255569760364) (lf 13490266249)) (node (lf 8560118009301034107016) (lf 7896071240443822080028) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 876635) (lf 639585921863368712) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 878300894926897196) (lf 14429642899) (lf 14429642899)) (node (lf 504430099387744296) (lf 8412553059507934543912) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 122609976631447) (lf 806241099852414990) (lf 122609976631447) (lf 122609976631447)) (node (lf 811059) (lf 8560181039900245147660) (lf 811059) (lf 811059))) (node (node (lf 121508719730829) (lf 1144031966183538774) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622761) (lf 9150395804158429397038) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 990888681219186736) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 8560181040999756775438) (lf 16846250171) (lf 16846250171))) (node (node (lf 15235063971) (lf 9150422813661565763608) (lf 15235063971) (lf 15235063971)) (node (lf 4362592315) (lf 9372026958916594040896) (lf 4362592315) (lf 4362592315)) (node (lf 1099005867797004452) (lf 8190993954647226564616) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926620958785) (lf 8560181050895361425440) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 351306060709052422) (lf 3539327) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 33538393350157) (lf 9150620974244193681436) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906611405) (lf 1112497968739041288) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 639588120282644492) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101165808427144) (lf 109964250480692) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466419) (lf 1117002670025932840) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1112477079225761818) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 1062926485256241164) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014032031887) (lf 1144046259834699888) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 1144024268192858158) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194654) (lf 1044938474622779443) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768189) (lf 6936696432321592819738) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 99517413531813) (lf 1117009266021957656) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1035953272043389028) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 6051252706886319079432) (lf 1908841) (lf 1908841)) (node (lf 141304224555201) (lf 8560081973902582349860) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 18692905713670) (lf 9482770506747171569856) (lf 9445624768634053771300) (lf 18692905713670)) (node (lf 99517413499013) (lf 8855446045267516456984) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221944865) (lf 1117019164847833190) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243881) (lf 8191075019440519381000) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745353871) (lf 963877532842246168) (lf 11745353871) (lf 11745353871)) (node (lf 59926403915789) (lf 9372080982320913285148) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 1112516660436992008) (lf 7449731143) (lf 7449731143)) (node (lf 139104127590573) (lf 6936669403027247153164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3320675157441081655306) (lf 1116999922052169780) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 1482931) (lf 1117009267095699496) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 990876586591281178) (lf 6376087579) (lf 6376087579)) (node (lf 8389566517) (lf 6493947546356924235790) (lf 8389566517) (lf 8389566517))) (node (node (lf 7010483411371519295630) (lf 6198808653873847435288) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026781) (lf 9298276001523035996206) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 1044943973187911750) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719069) (lf 720660610156855322) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3375413) (lf 8707755012281399296048) (lf 1105927)) (node (lf 11745419427) (lf 900812294920142876) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728417) (lf 9150666047623862812768) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835915977) (lf 8117360100739585015816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1319053) (lf 1116999920441557020) (lf 1319053) (lf 1319053)) (node (lf 130304007577741) (lf 8855301933377975222302) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679561) (lf 720652914179440652) (lf 1679561) (lf 1679561)) (node (lf 1974385) (lf 720652913575460876) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521691) (lf 1035935129564659776) (lf 51129505521691) (lf 51129505521691)) (node (lf 93696104730989123072213014) (lf 9372080988917983051816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52782799994908) (lf 1044933530578911264) (lf 52782799994908) (lf 52782799994908)) (node (lf 2040055) (lf 720654013087088654) (lf 2040055) (lf 2040055))) (node (node (lf 288248520107065368) (lf 8486213926217247342616) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 68723570810909) (lf 8855301948771138011194) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821469) (lf 1153057309863182440) (lf 17248821469) (lf 17248821469)) (node (lf 115457138711704186634747966) (lf 1153006175593021466) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8560280150977884684358) (lf 1122313)) (node (lf 128104447402149) (lf 8412526031313100505116) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 135800021213210) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 891787500392595464) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3489890322) (lf 878307491728326696) (lf 3489890322) (lf 3489890322)) (node (lf 1450033) (lf 9371720700947792756776) (lf 1450033) (lf 1450033)) (node (lf 134155184283858) (lf 98415686828044) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507057856689) (lf 792710507613519884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51131384569869) (lf 123159530987616) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 8265105209906579554348) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 1112516662316040228) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 8707655914397899292686) (lf 2056315) (lf 2056315))) (node (node (lf 12953329821) (lf 900815593186639896) (lf 12953329821) (lf 12953329821)) (node (lf 106115557073053) (lf 8855446067257749012544) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693605) (lf 8559919828922833928200) (lf 7315693605) (lf 7315693605)) (node (lf 70927023743073) (lf 792721502729797664) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 15772115119) (lf 116561655595036) (lf 15772115119) (lf 15772115119)) (node (lf 1925325) (lf 806232303356608520) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 1152996279988371464) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1677910025) (lf 1008913530458210348) (lf 1677910025) (lf 1677910025)) (node (lf 12953460911) (lf 8265006128515753967656) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553853078) (lf 990869989521514510) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007251) (lf 8560280119092047478796) (lf 2007251) (lf 2007251))) (node (node (lf 990895282853224588) (lf 1135030264486920288) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711688377) (lf 900825490267832366) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 1112511165563125808) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492541) (lf 990869990729809934) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29140078370853) (lf 9298023787849274884120) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 125358554284132) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616135) (lf 5903651732698609958920) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002337) (lf 8707854082677108604960) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 9445723847825856102436) (lf 1597573)) (node (lf 8412526040113757855906) (lf 8855464059666025971736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96716463925156082222497824) (lf 1144050658216755320) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66527500738601) (lf 9445453616455050592264) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722761) (lf 1116999920173121560) (lf 9597722761) (lf 9597722761)) (node (lf 12685025453) (lf 900812295054360606) (lf 12685025453) (lf 12685025453)) (node (lf 7449731087) (lf 98415418392584) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007368015970476) (lf 8559982881516640485388) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120407194837147) (lf 109964250529850) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 9298167911833444024360) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 792721498770374688) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 8559982882616152113166) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843072142) (lf 7084252369413516525592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 8855274923874838855732) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 1044956066809086003) (lf 6510338081) (lf 6510338081)) (node (lf 141304224522429) (lf 8191147086930162090010) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 990888682427482160) (lf 4764917767)) (node (lf 15503515783) (lf 8855193845887406506012) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 9372063005305799114848) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789388489) (lf 792708308590264328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1450121) (lf 878307491057238046) (lf 1450121) (lf 1450121)) (node (lf 130304812884109) (lf 1026930676807270430) (lf 130304812884109) (lf 130304812884109)) (node (lf 1843401) (lf 1112485874379390988) (lf 1843401) (lf 1843401)) (node (lf 70926084202601) (lf 7305649320498383061004) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 33537051025421) (lf 1144021520621748288) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 7084360466799689891884) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 1153009474127421472) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 7305649321597894688782) (lf 2039929) (lf 2039929))) (node (node (lf 88521357631641) (lf 900812294651707416) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187757) (lf 1144024268998164538) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564941984) (lf 1153051258992459884) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153061709118619838) (lf 8117306070738196004896) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 2684551177) (lf 3359079) (lf 8560289170271767347292) (lf 2684551177)) (node (lf 128105521160357) (lf 7084387479601361141788) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 16576790579) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 8707854069482969071624) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563207) (lf 1008913530189774888) (lf 2080563207) (lf 2080563207)) (node (lf 35737416622121) (lf 9150368779262130241576) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 720654009127665678) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248952553) (lf 8191201122429109239820) (lf 17248952553) (lf 17248952553))) (node (node (lf 121506840682651) (lf 136353670520952) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543145) (lf 9371954890327439704108) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 1153019921904435236) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 8117414147233648443406) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100813465) (lf 954862087250018328) (lf 15100813465) (lf 15100813465)) (node (lf 139100905971885) (lf 8855464081656258527296) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 5682236760618164142088) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 8191201133424225517600) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 24191134965770) (lf 3441021) (lf 24191134965770) (lf 24191134965770)) (node (lf 128655344124076) (lf 1135023664799907868) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794243) (lf 1112479277041090568) (lf 1794243) (lf 1794243)) (node (lf 558506284292014124) (lf 6493893502061884063756) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 2214797321) (lf 878307492130979886) (lf 2214797321) (lf 2214797321)) (node (lf 11879686313) (lf 9298023796645367906344) (lf 11879686313) (lf 11879686313)) (node (lf 8120885273) (lf 1112516660839645198) (lf 8120885273) (lf 8120885273)) (node (lf 2023603) (lf 8560289126291302236172) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 1135032463510175844) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 9298023799943902789678) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1062947930162167856) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 9445732842930482954254) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 450384154677518370) (lf 1026930676404617240) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 8523341855) (lf 1008923977697722454) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 7305604282303086018568) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969537) (lf 8707863089876363362336) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 1044925280886259748) (lf 1335443)) (node (lf 8412526040113757855876) (lf 7895918118056491204636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268019740704) (lf 1080987070099226720) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 540493534982881320) (lf 8117306057544056471560) (lf 540493534982881320) (lf 540493534982881320))) (node (node (lf 1171593) (lf 878307490923020316) (lf 1171593) (lf 1171593)) (node (lf 11611185293) (lf 8264916051025648255006) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 639588116323221516) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574823) (lf 6051252709085342334988) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 981871590655615122) (lf 1080971125435793466) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 134702591025317) (lf 9150611973642008690728) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569883) (lf 1112492472791433248) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 6051252710184853962766) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793629) (lf 8264843990133075312664) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221977645) (lf 9150449850652492824628) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313249) (lf 1062970470351863900) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104127525053) (lf 8191201130125690634266) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 8707908134668730171440) (lf 11208302727)) (node (lf 57727649128485) (lf 7084324429206577840156) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602263833815416992) (lf 9150666050922397696102) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474212521) (lf 8191201120230085984264) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 221203) (lf 1008913529518686238) (lf 221203) (lf 221203)) (node (lf 61026049777679) (lf 8855446048566051340318) (lf 61026049777679) (lf 61026049777679)) (node (lf 49483795292178) (lf 1112497969007476748) (lf 49483795292178) (lf 49483795292178)) (node (lf 62129722695729) (lf 738667312084975628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 4093911069) (lf 123158725681248) (lf 4093911069) (lf 4093911069)) (node (lf 1466519) (lf 8265006130714777223212) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 806241101328810020) (lf 139103053766813) (lf 139103053766813)) (node (lf 113643749955258445950943288) (lf 8707601871202370748430) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805829785) (lf 8486258962213521129496) (lf 10805829785) (lf 10805829785)) (node (lf 103916399665309) (lf 963880284305670208) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772459235) (lf 5682227753418909384712) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 738678307201253408) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11342520453) (lf 3539313) (lf 1153043558988365918) (lf 11342520453)) (node (lf 8560081976655523119240) (lf 9150422815860589019164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 1112466082901360648) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941739) (lf 8707863076682223829000) (lf 1941739) (lf 1941739))) (node (node (lf 10268893319) (lf 1116999921246863400) (lf 10268893319) (lf 10268893319)) (node (lf 62125695672361) (lf 8412526037910170271784) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376054855) (lf 806234502782550030) (lf 6376054855) (lf 6376054855)) (node (lf 1007733) (lf 9445579719443640451084) (lf 1007733) (lf 1007733))) (node (node (lf 103914654638221) (lf 1080981571400237142) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 9372062976718496792620) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 891809487940640816) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 846754802653691918) (lf 17114816747) (lf 17114816747))) (node (node (lf 1335331) (lf 954865385784950808) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 9371981922920320254016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081079461) (lf 6936615357632695353352) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889394241) (lf 9445579730438756728864) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 33538393350181) (lf 9298167905236374257692) (lf 33538393350181) (lf 33538393350181)) (node (lf 1810637) (lf 846751500763291656) (lf 1810637) (lf 1810637)) (node (lf 139104127639781) (lf 8190993956846249820172) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101165808427158) (lf 1135014320159031342) (lf 101165808427158) (lf 101165808427158)) (node (lf 132504104607913) (lf 1026930677478359080) (lf 132504104607913) (lf 132504104607913)) (node (lf 65977140822040) (lf 1153019920428040206) (lf 65977140822040) (lf 65977140822040)) (node (lf 1859795) (lf 8707908114877520871436) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326811) (lf 1135033563021803622) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685107355) (lf 1035937877135769646) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579551) (lf 1112510066856788028) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792886373586534460) (lf 1152999578523254798) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 95119098552483) (lf 963886878691082264) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 1144031966519083094) (lf 17114341567) (lf 17114341567)) (node (lf 9076843046387410583718) (lf 8707556831907562078216) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751841) (lf 1062937480372518944) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 9463472261) (lf 3424553) (lf 9445579739234849751088) (lf 9463472261)) (node (lf 11342766243) (lf 9371657643955939688476) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 8855446079352376918102) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659657) (lf 738665113061720072) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805682313) (lf 1008913529384468508) (lf 10805682313) (lf 10805682313)) (node (lf 15906218125) (lf 900815593589293086) (lf 15906218125) (lf 15906218125)) (node (lf 1695945) (lf 806229005090111500) (lf 1695945) (lf 1695945)) (node (lf 4649083970763082219598) (lf 8117288045344570212364) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 1286173) (lf 116561320345664) (lf 1286173) (lf 1286173)) (node (lf 1098981675520925874) (lf 9150666016837537234984) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057755) (lf 990890335050367008) (lf 68725987057755) (lf 68725987057755)) (node (lf 991351) (lf 8117288046444081840142) (lf 991351) (lf 991351))) (node (node (lf 35736342732825) (lf 7084261376612771282968) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 9298167918430513791028) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212065) (lf 1062977067421630568) (lf 123710025212065) (lf 123710025212065)) (node (lf 9335178535360133824700) (lf 8707854079378573721626) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8560289152679581302844) (lf 13355835527)) (node (lf 89464347826474012186542088) (lf 954858788983521308) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1630279) (lf 9372081028500401651824) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 9445579717244617195528) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1946361875) (lf 1144021518340046878) (lf 1946361875) (lf 1946361875)) (node (lf 11879702671) (lf 900814494748737576) (lf 11879702671) (lf 11879702671)) (node (lf 14698602707) (lf 1044933529236733964) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132323209264) (lf 8117360102938608271372) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 51131384602653) (lf 136352865214584) (lf 51131384602653) (lf 51131384602653)) (node (lf 1368215) (lf 1144024268058640428) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 891802890870874148) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 7305703364793423233038) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100813471) (lf 954857689203441688) (lf 15100813471) (lf 15100813471)) (node (lf 139100906021021) (lf 1117002671636545600) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 6936606350433440595976) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 8117360113933724549152) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550791341) (lf 8265006121918684200988) (lf 12550791341) (lf 12550791341)) (node (lf 58280156708874) (lf 1112467182413004808) (lf 58280156708874) (lf 58280156708874)) (node (lf 68726792478765) (lf 1044909887723470856) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671546503) (lf 878304193461829676) (lf 10671546503) (lf 10671546503)) (node (lf 504438345926295596) (lf 8855274917277769089064) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 122609976533143) (lf 1112485874513608718) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 8707754992490189996044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 846764701413228684) (lf 1026943873429831776) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622745) (lf 9297969756748374245422) (lf 12416622745) (lf 12416622745)) (node (lf 4649011904371877396558) (lf 990890336124108848) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 16846119099) (lf 8707754993589701623822) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368227) (lf 9297996766251510611992) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260004) (lf 8559928836122088685576) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926084087873) (lf 8707755003485306273824) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 351306061715726346) (lf 878307490654584856) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 59927477755949) (lf 9150666010240467468316) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832738445) (lf 990866690986631176) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 9445372553860781031436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269787) (lf 116561320247348) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 1144024267790204968) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 738675004706947098) (lf 6376104027) (lf 6376104027)) (node (lf 8389599349) (lf 9445795892225754628108) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 1135043458626453624) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 1008922876441264174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 103361475477555) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 7305631313796454940698) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 95119098552453) (lf 1135023664531472408) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1080989268317175908) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 6493974564656153624584) (lf 62129454243941) (lf 62129454243941)) (node (lf 141303956250817) (lf 8707655926492527198244) (lf 141303956250817) (lf 141303956250817)))))))
set_option maxRecDepth 524288 in
private def p29630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c18f4c378e5630da2fdc72b0bf517ce39585f28e131c24834506b8e5641aa2fac72b0be917e639585f8889b10e422645bd887a16f2833c72d20cd138639684e089d31cb427444e38e5a138a273c72d09cd44a63779128a17b0a6485e45e18c6a17828dfc063025201ba8dec28d217546ee3998618a37300a48d451b78f4a30f28d2c50d234944ae010912aa36b0a3410751b38f4a1a8a8d8c4d7088541e610c9078a35f0a1c03640378eaa09c201ac035006d01ae031806a806f00dc1a251ad8c9e1a8a83cc04d00960d5483c51ab8bce184a8d4c0ed009521663b58528906703bc2ca81ac864f0c9c36f88591065085e1278344841f085c006820ea34f05ec1a251a58a161bf241bc327108e20da3cfc8090f3e202a8d1c363085946861a2803d058202328cfc4b1123946768ce8e9b1d0e049c766519da33a048c09e8f94a33b3f340988f7ca337080412b5199887611d28cbc02b230541ce1849072a32b14242a2519384fe01b2593c7590f612c965928b0f0f862c9a8c8c26108e9463e13e806ca31b0b0c1a2518787ea461c0c7437f86120fec1bf518ba31604ec092813f1d15462e8c5814702663a028c5ce9f025e3e028c4c30906fd461e197842c89cb1cb4272518581d2069a8c1c0ef009546060ed8270a2ff12e437e517d8dce1e628bdc23b210545e60468011023945de00982109033212440c4a5d89de29728bad1610df945ce2df866aa2e31654293516f896612bc5de516d867610b28b5c0ed22d308ec027516781d6030a8b2c0ed009d458e0ed8212a2c310f432c8474a2bf196c8aec6590df9456e36784b4a20b142488250ef8e5a43ba8acc0e922af02dc061515584e6004c04651538a2a04623cfc70b0f3d44ee011913aa2a310f437e514f852e42ea8a6c1db04d5452e20382de95c3076c1064ad995c20e0c56c514986ca10b28a3c5890a514516005811aa287008c8a0c1db227144fe28a811ca27b09fc13e8edea2770a5c03a512584e644941375139852e083289bc5090afd44d6284859d0afd44ce38a8798a263145408b512f8e5a1ca42c1512d8e5a1ca42bc512b83b60072894c3350df217d2893c377023144960ed82b08f13076c139477d8efa1e2437e51238e1e42da890c9f509e2303a88fc295223b076c1084429850201b2210c42108520d1288dc30d0616007288cc48100e9445e23e908ea22b018c09a806aa227086c2f5458186d203ea2bec58108d615f2888c46d08e615ea887c0dd09c520c639483fd10611ec639487b0a21b1d2439087bb0d361e9a885c30706be0c7a884c5ad1019441e74c81311f7d44162cf8548a2070fdc21744d18e4e13423a2c72706ce18e43a251018e4e1d12840c727210143e631d90f8a1ff0fdc3f88434a1fb04f47c64373860204041b950fb86020dca439c87510e543e6393836b0e7d43de2838171020943d619d8434a1e7071c21950f18f2e1522268c63f09a143be25c84e490c70cfc0c34845908a211c438482b90c620aa41cc875107143b631285f6a1d704c46f345f7844a17da874c5cb0df9439e39386350e7d433639390cca1cb0c041f381010e3e0d640668816a1c70d8c1fb82f7085d41e611e8835864e41e440d481782e60c9c41a8816905f0514745480f901e20ba870c7290e9e1eb286fc307078a0d6c38b831e9043215441050dd8d061e72430c86310c1436e389879a86470c1c19150d99042215443250d7860e0d6c18f418d9052217a0c4c1890676063286ac12d1d01434e4078844a1a30fdc21a50cf8e4e1c441b0873e905321b441448318eb61ec2408c81110620c9a40fc863103d213e43a884ea19b1c2c39f485390aa214a865c71b0641432641f840ea18f1ca420087b2a18b0c24394875b0df90c76183831c86430c1c19050c387ca43063a5837186020dc285fc74f0f5d42f632b90bb83b609b285cc36901b203e285bc4b909991e86287811686370c1c18d479d8f421b8c3ce50b5944a2b541c68ada960f1cb406c84b909c51786393870d2139176e20b832720f220fa2ddc727160d10de39582290b7617d207ec5db0dca178207ac0fd065e03d2219c437065610ca859caf115ce1f0c57650b1979a30ac3ed8c2ea15f0da407d833f04b142b65ec8c3b0f7e30f2855c7190bb142a62e08614a14f0ce421750a586ce1d1241ac8631069113e21c844ea1471c9c268c36b0e89097612e833b0f65132626486e709a1428637186f3098d097639484e30de61eb212bc257065a097284ec36b0e8527f684e89fca13f0db43a24b0786da1d0a580cb07160613ac580509d93f227de27589f6a13708b42da85f4a1331c3439e509784f201b235bc6b7212b1704335509386b610c2848c2390099423e32b8474a11b078437e508b853e1a32844c2b500f901b6031806ca10f1b143465085846a420e015804ca1031c2c3a0407d80ca01f283fc365086921664368858a0fb1ab4335507b864e209c83cc875106141de016807ca0eb1cac1128344a0e70ff43ad837e80bf0da406c84e520ce03e424b803900be113a838c3e1033a105a837c365039a03ea61bc22d0bf52c768378c370c1a2c72837c5ff0c062c7a836c5ff181541ae11285f48b6317fc2d885c8a0d30d1c17f81ed072e0c4a833c0d909c541960208450a0c70d1c1c184108bd716c42f5506188e2417e0fb81ff0039) (ReplayFast.packedGroup 6 0x4692801c71d06413ffe801901d05063ffa801c27d04f2400a756cead1da609dc75a53019d66171c77b52ff8f0e1c642a352fd8e1e1d0a4f5c9eb17ea27b427589f297eb13bc2768bf893d72fbc4f584f117e93ab6140827b04fe3ab2943c703250d4bee383876e94f7182453d52f98c22181c60352f7805a00a47124c1988e6119403a800d04e1305628584cc9827050403549fd8c4e1d0a39bc9fd0e6e30542768c188e6f1cdc2778c12a5eb00d4030460da5ea18345ff860f18151836306861118014bd657d8afd0c162bda805c14320154bce0a692dca5e305a42bd52ef88f63acc23b92eda3aa402a975c76b0a5947de09c91f6a5d3140c0939170a5cf0a240364445805a11122a6d07900d9151e2a384650a994b9628a81770af54b8e8e580c7071e14aa8f5c50323d54b8614f92df8cae09c283cc029238201ec026804b07d603341649078a5bb119c23292db86ee4b6608d92d7802e09c296ac02b08854b4e098806aa5a303a40909156a59f0ddc08d52cd841a084431690cea5971ecc3d6832b21371b8c3a046938c7e426a345c68b08ce1a4a964c22d0be94b1e110863504a91d463a8875308e94b160db8087031d0fb61f687a6a58700240098214a583170c33552bf87e2462295ec7490f4d4aee20090bea5731efc1f18412a56f0f8420946e18dc21bb426652b587a2442a959d2b315fa2be43008af6a5674acc307860917f94ace603860318014ac636292af88f212d28a3c4ff228d4ab620187b4a5571d8c34752a988da44442bc84030f5d20b6410882c903b08f440e85c8a54f142494b484b88e61a3240ec84b10394a962398544a54704c42818526a4731a4c346875124714a86094806aa53f1e2c2d58549253b11cc344529b81da030a94cc78b0a854a5e24d857aa52b17bc1a25293892e113a946c71b2519001611a81ef000a0132948c755231149ce2899272a51f00b4244807aa51b082418e528b856a01fa844c48f21114a263b285970a594a1e1a6871ea50b02dc8b3527184f649c2941c0e924ff49fc06152818a92151438a87510df949fe001804aa3f302dc8fc527d8eb649ee1fe87aea4f3216c3b752778972132a93ac02b244d49ce32d8474a4e3171c83e526f89ae1582936c47d0d1941f6327907ca4d7142488b52698916117a933c13d00d54636160918c8307060c0c28344a3ef162c8fb5265859e2b02931c003018549862848542a4bf0cac0c551f982da47e292ec43708a1469e01d803d068905f60be91a6820b140c0b58104a4b7004c109525980860d1292bc48d02de01ea92ac02d091205ac03d52538472420a928c0ef2385493e1368271044249361fc82c4a48f1204923524b846a4792924c481055a008c03a5247853e01d2922c1e10b79488e3889222a47b135c91e5243857609b2920c48d02e201fa91fc5ab0a9148f624385e7088148ee32a92398ca61bf28dbc733236d48c685e81db04e20fe4162832d044248c291bc68f08ea1d8c27e852aa46b1c6c19151c7891e00b48e3486b816e04a4435523383c21772918c20d0422175c18f522f8d9648b63c5868ea4571ccc3578618a453469437e865508e9489e24391c6a44b0a4c346520f891a483a911c3610e81488600b8210a43f123c8f8807ca43b0d8418f521b8a1a143c8c452198cae0a4c136521784ea1a3290ac27500d9484e28b86fca42311f434491998f221dfc8d291990df9483e0b8807aa41b0a64346520b8f0a1bf2904c47d0f161a22903c7b510114816406880b0e9e1ed2901c3fd0eb61ed2874c5d121d148062da85f4a3ff12e427151d7891e475a8fec23b009947ee15f90bca3f3141c08251f789fe149a8f1c4ff23c547d62698442a3e71b1c2e9868ca3e30acc85e51ef87f2462230bc1110a2e146484682708c27185c0f48612a3db12f405e51eb816e04b408251e98ebe0dfa06fc34501b6037c00e51e78ec619ba32fc65f0a55479601480ed0091478e2c38526a3c300e400e51df846a01328eec5c70cd5473e32791cea3b701948ecc64f08bd475e0149088a3ab050c03551d3893200fc159808ca3a320f443e51cf8a06117a8e6c14300dd472e28191c9816e041a8e3c5e708894716014807aa38700a402551c1805201f289cc8450ee144ae24c803f0119444e01691b0a21f0ad483b50f782e221ac001807aa1cb193c15a86a2a0db00b42215063807210e489549f7823e01aa43ac0232271017e25c805e90db064c872486b80ce43da42ac72322251ea638e84cc84bb1ca412e473789e227da2f5c7230bd51c7e38f87368e431c843d447a78e421e9a084c0670211041e033810690931804836410580ce041203fc06500fd0c4e17f831280f3019403c408180ca020203dc06500f5211e1ee906280df018c037483d908e20f2412c8471049208e423882290272124409484d90aa213242dc86d10d5212e436884a902b21d440a46df90b61b7a83bc48900ca41da3a2c7ff0e8944361f6910c8bef1cac2fb50ed8e5643b2873c4c1221d42fe39490bea1c70dac87350a58fe2438a84fc727213d42663939098a13b1c9c852509b8e4e4272834c72b2135114621c8450889710e42255065887241923d6c7290f591ed639487b48f5f1ca43d744c5887613123a1c7270e851cfe393873e8e7b1c9c39e47b38e521eca05ec30d01791d063938740863f)) (q (ReplayFast.packedGroup 6 0x35729ddcc4b053a195c9dd93f588fa1e5c9f9c6cd0d1d4eee9dd8d8398960a7432b91d527ce360c9f992a11a0d4fce1bb8271086e4d329ddcc4b053a195c36393bb270f11f49c353bba3aa4eec9f98d82a777312c14e865723aa00b4244807d05664cf468380ab24aa347263dc065060a0c0c9ef8c7aa6770c7c107508f827601aa6bec43908e935ce8ea8c7f1b1e42448478d409897304c6254d0399fe34fc63bc50f2675312e6258d7d23aa35d49508d030a1e31dc6b9933b88724eea63bc02d244e313a625cc4b1aa64cec0148c77005a4fd299dd089189d312e32b91d51aea4a84681847d18960bf414986c70d1a1a3c38985cb0efe1bf49fb8c77005201ac08f933aa7ef4f9c9facd7327e7115c35253e780ca0c1418193e6a7e3125c21c926aa7df425c6a04d2f8a1e053c2a446a5a3aa1a9405691151a391a9605686a5015e348e88a8d0e8d4b425c3524c8d881a0b7a352c0ad269a1cac2f180390922113423c84390d4a12d42cd90e7222a02b464646a58d4e1b2462791151a5e0ad424786a50f4a49ac69153ed87e60b129f5c02104a2174c36292b100c2192c2cd85a720ce0db43738740a7d3195c3cb8690a7cf00b400353dd8d5a1a8296bc47d0f2e487e32b868ea11f313c6d4c029243d352e21c849108f2423a08ac37725ae045234ac69500f90eae13e83aa998b1c6c2ec4c8da0c63432627cc8d198a01ac08f8c8d198a4f740a18135028204a46cc8d2d1afe342c23b85a900da143c2a487971b52151462782fd050e352c99a865906ee4a0425e811aa7cb14242cf8544a7c7039406253e18d921a3a9efc029000d32360518c8d005201941828303000d4f769ee829f1b520a5c6a582750b8e0c0c17f81f2a7bb485466243ab86020bfc09d840707554f6e015804aa7a7143c0aa854a9eb305dc7ac4fd7851e0dd415e826a9eb314540a681169daf195c1ba826e9c7f38fc7eb93d31dad15862c784d7090a158271fcf59015a38fa9ecc02104a2076c2e98210a7af0db43a053d58bce18529e9cf59014638fa9e8c49108994efe06c844ca773125c23a51fd823e4efa80fc02923f93d669dc8fd7203e026c7ac501fa7723f5c058901ea79f14c423a526d8cae49b29e6d2230c954f2e27f8528a79311e4151865723e54ee69dc8ed7a22a3b5a9e3c47522a310ec8a8528582424a128fcc12123f14116074813924fd407e822901ea78b1c3c39e53c389fe121422f53c1805646c29dfc0ed24fd4ef632b826ca777124488b53b9a772029c7eb53b9a4a2024c7ac51e9822647a29dbc48d00f541168eb9044a76b12e4270526989fe49a29d9c27900dd4e7e0139088a3a3125c2f9474d87d21d341b891d10f4d06369cf818d250d46c624291b0a763036407b48458e92211495c53af8e961dc29d6c7050e9619843b7519d825204b4774518ba3164672885c71d221517ae10e86990bd54eae1cf86670edd1c06380860f27530d5c38f53a7874a07b418953a58e1e1a4a9d1c6ff0c221c7a422c8450edd4e8631d90a2a73f1c0c189539d86b60c7638b831ca7371fe41b39080a733056c9c953978e161cf29cac7bf0e431d2439053938f1e15229c8c71d216d0c861ae871b04060c821b0c71106c21d0a9c7c3610e220c729c6c71d21ad4e2e3c6868ea7130a9434753878f2e1a3a878c15b21e14e163f19080a2070d9c3f79102a70704d4037538186ca03da9bfc4b316e54df638785baa6f708b416241798f5605e42bf5379844a09529bbc3c7086549be27f926ea6eb04f4037537380420c54126820ca6e305749af536f82a601d29b6c50f259d4dae3c786d4a6d31e5437e53638a12124c9b151278a1e0554893518d868a46341ba826aa6cf0ddc08a5365862a093c10653638b3615fa9b0c36f23914616095816b080e46127ffc48d1ffd4d7e011935e9067101c419535f855201d29aec33f04a54d6e1af831aa6b303ac0d4535788e200729aac711221545de0049176a6a7004c21b844ea6a31e94617534f891e01f29a6c49108aa00e4227534b8b6a17ca9a4c26b268f005c08d5345848a076410653438556195c99a53418bae173c37e484b88ca212a99fc49108b54cf61bb826ea67710ec05d8517022e11d40b4848300f541b6244906ca67311e43cb85a902b61a442a485d70b9e469299bc29923014bc609d806ea0db00b4836807b09a64bc2848c02921214cd60ed837704e14cce3b18668a66308e4027532f8eae1eba996c4b92657038427153298ba61a2a993c61b20d14c9609e8528a64703bc4f4532188f2168436484b4a53314242ce9298a4b3010492c458180b2160298fc17f02393b4e7e991151da54c7602d80f48887121c2215163a2c60ac298dc2e704d94c66188898aa62f048c0355315807e1264226531381b21392988c33b065603ea987c2f108654be600b8212a52712248364fff82e247125c4c141050601ba599c56d08061eca596c47f02ba01d251bc4e52526138a51ac4e30e6d0e8e1ce83a307222e22519ca3515fa28cc1c18a3695fb28d41c3838d165d2be697c8afd0c0a2be251aca35165a0e645994ead9ffe3ab25dfc15b07ad2ede5dc8bbf09d62eda06bc0d701a60072986c329066e03e2985c5d9053217727ffc2811ffd43de24690f6a61308dc18881f4a60f172c8d25305805200b46e0530381ba007280ec30b03c2) (ReplayFast.packedGroup 6 0x13d20eec1dd0b794e9e8d48137274d4e560749395009d4e9e0019166a747313c8d2539d84fe1dac336c64f0cd94e56119911d80460a5c88e5345890e4d129b8c58f09ae4dbe07584f4a68b179c2e086ad0c9e19ac30a82c90d414ce63278d24a66f0fd41e3842ca66b1bdc2ec52db8b8e17047d952c78736063295ac0b9003948a619580f6a44b0c1c1858212863707f41ae83cd06354886183830b0dd21be42ec8212849b09341228344a4270b541658acca3df03541a2514b84fe452a8e9c64f0cd5456611b8614a28b0b7c0b491d2a11f05fc8934ce189323382093c12722b136662818d98a10711fc6d1c1532275366609385269aff11fc9b74d5383b6354a10bc247042d35d60a9850f0a95357609b81ac9aa70ddc14a826a9a830a6c1bb815125ba30648a280749a771e945ee43ab80ce0eaa692c5c704f619aa691d28108e934563529062806700cc010911a9a1b00cc01f845a9a1704a409a81431f01341e00592209a0b0c1c185821499ff30dc22985f499cf1194239868e99c31cac396803f08a1336e0a181411f99335632b9224999f050c7f24ccd854a4e1a624c47d2451311623e868908e6150a182c4610609291e24392d48757141c22f43038d8e4ca212cc24904b10bf61868309023507ce7d781311ef1042632b8688812b485404a8109148e336c0f9918f19c107ce1d580950212291c66d8c4505fa0c0c17f91d519ce11f43cb815b0b52152423993390d2233542df827903e50eae0848a47199e31240848a47199e025466d83ab1a0e3382624d3171999311e0ed8d1c949b1c642664a478136291c68a8a47012a342a523c495012a291c5268d2300d6425c6838cff0b9e175c17e8c47024631248d28c6b222e0de421d9340988f173c2eb82fd188e4694635911706f210ec6824d07a12e4d0c88a8d0c948f291c3cb8d24948f291c68391d526863502683d0971a0d349623c8cf89a0f11e49f480951a0d343e28c9212949b343c523ca471499343e04a8d0f212e4d0c6a092671a19343e6ae92671a1d347613891ef04d934568c78d749a17354c8478d0e822b195c08a4d07a3aa357267cc6570d21319623284730d2128ee0a3806e812b042404a8a3b258d292e39984fa94771b3404a81090cae4e1c95a4315801e006c1064259862a083a0f8c6e30de2177204cc72d01c20d1204ac6cd012a47ec04c81f11a2a2e2468641f1812a28ec32b82bf04da07848fd82590bba1c4c0f8868e84b31a340f8c47d1a3a01aa04aca3b23f6025404c825918ca349468682390b8a07c212cc099057e195c99e8a3b04da077c13791fb04b20bec1d9868f08fa291e683806a84b3025411982f504b20d741b58a470b7e33e2523c2ff0d1a1a2c23e878d077e341c52392db1496291430587db1b4528ee68586c723f60afc04c8a3b1afe34348478d3a9aff0afc8fd86c71a16026451d8b891aeb445468a4d1d827604f46ba4a3b8cae09bc99e8d6306f234742df8a3b05f608cc67cc1f119fd28ee17f842507660ec41d687af0d1e28ec23e8cf899ff343498b8cfe9a3b1a2c68e878d217d347617f868d0d1611f41dc83bf147633e66838a4d99f24b4c68e4a3b949a292434d8a3a9a0f04f40918d0683e30c0c17f81f09a5b08cc8414d0b8132342c696908f1afd342e36382bf0cae4cf468592d3270e3662990c65704e231ac91952db877e0ee452452d788fa1e5c0ad9104a367122c8d94c398bce1abc3d28c38a58b1c4c2ee40958212025496292c798263382962c6cd25ae4754084809519cd4b0606a80f6a56b475467348458f7e211294fc28900dd491624491c08c2f11cc30b4105824e041257ec70527550e8e1d18afca3e711f494f465f850e4b0222ec45d0cbd439635690e480bf1cb402f418d869a0632889c705274d05e62d28178a1cf1f349d150e38912444a801c36b258d3b5e1ff92c49b070a8c8f94d7385324f626b1c29d1dad17ae2ff85ea9aaf00849a24d4387c64e52222c489088934fe24993209a330a5499a49fd8e1e27f2681c12d23952156301885498ff11fc9b84c7b87864e32638c3c5273931ae32b9336989f19649224c4d86be400a625c7172569310e06c90ee8d4b1cb487343758e1a438a182c46d0d1d042662591d505fa195c14e81090d4a0dd423e87970d220c1484b93e718f610e42488c4f222e475c285850d18864d04635430580ca0c1418193df18e11a96352810918960a7432b93f51ae51a96625829d0cae1a9423e87970d8a1a3a352c6a5021247546ae8c7f23ae313a352cc4b053a195c3639387021247541bac065060a0c0c9ef8c7e8213312c14e865700ee0bf49dd86a508fa1e5c3488c4d0212008485e933720c6175c2e7837906ea0b141a09345268246941db84bd0a95042608486a518960a743cb93bb27ce350c84b80ad1a064c5c6864d0585fa33fc6239340989b1a9432b8c4b053a1e5c9dd810927ce350c84b82fd189a34fc9a18d05262e4ce468c4d4388fa195c3488d57269a41a421b826c8d4b360c084d3bb18960a7432b93d927de11f43cb868f0d2218bc30d8c4f27ce1a9496d8039089e125c08482b5212e49046a14109860a0c046b181710a0e042296dcd57212e34fa352cc4b053a195c9f7847d0f2e1a3c34893e70ba2172c31786a505fa313468291a502aa4b6a9f7cc4b053a4f649dd91d527de))) (q (q (ReplayFast.packedGroup 6 0x48baa34c8dd03d623a2a33c6f30f3151961d7811aa4334a1474942bf857e4862962c43d08c611c434792c50d194f562e293d4a8c73b440928ea2a8c313fc0988526a89b1a3c34586530bb9511e2e281f49f2b04a47ca4dad9b5636b41a250cb9a5234ac1a243d5a1960f52a0ec79728414f46143806ea6d31e3ca1051c18f064da257dd1c11e3e04ec7a745cd8b9a04f40918df095f32be46058c050c122bea979c141025237b28cac719098e1bdc2ee4f9ba83a3e6c09d8f8499a342ac37b84cc9497164c52542498e66166427d42438492090c1a240aba32a02ac0038cd0a5970ec408e4d07a5e643ac3464cd1a3aa33440578e4c99a34754014918301623f92055d2cb19a2001c03686cd015611f413a8d0700d604d40a081291fa243ac7c152cb800e465405891b9222a38228f2c03908aa4f428cac007016244547914cd1800e01e47b88079237202bc72e4007815e001a612c33f065a03da32ec0bb023507969658c0c817f03b44f44007984a19748ea800700d604d40588e04800f4754a0c80630052460c036806b19a2174c8f291c3017e001c0f280b11f5d33468ca94188cbb3094a0c86c7237201ac32e80b119a13096a0c8c2500d6475409a80b11e3d3096612806b0162511a668c13519a1511e09a81411e3550ee23e8ce728755066057941880ff143c893807f26930ddc9a4543386ee0472a0cc0790162506488a8e0aa83302c48dc8079222a3c929e6c75b0f5d45768ea8e4e977f143c0ad8377177e046c3c18795002e02ec8ae8270a1d7195c8754037806e34726bed33f1afa116a9b6c4930b3650ca9a3c2930d1d33563668cd4a38304f40a38f1aa37b051c3b49146a32b1b1c66ac47919a9308626b858d0f4a3082875c3770d1e1e4c99050658b3646527f4c84b0a2e43a27ebc7790df9341e23e8cd4999b1e5c23e8690984b1b1c32ec657199917368758e0480f302bc03c451f87f6063a1b6c36d2581117639587270c910af6183830b0419096688a8fb280ff05a4159807e8207169ca104079a22a027403c806c818f05549b6407985120af42e085fd020601e4058865d00c637447008e0d0c9e50fc247876308be13f42e680c704b24754702425988ee458485593d324c2379c1d58e06818f01e405882891c0213f42e08e0d287e1aa4327827500c6031c702845d24d2147c7078e070da6168461240c78206096403c80b10b823834a1f87630d52193c0ed8fd718ce31a42fe847722c23fa40638233048641aca0c83451c064194a2380e11c0e449c1d58de6818f083c683830f018e02dc6f38155259d3fa623b811f025215246f385a70b36354c707944d1c0d0af615e806c888b41dc34c844499a3050470042bda22a01e405882bd1c11173623684931a32381c4358de6857b02c403c810304ea0a2470091d51c0a01ac6338c69023e04a46f393cd1a32143c1bb85d50b9a196c08d80bb0df9040e15e806f00f202c48d78102857b01e4058828700d6040e09a8dfc80f3334404e911500f21704035806d04ea0a2408180b12372047c78d91bd1aa63c9c326846708e63c0ca1f813107561d8c78f8f210b36152203cd115056601ac036828901620af40148079238205a42478fd523aa04a47f491271f0d0af6036828904ea01ac08f85c101623c6c66991d502520aec15e8f1f1e063c9c1bb850f287e046c3b180b907ae50441ec4103a35e02c4a309115023e3c5c7d5802902060ddc99e826b08e64d1a081c0631ef23edc327848f00f6040c22f5461a35e02c488a82b31e2e47042478fb6a8bf135c7f8545d88a612448ad4cd199a201b2a08c30728214f3623b850f04961b441078d0702360ee42a484af0b4e4f32668d115013a02c466891b91e453346a2e91b9051209d40588f1b23aa3c7c03581db1fae3344669811f02523c0c6a983770a1e0aec08d800b01724d941a2545da35e02c48dc809d1e2d516e0948f78a8b31ee40c65457899a1cdaa2ac309061609caa18c767286109661508258a8a71624a2754518b8e19baa27c4ff0a491236246845e8c8f177c323544d856646caa25c3b904e151262f68c4e990b321c642834488bb1d940a1845ca88f496426f8450a88b193c3558668a88716a4a20c4770a9150fe32786a90cd150f60a08e3ea87727dc2a45439891e405a22ec45d0cd150de0a1852ca86b391c8718e58a867142483654318d5619b2a17c5c70d56474aa16c7270e52202aa15c177029a0ddc8a954298c9e4252290c06308be19bc290806ea84f343c08e54258a92047c037542393e212cc4f654218a1e05542a4515b88ee169c8ad526188ee166c930541f804e113a9e5c58b2795167e2cf9136a83b04bc0918fd2a837193c3549094a833170435493d482fb05f489546518d723232282c6510a0a117aa0bc15b0a8d505632d826ca82705d4a05541186b60d129fcc50327f1503e076812d01850eae24583aaa81b00ac8d4540b9a320ddc0a6847302314e76356939ca813193c35054078a0604b429351cf80ce473aa02c72d0e5215f2a01c2751a3950061108254a7ff0fcc21753fd8c9e49a29fdc4071ab94fe6327848708bd00162e3827b00094fde2819170a7eb171458a53ef8272264a9f4c13922e135760758d5ca7cf0fdc3d953df8f4a30329ecc4d326dd4eee09c852c8ac705b42838562a7570e9c0c645bd81da) (ReplayFast.packedGroup 6 0x2b4623cec9222a3f225a4c657188d2d1e00b811c8eef12f425d811a8ee70c44a2347238c1e07ac96346d786ba0c722fcc4470bf20cfc87745db8ee61b5c3bb44198e460d3c10d85da882b07f49c7432588320c9420a4a9b83a610b254bc49509692a5654a8b47152e15745a74a9596922a542a98a9a969315542ab8b48987f3cd48568c3f17b9410e11a823b00fd41062e3807e9e6b1e8c79a4eb38f8a3aca6a3c47d1a8d40fe1c7948ca0770d44a6041b383664cda08ac29d022933fe1168cfea073123c872501b86ce532268fc1351a3d0c5e127831686070a8c1814fd386ae439a76bc0d51dad3f3e22c93ea9f2f11cc9404f558eae11d2769c71324c1012693180489c773e5c76980a31c763f3c0498f549f9f3e5c9288fd29f2f026c7aa80ad237238ea7a8c0b7281d3b3e2aa809e9c6f161c27a4c498272459a40bc5cb189116e614f869081cf039c40b451f855a1a3204fd0430a3e3b3c0518e37013e024c7a8409fa3ae027a050c40d1c7d027e80d809f01423b3a04fc09f207602c49338fce814302c47e7809f207602848228e368a3f027c8ea903a813f16e47e790391c6e027c767851f25423e5a81cc5b929a23f3a6bdc48f251535e636694188b73147c9428f968a3f535c7e7851f1ea2024ca61451fa9ae3f3c28f8e370146530a28fc51f207200b4a6b91831f9d147ea6b851f02a6531228fc50f1af235eca6b851f08aa38dc229903f1f9e03bc248843908ee445c82090430b8250fc3b185490b0a169c27d87331c7d147e23b84390a1e124423a85b902361d7428f45b98922536400880bb09c6113228fc49129b211dc21c850f08ea536c28f844f0b7245f42a284b9250145f6248843908ee169c8be451f802200fc28f54dba9b24c5422680110a3f147c3d0517d8a1e445c8be54d9808202e422680e10f4145f68ff84e322fa152aa6bc0ad1c6e534604d91b91ea1460614a9180a99f3bfc76486ad1e0151862c39460a8730a0403753b98a064d829acc4f10c314c061d88270a5df09e48e652ed88021eba91fc2790502403280ac4e713d5404637d84e4a0030fe41384fff89922fa27d9cc3f215a310661f8c409e6b3ecc8568c3f1e693ece3e087c90f762f7a7c4c3ff058931063ea8c40987f1f6c3e28c3e9e6b1f043dc8bda987f1f4461f4eb38f721f0c5e54e1b866e1bec2714d45a60217042e28eb48123163c9ac407f81223ecc03f8eb30146386c07494d123863cd2048c07f01223aca12cc17123d501fe97694cf1e6a50e480a8e1b1a8a40447ff8f8904b2053c0368c1304ea01fc8005015815a09627fec22d2905351e3c5923e9a8b351c7fe8d45013a3cd26a2d2ef1d66351c7fe8d4500f24052977cd471ffa028470d80a524a23eca6a3d2ef1d66028c0498d471c354bbe6a284292029351e6a38f34a02f059c8a9500b8a2a10e49dc4b2d855e2cb2048c09f1c36024479a80a51ffa351e8eb90169a8b351475980a31c36029c7d9809324a23cd26a2c06b023e402c24992ef1a8e3514284859b0a8a152438a877f22a249aaa6ac36f1a05534e1409382a8735344a1c8f34a9a3024c75994cf81360962a66c8710edd532e0a8935ea53311f494c54c98ffe18b439f54c78c224a1a963c7d1258d53060cc92b6905b0c4c416823e949f11e4258868e94871bec37484c69467265c4ed838d13a10e8e51983a3149e290c1c28a44949f0e5c1c58a4ea97f52fca608bc90f9230baa62cfcf2987445476754c18f8e1f7c5f054bf8fb61f643e08bcca56b32e42c38cbca4b73b340968e86a3db0cfc19680f881b7036c08591ec999f496c6678ea2a4b704e409a8ee6849b008492d8060806b0084108835d049a00d495a41ef846a07baa5ec12f04fa01ba06ec4c101ba02f29dbc029276d52ee3878740a97300fc24c844ea96f1e5ca0b54b5847208dc63954a78556529aa59c14f173d52c615a8daaa95f19fc96f54ad8cae5152a55c65729530b14a2a54a786120c1c3cb815b07b152960368cc2a92b32640b59494a9471ed440154a18616195c184827306660cd4162549f84ea4b7aa4ec29d25bf0c2c18492dea937101c4705499852e297e19a833306160c24162826a832752640cd819314bd52664f28197131d525e64782351a994b86185830925c12e3e1cd8389171d478600f91e0a92b05a4184830d1932327c0b7811d0a2a32f2a49c30b06120a4c96f4d1f823e050c0948d1f173e33eaa48d19719694786185830d08724782a47c155173d523638393aea23344546884bb1855e4462082c0b702092e968ea8cac973f143c17e4b9386120c1c5c98ba517620e0c5cf4ba586120c1c1c4839b17192e4e184830717262e941c78bcaa91701b46565489854a092c2e9830307a2083a91cc47d24721e4434551e9a3d244aaa43c2a10f2e0c0a624c5d118910bee17d832d067210c2975c13f25d552163be880d10121cec3d58344a90716e42fa53498e3242da147c28f26910c5e18b85d5041d4c1e2e89306a90311ac2a5547f8f4a27d2a3ec17f01194a5e28a817f252d51e63659478a83b11f4a0e547b82523e12a3cc78b0d1551de24d926aa8eb0a0c8e65473826e0c4406454718eca5112a37c35704794d262878155269151b638b83228acb121c3d2858d09ae15922b0c16d0ac151ae3998c26a6a31ccc9a845618a0e1582917c46d08c2)) (q (ReplayFast.packedGroup 6 0x1ba4194830b060e1b140228a5f00e20ad4a588db1159201b466388750536525c21787991b021d9c5774ac98812360414d882d80da331a038c33506660b1452f86c500e220b414d806d18a520b66448c930dea1ba4199832918f210bc3cc92c280e3475c35382df080a0ccc37a87af1b6212cc5b3404586660ca4022842f1592297a022c0450922113c00486c518b633dc19986f50f5e2dd42598a5f00e2335c11a882d15930a6c323482d86120c1c1588ce300e6102485a4071a44a0a543168b92808b0ccc19a82c5066e0114a2a830b061a4d5c52f80710c8f01b464c423f96ea08fc41686c50d9e116437c86e90c8e1ba41948740905b0cd419982c51b4252b403f92711b3d08fe0238b7500422f4415e867f16ee48840f1833506660b1437a86e906520c2418386cf0c5a10bc3cc823f105a2b2c5ad8b6116da2dbc1a4870715b520b6184830715920d3c4168b5f16ca2e1c5c283830e062b52416c34f06120c1c5678b8316c62d7410d83890e0e20b2567c309060e1f449638e3f07122d62564cac9159e4b1c568423f847e0b3c5698d81056a338a11fc3330dea1ebc1848307047e2f845cc8be317562f5c57883570dfe2b6e1c78ad5843620b211fcad5047e2f545ef84b30d3a3acc6d8423f84320c24183823f172e2ea41a48707071e20b211fc6ff047e1ee4411886727512b56184830715aa2b6c5768aef071e51625bbcb7500420a5415e4b7586520cd48308255061231aca744b2996ee2ca45bd867f0c022dd2a74d06106520cd412d94e9269a53b4a758d71283635baa75d4ef283653aaa77c06d0146331aa76cd6b1b4233b48878d84a0c31bd4374833506660ca419b863b0d9e1b143d794ed20c236b46b88db129de10bc3cc8d8108121d9c2598be31d662f7aa77c29514bd4b0e204876716dd4186a76906100da52646565061a9d218c431d863d0d9e1b14a76830720c2124422792c3004e0ccc37a87af065242242598295085e2e4e67b8cf10dea1ba43cc8ce308121d9c5c98be30f862f7a830d4ed04a20cd419982c5066e01141858309061a297c8308272a9db0ccc19a82c506520c2c186825300ae014c9ab9454a9d733c48878d88a9d3189489454e78bce24ea8eed1dd1a6d32369388cd697a300849124ad98b8e34da569c309060e2b64184830707120e6c5694bb3a962323258bcb1716122c643e1874c97431bd4374833306520c2418383810ece10bc3cc8bd117420e0c5d954e5a0860cd41998329066e321411b8c6ca9c71d9c2048aeea9c3008c91254df87d6033440854dd9c4e050c6de54d78876118c2a484cea9a31d848a8544da89a03f2a40c3f305ce10d2a31c3f305d210d21b8c3e506e14d761fb87b0a1ab342c86a8e8b02423a7a0ecc02103b12abe0b58aaea1ab04e486a52bf825a3a128ced1111ff53e7e8ce8f9ea4b711ec03a5075a0ea077c115826aa47f1f3c3de8b56a22348fc774827b1d6141d60ef935704e13eee32590750c8109168be843483b309140ec4f9b9b7a3b0c11c8eaa9f3304b40948eec9f2b118c238869086e70f9c1b94e918aae0fbc3904d77872a4eba690c899003930d634d83ec9863011c07d423f86ae086411f4a858f9e1ef45424b1d802e09ca305c60b16391186230948094f729ec71d4c07839a30c2602ce23028e04cc7424c0188c211942bf4a8787e608aca084a778f862a1a53aca7514ee1ee453c4a7d83be09aa0ecc1d9042129ee7cd8c00905f20bc53d81431f2929ee417925a825f04bca318e8e825f04bc7cc813b1f0504be09781231fa128c63938729100528b62e9864a909321245188a2d0c0a28ba518c61114f521265188a7f0c0e29f2305c849180e182c6024c3380b641ba618c35f01ed300674881251d492ffe03c8e3a905f0504095882e97fb1ee45884b1d98022ff43028bfe96272c4c58e8c35186230ca659c523128d29ce5398ca9197604fc6594a7394e635dc09d8d2094e704f40a38d16942f285c5398a710aba29e2539c5570aaa29ca50bca19142e154c50f4a6f8eaa4afa111c76b028a29ba10fc223043d3e2611080871f113cf61b4858100b24d7275dc4730b06444420085a10f5d388e79e8ebb014e028c7dd94dd1c453cf6a6b8f3c812305bc0484f3d9c46534404d8f3ca9bb445475d80931e7b46e479e456582de1592a6dc657053231ac0ed868d0d1e175c2e780370eaa454437e851708e953662878b1aa9af02b4a68d1151f7553263d2869ea98b1cf484c870b0d112d9e5b38b730f962df2a61c16f1af553060fe86d6843f087c00e548d8b6a1772a2fc7570f593f5e3618fd6a7c311e49f0544784420b12952c467254950cea2f8fe0a4f349e442f523b8cae09ba7ebcfd724761e142e8868a9faf1a3434785d10b963f5aa07c75f1a394f1e37b86f10a354b6e96d93c71fe54fae37186f10bbd4a2e2b6818a9863181c58b4b1b88724a2a589cb1318622c543008b1a9863183c3048c3096271844302860b16254f1e2e085c51f694cde2ff86bea517124423a52818c5217da35fc6970d7d1126352801d0892038c27346bf8f4e1afc429887aa4c707ac03f517d86720cac12950e78efe19cc3c893c6a1cb048c87b50ad82d250ca7a5d20115f13b262cd8e31892612d2623cec91c62311c8dc8f4a9f931c5485b4c47988e026c7e44c478322024c6234ec98146) (ReplayFast.packedGroup 6 0x186e2488455096912263b1852881f303e424480450c36194402280a9013a46e464c4651808a524c022863d813a5062318c539098d186ea498c888913011405480450162011404e80f9091201e4022448998a6329464c8cc7292a123c8e2430b8286478a07cc0af008901ee184830d0a2a4c7a038c2c504e501160228cad2232011465680711abe52cc9508d0080e32e94022c0451a6e024ca4c404581f20cd419980451ade025ca55404581f201ec9a6912908aa12448f08cad1ae2011413a864f00e21aac62391cd22b6357a03dcd5901f2025c66e802d00f602b4688407b89120c24186925700f649546808169227e359215ecf351f662f8a07cc0f90dea0ccc15e8d5909220c2c6b28e1b262a112c9bd87b50c3518863558c468c3735c466e848f00ca52b40f186f90dd235bc2ef85c70c9e2fc4601855908bd0c2e15e8d59092203e40f186f90dd21bec185847708f2131c6b785df0b8e2f9a185cc7300661ba419486fb066e12d476485a3098e344407d932285d711dc76442bd98e600ac0228275057903e607c8d6b18e6011413a84531ab200ac15ec06d230632b40538d1081f3078c37c86e90bfa17742e294b50bfa0cd40f1832904a600cc1998309060e2b7456b80f91ade11e432b949d0d1235541c18ae9085e1fe48948b1281f30cd40f1832904a652d40198b150d5235c2022d2df008a32b46b7830b00d901166b7830b03c61be43748329066e028c63985df0b8e03e407689c28067011413a82eb057a21d46b780331a6e0c2e143868280670bac01982bd1ad6011413a83070616083c128863d0c4a1882185c2eb057a00cc6b5804504ea0c2c18386310c5e186c10680210c4331cc52f94b91ab2465c04d8d10857b011413a92df0c420af4175804504ea1d9c13d865119551d9e31082eb008a09d44164621857a01141408279293e352215ec04504ea4b7c02282bd050209f471d91d51b2e523c9508d08857b0af431082eb008a09d418583070ece08cc318863d0c4a08540118c5314be52e465a802b009a314a3b3c2bd0c420bac02282750d4e0c2c1848307041a083c01185bf0c5a18bc30d8cc314be09ac1388cc729720acc32686cf196a332424394710cd246b48d98cb90f721ef465e859b17f11886175804504ea0cd4194825b0c410af6019804504ea008415e825110ea367c14089e7197d00ce022827525be1d9c2fe82eb008a09d437c86e9066a0ca40198d6f050e34dc310825b0042176468240338ece17f4175804504ea0cd4194830b06120a0413c80331a911d9e2fe82eb008a09d419a832906160c243b3887513ce32ac019ca5f04e21884238803304b5279e02282eb04ea194243ad49f00891d9e022827525be0bac02282750ece20b63288cc28ecf0bac022827504f61a0e65686518126297a310c6f90dd20c1c2ec820e85d7011413a830b06120baa022c621013a0112301c60324c5191e2e090408c43011436686470c4250646614621808a1b44323862100f232fa175c2eb04d5191e05480448c43188435394288c4301141998337066a0ca43668dad015201e466340458ca218843629129008a4d34a5c84ad0c8d194619986210d8a011419a8329066e194404b86831a4e1d9c6c2468386520cd431086c5008a025c12d84b10d921ba439f9129295e4aca328c09b0089191e19483350c421b1412d86e90d921cfc19986f50f5e191c18492e118d64b7ca4e94e50d0610bc328806d199119468598b250f7e1f443eb8c2e8c4320b4a52882d0c421b3c3238651198e08fc65f4767a32e3212328c4290c8d1886036882d1992188415986508c4320b466486d506661bd43d78647008a1ba4194830b066e0c2404b826b18a621d425984b1013610d4652840d159232d4a5c86210c4a42cc11a8cab052a32c43cc80f30ece03a44f34ac9998e0ccc37a87af0df20cd421f85fb15921a745dd4ac9994a33242cc8bcc90eb3324328c647008a026c3288ca4905b024c0224647808a01b40498cac808b2dd402294a10c8e522c2df8d6f29c22b62323c0450d4e52846b791d31ae101c6186906323b901165ba833506660b1435386e906520cdc03880450bfa21d45648acb0c8e2b3c4168dac959f191c0388875269a2b2419a8333058a443ca568d8895970cd419982c506160c2415a94ad04e636ac3268acb293234946a64acb998e197c6a6917317a12b260388045066a0ccc1628cf5295a506c6784875866a0ccc162864710ea52b467848758c8e0cd419982c506520cdc43a8029211252b46d648758c8e01c402285fd066a0ccc16286e90652323c64482b5105b1b2439f84b11651191e0388045066a0ccc162830b061209cc32686b6847f193c35b407196ea44a430d86cf0d8a01c467a8cf1047e316c43a8646847f2f446464071866a1be42fd91290d8a1b3c2f183330d4e0ca419b807123c208fc6d78bb3015a432a11fc6a7047e10a46634071a2521b142f186a700e2323c644823f856a123ca04407196ea475c41691290d9e36c419986c5066e0cd41948dad0dea1ebc30d862106125384a4b8d4d0b8e2e8456e84b3162d011619a833306520cdc11f80450d9e01c2022c4b1008921d66788cf70dea1ba4199832914be526414d8cd7085e1e64671823529c50116199823f066a0ca419b804500e3368467691d71909011619986f516ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4a45698143149a02b46f84a4d949a04d40948ad317e2318c21480b11bd5318e09a8129015a2b4a630c2812835293609a812915a602b4630813502522b4c2d48bf1023e4bcc6fa8df70f2e4b5ca2194171be611cc285850d149a1b246fd93c50f5a37e42c69350949b11dc526868898c311dc5f8813502522b4c08f80ad18c24bcc6318df70f2e1b14a21846f08e6205e40b8688995708dc9ea4c8f8b8a1852646c657053a4e1a5f8d1b917e132168d28d2288971cb4395844a98e71e5c9b54bf1826a04a45698bf1013602c47834bf1a3522fc409a812918e62b4a63cc29d0cae445c40b8ccc98e7026c0158c7301da45a47874c738b5210a404d8f111e1630be362849108a64aba5f8c13502522b4c0a1809b23723c325f1c5d317752f5e5268c6497ab01dca0c4bd18f1a1b0c3454bbb88f2421a5d9c32f0656063a5d5c6770d0a11d20dac32b065e06d4086818a902f142c2358816975353546354ba58a2e4d020fac311046a07d25cccb850d1d2e5e5cc8b971ba12e665cc8e6b174202bc78c4ba1806a01b25cccb97014637425cbc439281a3c725c9cb8505563e52492c5c7124a10f42ef8719123d2e1e3bc878522a12e163c0879322a12e0e0ef82c127792dde8be91a295b30a7c24086570d22008c9248c6b03b644741df8ad896eb02dc28192e296df1d448994b6d86720cac12d4b6789121a3a5b2c57126551896312906a90330864168946e87cf0f9c87d8173103220ea5b1c3f5031d2d8610c82cf04792d7e0a6811496bb14249cc4b5b81d613ea32fc64f0cbd115e140907c80c300e422b806096b309ec7114b29806e1a3a58bc657090211d2574c7ef0f5d2b6e3a583728e37124c25584748b6f0884574825a81bf00d475280a31c16024c792802921123fda06ec0351d4a03747da80931e4a037c9258e0a81bf00d40518ea481bb00d4752827518fe3f9c0ed80231a822b4c2db80df06564d949b98e0b29aa3fcc2db81db00463504163827104d611b42389483058a021400e917b01ba11447ef45b783b6008c6a082c7067216dc138826b20ea11b415982c126f608ac7fb8f2501ba11447ef802d269d037e06f85b786de31fc7f38d4103b3340c56940df83b6008c6a08ad31a5234ac163827104d611b423884730566037c7fb80931e4a0b1492084011fde160c06e939f003900d613a8279050209f401a8d2b1c763ed469481db06f216dc38d802103b24dcc10a831922a24a845698d1906ee354c32c80df0dfa02eca13471b806a0a0413e8e3b04f23ed42db82751c162b6c7ef8fb523aa3f9c58b800b018e1c6a58bcd2d223d2b6e56d8473162e002c035811f02524b3c5694b17965211cca24837903b634a4695821506322c5c37e4b299c163fcc11d91651c1516de5948281006a09f471d82791f6a0de46948d2b00d62d6438c86fd0b6e3464a3d4b5984ea0a0401a827d1c7609e47da8b2900d6047c1bc8d291a564a845698d1925ba19640a186fd1fce1c4c9e94b29850200d413e8e3b23aa3f9c2858b1780d6047c0948ad306ee19721bcc65b06f2460256dcd190e3507ce249851108e900d623c827525be195c01a827d03e631ac2eb871b1a320df468b934122a2145c23a8b1b092a3f2c78d910f1fa91c6e035812915a51286250854883e700d413a827904fa01ac08f8fab15b607cc389871b07b20ddca2d41f380fe16fc0358657264217741bb85b503e64e1c35386c91f723edc58b8dfd047646ea58bd34d1f5a1ccc8d54adb84ea195c362938715ad2b4623c86c50ba22b443474ad5897e4d0201acad504f209d413e803515af47547d74ad584ea09e413e803515ae4d0c56a4ad9842a0d7438b831e95af47547e6403588fa195c96f8691199a1a343bf87911f56345c8a881db18d600dc1bd850f222e2b5c7008021006a085256bc6c51fa245ec2488fca95a72b5c0518ada811f2b5c56d801f15b22c5c7c18ad31ef609ec7bc8251011e45047bf830f08ae00e48318061016a4f8a56dcde71f0e2b4c7bd8adb15ad1a0e32b8c6b217a120492485d307f21a0c3484ad7962e3e0c56c827515a63dec7408279050209f47bc8f851efa195c2e98ccd15ad2c5e56c8ad31ef62c5c6f38b591f0a0a045944b59962e379c5ac80971e052d6656c827516b23de45ad8e8115a63dec13e8f7d03b62c5c6f3937318d642f41fc82b3004233f467d90771efe10e49a691e5045a038c1a24b5b962e028c6f34b5995a63dec58b8de715b209e4594c0a31d01089e11382c4962f2b4c8b58f7a9627011c07680f5099a27a2577cb79218e3032576d0990e662c7a574c32b0589023e0478f0315a63dec8878f8695b32b647c34add8d8648b256ccadd1bce028c56c4add95a63dec56c8adb8126475c7814ad980da3a0206bc0d701ed197e354865e95a72b4c7c280a900f23a02024c0ed0192079c0244ad39f0e02740578f031bce2b4c6d48f7895a7027478180af1bce02a45698e8095af47547c04ad59a1601aa569c04700d201dc84880ab01652b463c086fc891b01942464acf85fe0f8483d89e688630fc43fe83b3086114f629e93ce837306e49604acb832a4ada06fc3ff01bd2b261ff91ee93cf1c1c1cd831293871c3c9eb487586d23cf402c858103c60cfc0c685fd04b520b6388921c81c7038c981476787864d52341c3bf25211946a2f90e10d1d) (ReplayFast.packedGroup 6 0x30441d0838914d62ebc18d935b15fe078c3078b6103a906be1af8381251a300c1a98c4b14ae0c745358aff03c60e1c30783bc830f05cc59f805f173a043c0c383cf22162fb20c3c173167e303c02f8b9d021a217c42d8bc117f61f7460888070dfe38fc1da83cd175e29ac29193ae82e7043c607805f173a043443390d310be216c42e883917822fec3ee835302e6061c60888071c7e06bc53583b7175e0f7486041af8346148c19285db05aa199c57f83211805061e0b9835f060e312c53581a31596104c1928ab107be0f7416a8b7d175e2bfc56483b9036e345a0b9c39f073a30446258a6a821f44845fd410d97f6294c5e08bfb0fba2fb438e894306be31348858381021a2bfc3808a7118062cfc0fd820b05aa13ac06b8bf7036e070c25c8b0702e6300488284ca821b13ac0c38bf680bf2fb46078bfb17821f7408684eb17ee13c44fa839900be043c57f818780b242e2087cc0f250e17f4381830f06a60d5ca6386091806303460487190b6a4c9c5be8823108620ac18981e30bb9017e6078bc117f613c44fa87dd021a13ac5fb80d9250e0e64381835300be20a4407884110e2043c0c881a30b2a29ac21285811822201c57f93af1c7e0b545d783bb167d017e16385fd12860c4c0f1823715fe0da49bc805e821f2f0427889f507321f741a992b708262ac41ef83dd16fa2ebc0db89df06d22bfc12f82d5167d04366078bc117f613c44fa83990e061f741a9885f10ce20a48698313021a29ac0d18acb08262ac41ef83dd16fa2ebc06a81b70b022bfc0f38418821b219c8698c0f09e227d41cc87dd06a6043c4119071064a10444238b7d156206441ed8baf01aa0432087cc0f06a61c0c1cc885f10520c4c43390d309e227d43ee8943058e06bc0c8819d156221d406a8aff05b60b3c0f38c0d16fa2cfc1ff80871dae061c24984ab021e46420d7d2b708262ac41ed83df07ba06bc06a8b7d175e04360868087030d0e661cc839b14d63044212cbed09d6150438a842494e31c045f68c030412313252bc3cf2981294e27889f494a310cc1b387ff085a30341f982d116f90bb61b182ed0859109626584b917ed108e21184250f6e0e0440087ff0ff22fec6068c110e0e295c59f866514a629445be8a6b07622ebc3a5876f10de20ac88983131806078c0f3900315fd295e3838381078e0ebc5358baf0a4635dc434883915b6030455881b913e9294e38383810cca294453583b1175e430c3a5883d2999294638385230bb621bc41591130626300c0f385e115fd277e27884eb13ea4ec45fb482387be10421abcb9d03d6303c30789df06ae208a4efcc0f173a07ac3078381104706343ed8c0d0fba1c8e2598bfa86af1c8c60881eb0c1e0d5c1cc8383072e29ac5d78b3f04be2df45b0882310ce1c043db87dd0fb62fec606853f21b920560e38a6a8e131b3c987441984be2cfa1decb61175e075612f8b7c82e71c5453584050b0a064455881d507c2277c5fb855501a213ac60789c30b761edc1928843107e20ac40a817302022ebc1de83b9167e2e7417f87091806178430e8aff083230224efc71518862c1c25c8497226e132a4ecc3f307020e9421682e1167d1fc6386901a8ae714242a443e7902620ea067c3f70fe2033c3ac87ae823342744f540cf8fe2033c2b783f707020f1c1e4811907ce15cc25584a513ab3d543d749d38b1204a474a49cd82523a2a4d5c129029126368d3808c9167153c9f3457383a60be41fb87f10aea4f9c3d786e30e8e535c2a78191113622cc442821b8202086a2b7c7f127ce0be41fb87f10aea0f9c21a832f06ce12ac25885730ade12cc4f54573a65e12cc252857b0e3610ec58d84e487cf06f41fb82f90fe210d41b38575019e0f241e393e70f5e2ccc1f385730aee1b8ca6b87369117021c162486d93b613ac4ec43e78eae1d644c64119819e0f1c1d782f907ee1fc41a283e710da222c08c8b90931b1fc438d93e6911721b417c83f70fe2033c1d7834511161c3c5c580cf078e0ebc0608a5091171fc41b3874090db1fc406783af05f20fdc2ba83e713ba1d144ea43e785f20fdc3f8857507ce1eba2bac1cd20fd0f9e25980cf075e0f9c2588bac87cf1b8c37984f1099a275a067c2f907ee1fc41a2930f220643cc0e981cd279a335c3a780cf07ce15d45c68a530182276a2bac57509e226322bac4f113be27321f3cb9113ba04660608a56819f335c17c83f70fe243cc98781bd279a440c06793e70eb204643a787572886029c38d882f114d086e06683e6819f222c17c83f70fe242941a2842f065a335c3ac87570e9e1d1c37990f3261e07340de832f03a64f9c255854f279a04640c88cdd0aea126c162821b10da274c71f8e23019e26943e789aa819f04041f38f9d1e12033c84449d3872a0e344e9486d932a13ac4cb421b843613c42778a708437086c43684f109de2aca10dc21b043a13c45664cdd8af611d421c84e491170be41fb87f122064c3c0e981cd085e0cb466b86f10eb21d5c66e93e70e3625d44b084f1111533763d985fb08721c6a66bc3f70fe21eba4efc9df0f9e0e9c71f434586b60f04217422d8e5608b41a24cbda4e645d265ac6c90d19019e03393f8995b1b0c3bc8688902f11bc40b4ac984422b22631c37926812fc66138c290fa22f1a2d5c5ab272529366a386c3260e47ca094cbf1026a)) (q (ReplayFast.packedGroup 6 0x514c6e28ea1013e0d540588ec08417025401186770ec6082c6648ccb1dda0e7477a84ff0a5614947cc814513a6346471f439d801e19dc34283ea84170254011867700d63e640a08e3f23aa34644e642058ea62e920fdc7130d0e1a1433b8095031e07ec96f82050e561614007849d08ea1d4427e879b2682145c2d780b1041604a404a87630a4a0e62105c713012a1a14007818f093a1d443cd86870cfa07ec33b85af016211d427e858500d62d9c1cc4205831e008400780090ba619dc342849d08ea0d5c228845a83f7063c010800f0012174c33b86850d0e4b7c1da849d08ea116c2b38450831f19f410283a30416063c3fb839c82e707ec09b8172831f0e8c10285d30cee1a1433e818f298a2be21d1c20b0046003c2e986770d0a1d8c1d183cd07b632fc66083eb83e6124c3a8934087b71614a1b43cd8746082c04a8021001e174c33b86850e2639340f985a316250e8e10580950042008c2e98763079a0f6c6c8904f07464f0482343a3801219dc3428b1b09220e8a1edc58523aa3b9ca278eee8417025401080230ba6078c342867d0ec6082c71883cd07b63b9c77784ff152e12d42958e790922333c76e8ef901620f868878ec287b72a5c25a848323aa364c6c7854d1ec50f3672691d51b8d0f062aa855717ed0ef676d8ef3238e39da105c0950ba619dc34287130cfa132410587270e86531419783290ef24d04007800b096a07cc235849109ce1312105c095040a19f410543b58e56003c2e785d30cee1a148e884750ea214449a043a386ae1132105c4c915e62fa43088bea812b19f410283b5041602541cec18f15f102561da86850cfa3b2404a818f8b9e174c96490bc812b082c0c783bd076a1e2c3cb81650ba61a14343867d074612d424180210046078c1ed809500d650f41ce83cd07823d746c3907887830f040158bf500950f6e6e38eef27823b721d1c3b500121244227439d873a0e8c5a787c116990f366e38e39015609f471543c189064b520c7c53f001e19dc29e8797001a002c343818f0ad61e8401b418f8f2e003433b8687006e14fc29883bd0016045c0df86870cee14c429f90bb02360fe408b85390782063c07084c4878314fc298877f0cee1a1c5cf811b022e4d0485d83f90686063a1dec3b5001e19dc342867d152e125429e43bb9c7e09f462343b58d0e1a1433b85d300421e5c0068d7d0a1e00da1d1c7c70fb22d5a1cecb5116aa1f0c5a5420b8f16174c33b86850cfa53120b2c68725be1d3c394820b040a003c2e785d30cee1a1434387130cfa4d040f981648733008401185d31dda370c7738ebf06ab1aec1cc41658e9e1ca4011800b073a438495687b524061e343c587e9284e0d540b2882f07462124768878b0f1a1d3c394802300164ab49019427105e01aa1cec7e3219a0cac85f43998cfa08ec10286770d0e4e1c2648b04871b36448ea8cbe86af1cb43a98ad486ab0ce42fa434b963a046a190c47902110c761a79139021d0c6e3a7870b0fc61e62189c129257e3afa17bc32b065a222a12ac36305ee43fa120c1e90cce1c14307870110ca217c426885b0b921b6c57e422d839a45220fec1db052a4dca0fdccdb02e6051474f41d5937e13c45a241c382723afa06ec0dd1f8906de38c8cd0835f23dc3e888f4830f1f9485f417382e604d409c8ecc82e7336c74d40cd819a0f8440840d386ce034c086874081a706bc3fc87ff1002304460681fb038606dc5ce80d30ffe06bc0fd81d5181a1fe460887b702e60d9c1788187085a2bfc19c83f307e22df45d781fd04aa18a460486991fa907f638381e304020c4c601880f10e24eb20dbc1af03f605cc9c781b7167e0bc40fe818715fd06de0fd87ff100206bc60687f9182209d40db40d383f61ffc60687f9035e034c4fa834b06aa2e7457f938f040607f4601868b167e198c71d41fb90022fec3ff8c0d0ff230443db81af01a627d41b38727083a07ec5ce83c307820eb45358b3f175e148c33285db10d220e456d90c315622df418384ed17da2fdc25c80e1045a2a1c51b41fb81a607ec4fa41d590022fec06989f5034229ac0ea83c3173a07ee1a5842283ab20045fd80d313ea066c55883f50ffe30343fc8c11035e05cc1b3842d05e2070e59f81b78cca38ec18292ae835f0e040b98367273630445f681b7167e0bc421683f1175e06bc1c78c7b173906de1d283a9173a31ec53541af975e29ac1ca838d1822437c5ce4173902a034c4fa817301822e720b9c367021a1d044008bfb0ffe30343a185fd0856109c9cd8c1101a627d4393938f037a2ac40b98e23035e2cfc16b866515fe38ec2f0868a835f0c1c291811f04ea082460186611c762934924806d1d9905ce0f1839507522ebc59f820903fa300c57f86610e0a0d5412f8b7d04320b4411e881d10361b6436e94de81a70734086817317f606bc5ce876714d6301c06a8ab1032e03645fb85550afa034c9cd8c110a462fb47f1910b189a1e8463f81291d4106be07a81af00b22bfa0d7c10d02e62fec1b38bed27622fdc0dc8ab10aaa1c9407a804701ee0cec065857d0b7617f49cd8c1113860bfc1a484232292027c16389d906222df4120821907d620d20c3ca511c4505ce40093d6821f1f5416d8410821b1c3c5f6405f981e2f041a9805f173a04344328821021e0d7c0b98b3f030e0e049468c03035e) (ReplayFast.packedGroup 6 0xfae04783571d523bb42ca808f04b211c4231801b001e10ec0578413188e131c38e87150e321a4410a8eff1d72171c13d88e884b3485404782591dda0d5c754859507d6104e208894687d7096426442a7913e12bc44c4259811e485412c82a702aa3a541ab92851d510a9e047921504b210f421d8ccb19924704231846f0a9210e42cd84e10872023c771859b07d63bd212cd21504b10a6e302860711ad096604782a704b2027473f42598536096404784451e010a9e14d808f188e485415383159b9a00ac047835723063aa2153c08f012e12ac73f4259811e0d5c12c8c47013a0a9c98780af125248547548e7f1b9a24f42578963034a470a153c2750d9a1b440478d791df63bfca0d8f0084b338fc0478357058e10cc90a82591d510a6e71f8275011e0d5c21c8ee325e23f8212cc407233e15aa102c2250bf5080e0368ea883eb465c6e6408f86ae11c4231800f0146023c10181f50152024c6238433055e2ec41e58a4f0d1e1b1418a82450872232482184128407023c14f808f0146003c0548203165a0814623847108c610ec12c92c50d1a1a3c38984cf11ca0b6416a893d0c6e235212cc4b10d8a238c12b82d511910816007925b0406023c59680a9188e024c05183570872104c12c81511fd62ea456942038152311c049808f01460d5c21c8e3f080e3f846998d311c1e2e5c1018205059641da102c46308d2238c25894da840738fc1ab84711f7209dc11a831111c6230446e86d7149d07d6047847108c610ec0fa8e3f04061b14262820506120a6c4708bbb0d1e02a43aa8c4721d209dc6a8429b853e023a102c08f121a0a7c04782030d8a24a426281f51c7e11c423188e10d1e0e1405486d70a3e311a101c1f51c7e023c2388463123a0a6c4708205015212c44868c470d1a24a4962838505ae080c463429b811e028c15382ad188e095c46390430b923982102c30901462474047847108c610ec4708a4f015212c43aa8c470d1a24a4962934105ae0cc41a0825b118d07d60478471001e0abc5d881f5077e293c48e41f5811e0abc102408f86ae028c054829b062a311c0fa808f0bc238fc13f829711c117861ab80a301520a6c18a808f18fe0e2a18ac47108de118c00d800f08664d7c15483c307620f2c18a821506c610d419e833307ee2db43b085d522a10a6e054835708e2006c00785e108660a6c13883b124b509161b182448bc302a462381f5011e249448e84b112521ab480c41f58152028c7328c4703ea024c7ba41f5a3ae4172047c0a306ae023c04985f4811f07d405184630bc238fca658c7f0126023c12c8dfb1ca604146f24259a08a49447b4408f86ae11bc23484391fc2023c7f58b9704b2501c7f8858520d917860548c47080e0d5c21c8fe10146503470741f581460d5c0548c470bc238fc20381f504fe3fe22f0c0a9188e028c1ab80930bc217d67fc8e6524a23dd22f0c0a306ae10e42f08e0f1c9235046fd809324aa37922f0c0050bc107d662384071ff2383c7dc85c703e917860518439200e503471045c9847608dc710438b8992247a1c2c38511c20e2c47d4385870a0e0c46e420588e208122bec4ef124115ae16383571c7e10cc20389288a3f0b5c46344c588e2118c2e9851e8957443c780449d825201aa241d097200d109693a8f00884711c423182a5173110766318b92883310a482644139c9237948878e6686af02b421c83571266116c209801b001e0e8c26892230c6618e446588ff0426252c4a681eb0162029c6238eb905ae01b2209c357082312bc49943eb89ae12bc49a43db8c9e191c33543cd82562dd21decc951cca2e4c71043578876029c1de84c906ae047c0a7815b099a1b8c238801b280601ba1dec357015a373408f84c9029e3a541dac0b725350e8e4a3894f087610e427884eb110a4c4c4a2439d8e2617621ccc27500dd0d5e237843b0992133438a9442840f225c4868395125907e60fc820700390d5619790f4861b1b9ca33420b8cae0ddc14e8b4704e1081600d827082eb05340ba811483f70ddc14e92d8831f11e415193f282ef173c2eb85d32616487a0b2c30d01764d0204ac32d063e355a004c1770cfa1a1c33b92df012a1e34004868509222c6c1ab816482ef174c0c7802108b50596228872b29b5025604a80230ba61d8c0b28177197e3b9c6608efb28a60e74777417782ca0254011800b0ba607ec1c6806b023e333c0a18d950252081408b817702d205d482793b71ec507ee0b280950042003c2e986770d0a1a1c33e87631c9a39840a194531caa124c91b41658d0e19dc0c792df02ca003c342849f00d611d40fd8143012a00846408205025107ee38980950d0a003c0c7849f0ea21e6c343867725be11d41ab816500d6082c004835523aa04a4102872b1ac211446cd80b1026a49d468d416583f60254011800f0cee1a1434392df02ca124c1ce8475280a32ec28a816923d632820b2c095004605941d18cba82cb1c4c343809525be07ec0b28023076a0ef43a983570f360e8c77283990162027486a81610312285a1d1c3bd08d6003c33b86850d0e19f41d19236877b082c04a81650046003c2e986770d0a19f43b18475163612549a583cd07460ef21dac68725be08141da43cd9dca3bac61c8ed8877b451c1de43b5831e19dc0078685093e11d21d1c20b0042008c3b18139028a))) (q (q (ReplayFast.packedGroup 6 0xef444780c1038e229a1dec0cb039a24aa1bac47100361d6c1d792ed04d90d5e238846f067a0fc4a68430188761ea212cc259011e1e8c18087030cfa12b424143018f821eec4bf4259811e096417f89510f76253212cc259057f1d1417f893284b31e8c065808f125a20843dd8929095a2472065c08f080a032c3d187bf10420afc25689408197023c20280cb06ae032c04785f3080a12b412c40cb8196254417fc43b0ea5033631c93c48197023c3eb82ff019a032c318881525da1b8c87c83748197032c17f8301106a023c3ea894c819b0bfc04780cd077a2ccc15f84ad12850ef604787d707d50dd61de8374819b0bfc04787d7019a0fae40a93a108060dd61ba895f01a30fac0684403811e20541dec639126d0dd62df88cf0036003c867856b042624043018960860310ec38783bd0ece131a066c4b3019903461ba862d0849033617f808f0faa10f421d82bf11e622e420c83df12ae1c94068840312d60dd438688d527ae43141a78219059e223448b819906020e2406690c88807023c3ea893d09a22354911834f043224140f58ace87d719fc3fc43bd887614ec3cd42ff811e17cc20281af89660962065c0cb2446023c3e881af129e087621d871d099d06be08f846f08c610ec40740cb8742047c04787d1080a11bc231843d087610e4421851d0a92152c40d82590c1e241c34c82ff068e1c1c06085e11886256426687250dc61c64976896d035e0f7c20183eb21da0da41de821d019620444138869098a171c3ba874b24f62462065c0cb01a203dc0dd88ba88070f7c392834705fe07ac10c82cf098a209c41488111082032c068840f11760644201928a9087023c3eb87d5099225344a38835895a24ca415c8ff01822212410c631125e24b43de8922903b107449787c71251206e237846308761d4c2a54815902a25ec3ef8966902b1f543eb89628d3311bc00c811b0d32045a307c60f0fa21f144c1480f8f52152a403c7150876131a3fcc43d0e1a18b42ec441d8ff21f7c3e48968842b006c007841d042907d640381f512c5201e3ef87dd12f11fe64be87cb12c5106621d843908311e86238801b04da11c400d92ed0eb609c23cdc70f098d177e21e870d0bbd1d9e047846f08c610ec454854b0fa2229c3a9c70f09991c0e4bc897d0f7225ea36ec7c312f11b6e237870f29ad0f161e290928db30d9c36bc3f721361eba323c463001e191a34cc56d10610ba6179847100360ba4136468588e2006c14e82708cfb19f434289690f72259a342c7c30f9e260a33ec97f13021ef44b24663875a09c210dc8b7113e244c10d88888c8f071c03a463d887a10e461b41e9a8d2079c0f489028c6318c44c187cb12cd18c63eb87bf12d117ce2f9897f0fba259a1e7c3cf289518a638a86308c1f26043df897e8c13100c85f45f5811e24b449587b90f9e24bc59989228be71f443eb89648bc3223c3e8887e8b930cb4853456b887a10e42f944198ad2138214dc29b083225e228fc7290e9e4542262c34713cd120e49f89410f72250a0d7c1af11dd0fae1f588d8884b10f400d800f259a108e38685dc883b0dd410644198c1223521dec3bd12ed0fae46387d111ad0ef64ba87d1124d0d5e48e893f0fa2250212cc25912f625e43e88928862b0c544b289670f9a258a18ac31512f61f644bf43158fa61f3c4bc42bf857e1f243ea8982857f25f43df897a84b3096449687cd125509663ed87d512fd07d63ed8964811f07d420c83eb06ae108c04786c5062a0afc623808f08e20964231868d0ba61a3c84b806d1a9e35445c283ba857f023c18a85fd00360afc055408f87d6023c1de8dcd1df6109420c43bd87d607d420c841d188e131428f856b077a120a2b5c259077612c447143bd87d6425c01981f5083210ec2b5917b077915ae84b917b192a318c710451f86ae0fac20c8ff5232e3982262c41d03ea09641ab847108c6147c7fa8da51b4e416c5cc84c48a3f0fac20e8c470832096423884630a3e1a3c036917b077632546498b848a3f0fac20e8c4703ea1064241d17b1cc9108e73291971ff11076211843903ea106421e841d0d9a17cc82e94e720b5107620e84828847108c241c09d0155108e258841d8c7a106416380f9084600ac12c846308d24b149138db30839108e0fa83eb04b2118c2348c951cca1b34962841d8846536a0fac31500f207d218ac08f08320fac18a41f588320fac04783570ad607d47544419811e10e4771841d209a106403c8c46883b10e40478ee306ae3f846c68d8b04b211c4231843b083a311c2629097170a401c6318690883b10e40478ee306ae3f846c68d8b08e2118c21e84690a3e4664933904a87d7023c21c83eb1dc602bc623848306ae10e41f58fe1011e3b8c05784c51b1a362c21d85c9083a41322e4c43907d6023c77180af0ad710a4623451f84b211c423193f2898b0eec623825906ae147c71f43eb898a0faa28fc4332935131626280af188d131612c8357095e12cc471893d05b20b3416b891d11e223241b1948087d70fac28f84c5126d0fae1ab83eb0872025c5cb936d28664a4a28fc35707d63fac2c38ff108de11a404b906d172d131612c88e7015e01742588c47119e0b5c4b144ab927e111627589348827220c278893e87d7445404780971cfe0fac8718ef50b36023c04b8e7f21c63bd4237846920d9) (ReplayFast.packedGroup 6 0x213414889390e3242ac2ee82010d1d0a4621c843d0bee24ec33085eb0b6223c40f19400840b08143204241811e1f6c48e82f503a60d8c86840d381a6250c3f680d10cce2502069c1b306d6034c4a087f72101034e25981b301a624f449d86970ec603443dd840f100224e448e86610bfe0f8c95e887b10a61af20d9c4b3127a23240d9893f0482250406887b710021fb448e894305b61d241f182910ad624ec30386be852306cc49f824112820344400891d0fda250c1f18749119212cc49e834f0f6e0a44087883f10e644343d388f10d2e18f449d4291896624f44648241128206cc49f80d1100224743f689430e920f8c39c829111fa1cec00d800f002a00641c0839f07424e3c27688e31a42082403989390c8a198431e88f10d3601b477e429181a21edc21d870707360c7428e84c7126509060d9893f096624f4238801b0fee023c33389430f9224740e98367290210c413941b3919212cc49e801b001e1cbc30881b30c9624e412089410522023c3ed87c1123a250c0e983f7078a23f41099262852324f43db87e70e02250c2b5885d0a4624ea120c939096624f4308847108c61d8c06887cd0cc21a2433e87f3123a0b6c120903711c601b41488ef68cfb24f44a1856b12761a5c82c41b3919212cc49e86830cfa06cc48e88510ffa21847e989408d0712cc49e808f01a21f6c3e08941123a250c38981d307ee147c19482f781f20b1c21a41b3896624f4464861108de10ec00c84390f6e19f448e81d30ffa1fcc4a089431fa62174439910d11e20b9c1f985a109c224d434188e30d3222c404382f703122a6c0d994648d330fbc2ae87208d07199416b86c08cfb2324259867d128216ae2d589328cfb1014397893d087a10ec3b18fd3100a219c86983f1121e431438c89328ccf1c2c331c51f0c8f0ca49c24639860e1c5c37e4397872e237a20ec4c5100e13420fac1f5124624ac3ec8928875b0eb420e89228c6309fc06f462d8e2a1c2c1d145f3887a10ec3be85f30df918a64908553125d183e2aa88da8c0720bc44d45f586620cf421645f388de00643aa877b0236462a2f0c5e10f8e1f044b245e18dba258a2efc70b0a3d16ae21d8628899f1c54267457d8e2a147a267c43b0a82133a2b7c7c10fb225a22aac5550aae22b22b4c341066a2e1a2aac54f0aa6120c466454b8a9e155c2a988bd0906256a29dc5c50b8e40da291c84f0d2e2152282c9510cc22532276c47108c61a24946868e83a3074483f429b8536234c4b9861112e906d62b681b4881f18d42074205887a10e410244e9865e0cfc12d44d1910a25142768946884b1344212895509e22562268c889111e13ac44344c588de10ec234843909c21394070857e890710ec21c80e109d1119e023845a884b13bc276896488470fe463543ed8d3a0fb220fc22127d9106e110917d0589032e06580d11259096606882591305103e2388463087a0fac38682010d1e1762201c55512b90fc61a783dd0712043a1f5c43d08450ef623992a8875b161440e41fb8cae07ea1c9c65519590e2e0ad85aa83e710ec0f94375852e1a0a1b2c61110310d5e2ce8b5c839f1f240e743458f7a3a420dcc36503710c561c990c285d311dc832421b85ca3e2210ac4bf16c903463b180d0840f0a7487541eda9662efa0f4c4671f2d073e3538c408377122c28241af84ee4c22069c43d08724a02068c0d1011e034c0dd87a10cf903460d7808f01a606ec33e831501a215ba0e5c4710036072a0ddc4af01a606ec49f41cb85e209b20ddc08f09661f3449e40d381a612bc0dd41c583d2234446181ed118106ee12c89430db206ba069c1af06ce023c12c80d30dae0712069c1af01a209640dd874501a506ee1b382f921fd06be06581af0376032c257891c835f032c047892b0f9e06bc49141bb9246023c3e98929123e033448e40d181a2032c0dd82ff123d03460dd80d103960bfc0e892231056226a068c1bb04b211bc21d84690872034419d833307ee0fd41f88357083625a448d88bf0afe1c44274890b12ba0e3c76740d1839e06ec1b3842f040e03440dd82590e8a033c4a140d18376073c32380d11f2a0964238846f08c6006c13883ad07620dd410a8549115625a4476890b12e2148c0f6919c840f073c0dd8367085e11c423784630036081c13883b10a9211c400d866308e2118c3478647011e09640e281bb00320f6410a88310bbe1b6c7ac89470fa623ac452896b1966199c7cf4207839e06ec1b3842f078e1b6c04789470fa625320e7c08f04b20ba40e2841f03760d9c84d8ae8838b25f43e989688377023c0e783eb019617d40658345011e1f3c49181bb10fe0e2c12c80cb125e20c42b4857c8377023c1a287cf0196248c12c892f032206ec0e2927d040d073e04783450f9e0964065821b125e248c1de88310ad2248427781cf10fd0ef604783450f9e032c10d8923037e032c10d808f068a1f3c491838b83220724103c01908de047406588af121a1d2c44b820706e6040441d8813135614741c5421b811e0d143e7819108de0064201811f03a619f418a83f7019e06f42ba88e7022e0ea41de89130e9622cc10d440383a6071c44f43bd86ea41ca1d6c3f106b60eb4217434584b2032c238801b125626041fb83bd06b6100c1a28663085d100e065892b011e0fae17c81d306290ef6065892b120e)) (q (ReplayFast.packedGroup 6 0x4c3421241b5887610e419b84e508e211bc23181be811f023c0388015095e11c423784630fd213140da81bf9afa016c21241b580e2005425781b5099e0e8a0dac071002a11640da84af011e1fa426281bf084a30cc9888337068609042f980a9229106fe26282a7114e13ac44e41b580e20054257808f0fd213140e68424811f01c400a84af096211bc21d84690872023c0fa82010e9e4d740da851f066e081427281bd0af506d60388015095e0d12038d39b0e16198c03881b389620052038c071011e03041d6407180e21c2c393847108c610f421d84690fee1fd43c7877d096a0ca4199833501f20b1c3a184590536026ca54407188c606cc3fb84690fea12d43db81bf00e20c6c385846f098a15e40da879f0e8e1a4c0e282e71c46027c17b86290c1e0bd416d897c85ef258c49182db119d0bd62aa86290aa60b6c4ab42e788de00641b5811b0e16118c23484b50d26201c20e85bb0bfa189c17382f705fa0c0434b82f5123e0e1c16d88c4860324bc1c3891a85fb24a41c3891685ef249c1c3891485eb40bc0998f9285cf22ac17b8895114a0c2445141c58e16118c0d987f708d21fd425a8693036a201c038831b098a0db40df836b038a312c26841c580e211c400d834d04e106d6385807108c606cc3fb84690fea12d41b681bf06d61c9c007877b06a606d419487430c7e4894173834d038a0d4469e42e78e16118c0d987f708de10ec18041cb8c6600520dfc1bf210201c416380f906a606fc0e58747013a02a405880af06360dac385846f08c611a43db87f70fea1dec25a836d28321d0c26285fd0c4e15e4173811f12a60bf417a896312262584184c3e90d7d0bf675091e31d3d0bd62c78dc524a239da173c7f50f6e0d4c3a3836b0e161c9c2f988ab112a229445088a307d24cda0e5c1cb210106fe05781b308e211bc23184690fee1fd439d8d7d096906ce038831b011e03041b4407180e20306257801480e301c43a780c10c8e0d4a060c1bf011e01c4394847108de118c21e84690032005425881f507ee0b9c2be80c123322e140d980a7038e06f408b894d105e0a9c3ec88a685cf0c2419480f9058e1a1421741bf8f1601c43f18807074501c61c287790f0a06fc1a983290e860e143bc81bf06a603e4163836b0ad2118c23486c9096a0b9c3c584710036116414d809b00e10a6e194833701f610720dfc46308d20e1436484b50f1a0b9c3c5846f087607240df8459098a201c2bc829b170e0d0c8378a348537201c1ae80a7038e0bf430141bf870a1b240e4856908c611a425a878d05ce1e2c2b581bf170e0ca41ae82f5014e0a6c1c641bf8ad607242318469096a11bc3968343066244b417a829b1b3a06fc0de85f5013a2d8a17ac05d05ea096a1c2c08f070a00542588200870b023c1b4c01509620da21b6c43d0c6617621b5c3090eaa0d4a1b4d39b07590d7619480f9058e10b217ec46f00320bf408d81170eaa06f40e483538e4e1c2c8a84351870a24341cb88f8869b003c1e9807322c50d1638a83a2860313342a242f79126225c16d88a485cf0cf41998b8685230cb419c8a9a848310f421d833706861df2102c32906660bda100c5e1130215bc4be41cb8ef6201a0e4c1f51016023a0dfc1bf12d2100c45f41bf837e22dc2a988b4837f155c2ae8954836b10f421d8638836711c4231930f0d1a1e7207fc6ff06a649e438f40c18e26147a00ac015126e030407f81c90396247410089430f960f8c0df808f07021fd44a081b5073e0e6c43e88e311fa434c20a81b311920d3c20b4201806608120e4c0ff0066030400a81c9040208163f585df0195080600a81cb126d072648e8937128607240e5c93f082624dc21c8933188611120e4c7cb011e1fd44a081bf07020e7c1cd838911c623f4487841511920b3c12f88f0837f1f2c04787f5128206d443e90d3126606fc95c8191033a0694458836d110506fe1a783511192220c31d937c836b350c1a2854f0aa622c42418934836706949aa8882818300542318469018206cc25a80330c5a147a0d9c0c1002a24dc4a180ff0ff6023c3e1939b127d03fe00a846308d212d2069c2e7039503064a080d101a61fbc00a89370826030421c8c43126503064a080d101a61fbc00a80c081a725040688015126e1314255846308d21ffc25a40c1895624da00ac4b30366034c49f80c1002a0d3447e83011265005649f893d12861f0404782050036003c00a801901fe247417a81d30ffa0d8c4a086ff0e921c7c42e885f107221cc42d910d11e20fcc21683810ee21dbc33288e3075e0f1c4878d2107d204b487d40ff927e24f44a187c1011e10142d58804818312cc49e81b301a624fc102801b001e005400c82410f6e1f9c3f98941123a1bfc1a9871f10ba219c41c90d3052206fc100832f06560d741b488fd11060e6c81d80c1116234842b681b50316243c07f874b07ba43ea0dfc01b001e005400c81c9037e348445883a115950a4616382ef05ca238c478839f1045081621e84390bfa18142fb893a8403034c49f84b3127a06cc12087f3123a0d4c3f387b71266080410280d3127e12cc49e81b304821f9c4a086ff0fe624741a987b70bfa1c7c42f885b10ba20e42c2843d08761c64862890f0e960e249d783dd280e43ea100c9410dfe24f42388463087a10e42fb893b0c0a1c7c42e8865109e) (ReplayFast.packedGroup 6 0x4e1c0ca433583b60652192c51304090c7624d947c86130b245b5430185562f4217fc13f10650bf66b98dc285f34c1c10442f78a1e082217ac657053a3332179c0a1188e102c71142f18a12126c10242ef9b9e35046eb40998afe02642bc42ed8902195c84540a1880e02820fcc78d0d861a3a095c12b15a5003e00781f885cf003c63c42e1801e2eaa15fc00f19790a9e00789d48537003c5b74259801e14f2120c00f0e35038e00780e281af003c06b423d801e2c5a10fc00f043d08be0078448845b003ca3b4229801e49aa113c00f2235087600787508433003c9394213801e48da104c00f222d081600784748403003c82f401d801e00720fad2e71c4507ae28a92cb22610746285850d268231920e6c2ab2651072e8e380aa8393304c71141c797423ea20e2cb891c0106fe28890e882e305c494741bd87fe218c16241b5a81e09c20d9c27107fe089a042c00f004642f463581db15b202240428b17003a1d7c2619340832b195c5944193828e21620bbc78b02934854a1d410f821e2a3454e82d1154d043e0878a8b05a62a42087c2cf05b62a82080c193033a06640ca8996819f1c648bf40cd932e0334067814913b61d540808a0a819f043c3bd80ce821f043c0bb8a070a1a06cc3c194408367143471f8e230d7238ec23b877f0a91043e0bb8a070a1a043c23b85490e9e1e0c3bd81bf141a38fc0d98a08821f03344cb814913b61d5450583a90742270417089e482030ea412f89c0819f1434a2040cd8a1a5104067810f0ef627e406689ec819f043c37986eb0de21bd40f489970a3a1d1c50480cf0e9e1d543c1877f0ef628344ed81491c7e1f144f282f913b610cc0c8912500d204040de89a4819f282408789cb0de61bac37886f503d2265c286851d1416151c2a4847d038a06d43e887b913ca28343ad80cf04dd071650586e307020e9c1d089d121ae27920dac6ff0e8e1bc43b8886f10d2218443981b5141a0fb4502862513664ea438085fd2156280a0dac86910721d1c3ad837113b5043e4e5850d140e043c50481bf0a9211f45038a09037e282c3e686ff0a3a1d1c0da876d10d220e44398c35141a1d6c4ed814906e106fe3a787550f061dec50689db0f82052471f41b5932e1bc43b187cd0cca19842a389c1140642ac9f585fd03c608249d589d0821f281c4e586f1132e143428e8747021e283434d81b513b61d5450585470a92443423e887710f2216c40f81bf0cca19844e08a0321564fac2fe863503c608244d989d104320b441a4823c837f28345038a0b0f76176c3b6905d07020ea41d38705101227044e88a0306ce4a32087ca071396265c286851d0e8e1d3c3ad8a0b0a8e15244ed839508fa11fc1f281bf13ca0b4c3ea81c50bb638ec434887107ae20e486990fb021e0c944d9812305de3b120e2c7d50e8e1bc433286611382280c85593eb041218d44e889b30e0e0c720dfc6e306ce1fbc3a041b5940e05241b786f30dd61bc437a81e90a1a1e8c3b087830ef638fc0d9c7c9273627920a4c36f0de61bac37886f503d2265c1c08387072a0e4451989e5141627046388a5706b64a343a7877b03c626cc5018a0d02920b8417989cb140e06cc9cd8a0883671f041b290d90e0105269ff8788820304040a483e706e505de00786f10dc61bd437986eb08ee1294642410f87be0d3c08740d3801e08a4117801c81a32be4834860c8197003c5938f550f61030600784770926166c23a9161225a07a2038c071024643f2038d10715a5006e094806e803309b485d9232802b0a145ac400f8182003c0d980710032032c21c8015101a017431f845a801f05dc03880190196003c00d8739036603440da81bf0876034c48f843d101243142fe87b7129a1b0442b90d312a20fc448841778032034c0d98177036906fe00780710032032c00d8739087610442d384c6836b01c400c800f0196006c39c843b099a232a068c0d301a206d2069c00f00e20064065801b0e720712068c0710366141200dc1b301a5003e06881b30036003c21d80d306c2084c3a981b308e211bc23180151afa028c05680d100e21a240da92db222a35120dac94b01a303440da862f002906d606881cb01a505de4a682db123d034e0388019019605dc00a40d180e2006406580d107d600540698177895e2032069c0d101fa01c400c86c90195034600a80710032032c23184af09622034386817706d900660d9807101820064237846301a2152426440d188c611c4038801903921c6434480c101a606d406881bf10060fdc00d81cd2636006c0e681c708e24c0421c822d011e43bc21241cd838e003c17883c700e60bb48b141c98032071621d84cc837f0bfc00c41b581820064038846f0036003c2348967036a25fc3878367057e25ec00a94bb13fa4e943f7874301a625dc46c84c5130615e431989090426152c34b896f03d6404a0dac0710182259c21d8439037e256c98981b4837f030403884eb12cd06d6278889081a711bc2318c7b0a92087200cc07100320fdc0da80d3037e1fcc0e8841901a2256c4bf84ef112106fe1d181b5803201c43f780d112a1006606080190029023e197916c803301c423784630a86006498e84c509a1006612c846f0032029c21381c7037a045c301407180e20054257834500e2005425784b1087610e404781c90a3e0cdc27281b508b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b42cf8e791d86475c6e3459f8b3e39bc8b58db48b3f1bcc35882b50dc612442d4847723ae1c046e4859f27e2371433e84c71b9913163d284c48cfb1e2c697867c8b3f1c046e48c570d620ad42d484770d92167c6e68db70e6611146dd864125ae49046e247018d62123c32785c1283609fc6df851f02b6183c6e246f3a37236f2371c6e30de636d493a8e728de71bcc75e91d71b811bce88792751b791bae8878edc8dc739e48dc8dc68dbb100c35791b68c1f11dc9999104892f125c284820487530e941d4860e8b3f143c20b8d2e8103123c04091ad02d21e8c2cf46db8c1215e20d7c6b11d5e171411b81af0c323b2c32b87330f2e0a749f08ee28db317148ac46d78a12124c10443018ba60c02365c4c917c919966708cb6887308242878e8e86130c24332420d876e10e410646c7a8c61b0e19693ec8d832e847e346bf82863efa34ac47f0a1e1a5235eca6700b6264a34ed15715a51a6e3b293ba8d3316c475e4095826e3b2a00fcc7f003e0a5c6bf80948d2b054c2a4438f9a5e0e3a182c07306091a1621b9243240106160c282c3225519963328b2a8d071454102467d80863712333c2990cae11f417a86910f224cea332d265166d198e12b8ac289db12642764661897e3f5a32ec6a70be5192e14f80128c8f47546e54645853a0bd41738b832401010e9208db68027195c009804304e249349de45b98cae16e2320cc6b217a08241fc921a8c7f45140d3463d8ec6149231dcbff1b7d18e69428db68c5f03ac4df462da22a36f2314d2851bd5188e22886230899189623e82050a16133437287192421184632b82048c1f03b406441bf89020c9417681bf04790de6287823c862f076c1bc8295062e4632303c15b27c913be60584ef13e1118e36384628c0b1e2c36585f68c0727d44e3869b13e10c4e28e83128c031a942718517022d0e361bb8657071a2d7c138846b042a004c92e45ff8ec617de32b934687ab1d741ea426d83c209b22fac51504790ffe32b900a862f0c5c37e43d58ebe08120fcc29d0cae07e2105d49d053a195c1a9837704e2005c0ef81e1058a4fb419e832b07fe082ca1384650f260f5434845f38902195c14f868f0ec614b22f5c4291c75178603685df84fa0a0471d45db8972150a2ead2ff182916ee21490488b6344f471d82811d9511162e282370c310b7e13e82de83db1e9457741c1852a056c287940b06ee111468c81ed0cb207040f445aba4161a222bfd0bd0afb108c9bd456f8512506a2b6d42d29090e3e404880d20e60d841c7456b8a0614aa18fc31f00d515a601080608ab704a4a1c45558252149a2a5c4c1294514f62a489970f1e04dc7114529851201ba030c25100c1130640683f71005046e25f84c10235147e28f91da8a4703b40758e0a8a3f40e42ad8d7a89df13bc5f94385a0860e1228dcb4b1532155c5aa4505826e4c6210fc21f04a513c65d992c089db099412f91e9040913468dc8e28899f4d4c11744c78f4a1634262c7b718564f9c870843107c9130e0948eeb025a3a4a255d45f0f5a1d64102448d8a7e1a2a241c43305e62f1a23ad36118d511c6a038dea88df0514711446d98564f9c5e34469850601b20a6c29d0cae0534683446385260be20a3c769028d112690190c724750e462478695091905360a681fb872207ea0eac1d516810af6a5f82bd08921f743e58c3c88930af4a5f8bdd0f862f62222c14d0cb910f623e84730a1a142c9a086888877195c14c868e8873108ca2344318f661eb419586e30e7d05f6670817c885f16545ad433585320cd2068c5fd01a1030628480c080e301a40384085a5c2021207fc7d101fd100e84c8402884f11f456e40cf8e5a033a0dac4730369107e23c8cb485c70b8c20f41dd8b9e0772212c3b314dd10762e58ad0883311f48cc44178066439a173d49d05cd10562368eba8827488c840824f041d051e0a3852888230cc41a0825a881f2fe45dc87c500bd0c26909830915cd0db675e836d2041102e9c88542868f0d1c42243f1984e0fc46144403a19e428c10743e98fa60fa21f8c7b918550f760479380871f0f745d38b95071e2f6a1f6ca6114aa0e0c52443eb931e297453143e98fb21f7c5ef43e787ce298451782cf14810f9e1f382d305a228921f3ca2305b628f21f2cbf107ca30b43ed8bca87cb1f543e987cd17910f8e5928bfd16190f7e53a8a8514ee2a0a1a7c34f241620121eecb8f17460e0c5da43c597b218045e943af843a436a1d6c71524ed0af6a5f90b1184e1f145e341cf9e6a0af461f81cf0f9a2f821d3c1390a4d05160a28526826704cc87b43a3865a10b21d0c70d0e850a0e14182791c450e161c28dc6873f08dc13b8772872f02ac6da43918a323fa21a2c47d053e491c0068344871b05340fd4389881a165c5e341f183e24f1c28d86e70bb90e161c282371b750e1e61384af18150dc61b88dd2870b410c7cd4373a78239da1b8c2771bad0a2614482811c45034e06985fa86db051c711436b8a164d021b4c2ab19990d9614c926c86bb002c97c43258caa0c920eec65303b90d6e25f84e0864f1cd4398832686a7195c14e933c86a3143410242f985f249b21a7c77910090c7ea158128812b076c14b801f04a208448a185d5063e025419582c5282a46248a6411d817604721a6c02d23510d261638381080e10cc57143458cae) (ReplayFast.packedGroup 6 0xdcc739849101de1b3423b819127e2181473b8e6d1b6a39e411c8e7f0d5e1ccc3d2874f215e427c58f43738dae0dca231d251050a167c2488c5318ae118c2cf93f109221b3423b819101d618146e38dc51b9a1abc39987a50e9e4c4484f87b31879167e92893051b821b5c8d88dc4851f370498292271b8d0a1623b81910c7639b46da8e7b01de1c4473b859f09220a14368845322b639fc35587a50e9e4c443d98c0c850b18ec7368e7b0e2239dc3278c9d1cf2170ca0d8275050a39c41d5943f051e39a2388cdb501de1c4473c86d105d6114c8cb8e728e234cc46da463b88ee1c443a384910c761d46368845322b649446e48dc51b9a1aac3d2819101ea03ac3a7c4ab142118ee38892511b8e315c6e48dbb1b8a170c327941b04ea0a1431d83ab287e36dc147c763051d1d1e3889251081d1c4638887470e971b4422982ea8e8f166c2498509225a1d1c9288dc71b9213dc2e183db04ea0a1431d943f0ec60a3c31c4747a4a236ea388d3050b36124c284906d2306370227bcdc70d5237220d7c081015e06bc22c84f71932327473787110d8a1c84394c6c505d639dc2c78e7309ae1ca473f840d0d661e945de93e718191ca636282eb08ee169c3c5915b17de11ac9da85428e2313dc7378e7b24e239b2380c6cf0b4e307a27bc1af08b213dc36282eb0e0212448f2934d0896386c3884701835e13dc39484590d8a0bac380472988b21b140228caf0a761c86248934d0e2317b4382c65704124c1c908453b85d61c8227bc1af09ee14ec15a848f08b212449a6915b0bc61b0c77f86b30e0a530c7784705891e0ad423b8497892e193435046c38c9e4f7229dc4f7056a06bc22c81910e02124c2cd915b0a7649c477f840d0b322ee45b986c329011c06887861ba9863b6a29dd10f1d5d13de24781af08b23b14755853b092247949a6915b09a6178c62386ab0b32171c32780eb288a1a7c3dc84f68a773af4871936d1d8106be0d78e6f1cda39e4358823724e239ec38283d79cf239cc91e86d71ced06be1f081af07ad10e624891e5269a11549a98700835f06bc76e8491250a10e20d7c4770a761ac415a861b046e06bc382d34d0bc6323a30dc47703223abc9a6845501d64a14741850f1636520c7fe8c25138d14ee75e80eb23ca134c27a85850b32186c3648c4687af0f84382934d08aa178c1eb807f1d8649c477b43d7891e0f5c35882b50db2502475a43d781fa3b14755853b01d6193c35489ef07ae31345f347059d7a3abc9388ede8e07438c88786d71d810f868e383e08c2b166c2b943f58d9a32321ebc66b1736079c30a42bb8f4a1f82147c37702aa449c14780c707b20f5c1fa82bb01725042040c02d01021c14381469d81da1a72382c0a70101188e8eb93391c9d12368eb8e1683db1acc0f6434da3ae370a040c02d1d3e39d40408dc323ae02c475f4081805a02b474f402d869a0204016848d0c451b6e2cd82e9053615ca246c4530922456c05180a901ea123478c8dd11e5203b435989f10d8a3c949388f1718fe1c4478d448d88a61244225915b014602a423f870509561d1c36d8c7f0e521b1495882ad2492174c24646db88fe12ac36d86c523ae319c7078e070d661e9460e86570c491b6e36d86b30d5a3fe23a3c0f51bfe311c076947f1f811c168ad859b05d64ac435387050db631fc394c72923ae382a394d1d71c1e3804388c63128611b6e8eb86da8c4700b431187111e3a028ca068dd08e23028c39484930b36028c388474585d215cc38a8735a16e030a388c50920da1c42394c72923ae1cc67de90e31f811ca670190e31c0d1b6e6fe8e0b267237fa311c0a9005b39ac6528ca90c4600b475286c50db612448ad8ea90e521acc2318e988db71b141758ea11d3a443c74c80af278236e2016c6231cd600b4248915b1d521aac36d8db900521ca436890891d311ca6754847705d63a84392c4ab27bd1b6e327848f269a178c0578e99056a1a82016ce6b1d3a00b436d91a91b711b6e74e8e6b015e443c74c46239cd611642298db9260a46a2040c0a70101147e247851e810302041a640c38db615ea040c5a908ee02b40408db5018639dc9e08e730922114c8ad87251cfd030e0768c990b5211dc249940d1ce6114c71891a9004e000c31180c309b6047c0604081816246e42d484771b7a02046e2910f1b821244229915b1b9a1c963d2858d09562fea040c509092608242498dbd056a123c6e486ad221e370422994090bc6507c04047219d82438c75e471ba3ae3b022cfcdb506e639ca207cdc121c6371202fcbb700be1f2c207434d869a167c74f87038146381478f91d701523efa2cfc34d015a029c73a91b91b850d362cf8703069a3c8c371d1b91c110d361a687030dc61244054871b1e3245ac6e8471b8e0a475c382871b0e4237f463f86408e431ac42228733053e195c707871f8f164f8238dd1d70d62382ca0d827f2672380463f8dfc8e0b46e46ff434d8e061c147ee8f23069a3822382c7030dc61c6c05487048e373c7493a8dd08e0b1c14388ce0323ae3ef2382d10f24ea37fa381c0a30dc739ac37191b91b711b8e7358ea3015e3a648878e9d007212449a684550dc61132380d3f1045d1b8e2f18e6b1d320ad4358848f0db23a5ca048ea50afa2de45b886c922463aa43998b7a8b3f029c2cf467d9cba475c7b8459f8162)) (q (ReplayFast.packedGroup 6 0x3ac2824043856a1ab48a5400b8016010c63f847f036e08fc1578f70847f010c0db80a90146377c0778f4518fe3d4c0c8823e836f010c0548c7f08fe028c0db82afa492054c32084a5066906de15786b118fe11fc0c8913b02a603ac0db82bb22d2378215dc27f250a3c22157cc7f1c4637541478f472492054c9428f06851f1704a0d83a9287d094613f86b6847f1ab413f81b7852e03d44e284b1137903f608f92828087028c054804308fe368c12891d7250a37d2021c0a308fe368c0548c7f008601848eb910f250a37bc2488640808731fc054804300c34a1407e4043856a475c0308043036d03f68dc8dea80871ac48a5400b832202a400580a304ae010c03f8f451bbe33b4677823501de49c433e865701ea26bc11f933f0c4a26c2021c0a304ae010c07e86b1046e064407a80eb137208fe25889ae81fb010c0c880a304ae11fc6ea80ef0472171407a89af136a0a3407e89b11c461c643cb82af09625132021c0a31ba63cac0779043009d002e05480a3001601fc12891d7008611fc0c8829f0cae03d407592851bea143c6a08d7d1c7209dc4de4043a3ae49c472e400b84ae08fc02182bb221e08dc8eb828f165a05743cb82af0016003406381910cae0d149de8a4f096606f45138af5032e2a3a147c28f0a1e0a34719849104790a3e1468060808708fc147910f23ae38542488379008508fe12b80fd047e0bec35882370b8a2c542588af685f708fc15dc2bb2122350431442bb851a388a11fc28f047e475c6a08042847f494470e8e1304fe08fa147d2511c210a36075947284a34944715424b82d6069a124c6a907b506de9428df680c34a146f64043a50a37a201cc081007239d408180610086494417e4043807239d408180811dce010c8e38ed9092249446e1802108aa4794267934c808700e47738e75020601848f8808100863afc88786b11db20d3422a934d1a7e15f47768b790b324dfa030c0391cea3ba40308ebf23ae370c35682b50c9e123c8878ed9269a178c3504103807239d404080611d7e040c0db94c31dc906de73a8ebf08f2443c76c865720163a2c0d7c16b1af5040e75892711dd1038e28a861080c300e473a8081008702bc9288dc2807302040c881af0072010c059405d81de45a2021c05d08ee064436682a301c6017415186cd008611dc73c80611cee06dc73f86510db901860218e79007236d402e86cd054603bc2cd80611cfe100c2cc86af28d501862cd84770f160182021c03900ba040c02142438b1e1ac415d410380ba11dc0c886cd0546040c071c24b0ba60c0c6c1948728f2104c3298a2d0c86114c071410380ba00e40814211895e3032081c103092206ee1fa8640836f11dc3024103a4a20a3a071ccff05f617ea02ec039032202cc02e8e7b08ee038c73b81030da20944739849108a6456c73f86ab0e49040e02e80e31cee39ec32780391b6a03bc23b8e790d5242542e083ab287e39a43b183a9049239c40818e7e81c700e402e8db501de038c36882eb08a64f6c73940e38b36017473d80391b6a03bc23b8e790b8250fc3b180618ae6047c93f405d80720644059805d092200e423b80610ea246e403080391b8e13dc6e2858f1b92193c62a8c51091e019407584f508be156426a84d903761a7c35184fb0bca17a415c832680c301743a5805d00c200a42cd85090922123c8e2807d02d2525415991370af6137c26d859b0a1244b423b828d229a0afc93e83fd0f0e090c930840b036e46d2030c0390b3611dc6e38dc90b8203ac942941b1b6e50fc3b185732842047c6df83a50191017601c805d260a46a4207405d80724c149b691a91b8100e6057805d08b20844737806100721ca2030c0e323ca3454108805d08b2038c248915b1cfe16640578e6f081a0084030859b177206e42ba83f7226d038e1088e7301c609469b88e7681c7017412884590042038a01cc49123ca00e47e7421180ba35cc02e8211269a479422c83391a2a178c23b82eb0d4e0ad424784968673017410891e508b202bc248915b09a6311c112c59926dd084602e8459015e089410842858b4e4da2071c49322b6166c249850908ee076c10c8205077a038c27290ef0dce4984174879907a20f4c5704225844a443c1b94225856a0644249859b05d6456c83b8ee3081a16645dc86c716e5084602e8459015e3af429d86cf188e4db42b28ec080bb02bc010819100ba084421c83d68423327406d8e791ce639bc9a28e7a81b747949a6845504210176010805d23ca4d3421b822f08aa1244225934d0322036a02ec05d015e089414242bb881a1ccc15d42858e06186c75e42258dae0176010819100ba12448f2934d08aa112c108c437045e036e175850922520904a41832d0672089461292f480bb02bc06d83e1004211dc284849305d60a1402e91c71d7a3b7c11f827522c2084206dc0af01b60f861f08ebd06e73b7c28f8eda81b71b542d3802108ee14242498285238e3af476f84b10b82076c8b08241047e09d42d8821118e6508402992610ae63a249ab90ab01b62aba142c6eb1d8508460ed8ae1198a08420d7c081032206bc14280b2808749446de82b5221e370424893f1041237142878042850b064414286cd08c636d407783731ce612442cf845305d6456c73b8e7f0f4a36d464e8c9901ea02fc4fa945f0c49167e23182851b6a) (ReplayFast.packedGroup 6 0x2c6c74d84bf0266138c569833b011e146468787b50e721e1440240f1891e476a03ec029028e07140b881c700fa2b5c109849103960bd47f2407d80fa475407841cb83963fb48718fdc8397425c3988479091e019436681cb09fe161c292947508be1d8c11f864d2711072e0e58fda81e302bc124407d9f5e0c2c7d840718cae335414986848053051c0e280710052001c059807d000e03c4362847909261164957858503f503c623c84931f7e475c8878e051fb2195c61791e50ace081203ec48f00fa001c073828305ba3f12073cfe708523efa03ecfb5085201e47d4402980e2051c01c8ca9194a07b46dc91d71d3200a475284790926335432b821903e643a2014c0291946329c2a7848f00ca193c22f8503238a01f402582b7057203c407341ed828e3a5c01c807103da3a942498459256216143628479194a32a432b821903e6081487484fd0c7a1a220f6d271015e3a62038c493028e07140b881ed00e2071c109c21305f63f0c8eb8e0885f7425c8488dfe842702ac366847905ea4244a3a8e0119aa0a4c32b82070b9a084a17ad0911c0901c60e2814702e207b40e380af049201c47e182dd806a4732038c479212e471c7de865708aa4d348058d3f0bc601c462382f500dd092684b8fbe83f74a8c0718ad283db2e847d480af05f5071ea0c824882e3051c74b8ea3238e3a740b890911b7105c6751934d0bc602bc74c86b10db1051e0e280b1038e0b740a3817123aa425c15a900908524034362910f200a114c61785ad03da403a0b8c2b505ba05c405691d724e237146e483030d8a30bc22985ad03da37320b8d1d7015a36ea0a3c1c50162071c16e85fd091e03e41898171015a0d3419c849108a6112c0fd84ff0b0e0dcc23c86c5256216b462381471c46195c14e92ab0a490a0e32782870b8e14820fdc06b00da46bc08f813104ea0a0c8198f8f0d8a07ea19cd2f70672311c367837921c6356c035920f235e0db47c5814d204d0de66b3806b00da4b4c8d7811f04ea0a0c7c781fb20650d367088d391a6a153219cc34d1712438c7118d5b0672409c3629461029a3e2a1a6c5931ace4a8c7c794751c460ce481986c5029905c67fd9029015a389c01491af205a11e4362865702e240842488453185e2c6c2d684fd188e12ac3d28391181905c68d7902d00da49140b8828305660d4c7c6431380ca00e47608caf09fe161c8718ebd0922149c29292690ec619343278ec508f21b14102868f0d120a742e585d11a1e301216ec313015a0b748ea83791ff50b7612b80391d823e6c7618eab0b0e171416e85ad2456311a16ecb09232a2c0a0e3c0b1038a168c0e3834d015a0e3c1d191d725de124c63782dd18da11e43628657043207cc874921723990e8e8eb910f066a30bc720438fa3ae36ec9388dc9185e0e369829088869b071c05881c501f202b437991d506990dce8dc94dd27a238b21a6c4931ac23fec8d7902d08f21b1432b8219040a07cc874921510950ce6143942e838f02c40e281c7062702b4189909723aa0ce2189c2570626475c9388dc71b9208dc35884450b8a1ccc6e686c9160a465458a431380fe407c6dd41c781620714056834d06e6071c1bc85a309920e3c8e6806b04ea0a0c1c68312871f116c69f8c470b262f920e3c1c71c56197c7164379a05642447134373a3aa3fea1a6cec31d5642446de4339891a3fea19ace27064f10a47274303a1c6370217ec5ff0a490bd635787330c250b7e71284291c89092612482af9fe610a47e14249a5b60b7c84b8fc5050e09220e3d1d721220bf20e2d1b90a3a00b415781c7038a0bd45d08dfe85eb0bd484b85a908ee0c0c71686c50dae195c6468e290506438c8df8e2529b237aa181c64f050e4f442e3812923ce34ba17ac4771c220b7415a86d70cae386487192411c2a53646f441c78a3a00b40e282af015a071c84b845905ea1b1417580451a263f0487187211f790bd65d091af1f890b7e7d484571f690abe0e2851d000e00b20e2c51d005a0bd40e282af00fe0b7c8eb84770606195c36b9031278221ac81294d91f210c0e8eb82fda35e40da16fce091c5616a415a84291cba2e2471c92d7283a39549208df4855f46e428e802d05ea071415782df05fa425c6ff42fd84ae16a4234815b25ae507409482fd046e09e414e8a2085fb04a471490f71bd50b7e7088dfd056a1ac42d482df25ae507470c92411bd10b7e2d484771c260b7c20284091c421e2c364838e855f46e416e865f1c5a0ad43588237055d0b7670884291c390abe13c82dc838b0bd40e280b10dc5071615782f505fa424417e851d005a02c41fa81c485fb02c417dd1b91bf90bd628e802d015e0bec05682f517423f0a17ac51d005a425c28e802d1712388c8e38fbd269a0bd4124801b04163f1217ac43704ea0a1c06e93bd20d20bd217dc0ad038d0abe28e9419005908fe8e38fca836f12c44c84061810200e405180610152064407a82fb047e35040c880f5055e143c0a9847f036e49c471d8d7b02de027c2498610847f35040a982af047d0bee8dc80eb02a6384415a8d411c2206447098407026e263c4c493ed07e60e8a030c0a300c10aee0c8816b024226140de898880c302a403092510c5206bc6bd816f24e237cc36b8df680c30aec8eb8060857738440d78de8855f11fc19187170e3a35d211fce23036f))) (q (q (ReplayFast.packedGroup 6 0x165493380eb06ca3bc41458339044606a44fc428b96fe0a2c0d4c5a10d663bfa021c1a9014602d40d48077052e147402191b900d2018463f847f250a368c6f642978352028c0d480b505f611ec26486ad2372001c07a80eb250a188c6f88e1729960a5c71a827f137d0cd62ca80eb044506a605a8077035214742148038835302d415a91b90026123c03b82fb0072443c0d4833485f7132405a86ad0b2a0bec25784b317d10bee60b84b117c90a2e5bf84b31701088e1bc89f8835316ec36185e3269902d600980b5035246e40518e2c835302d4034801300ee06a428e800b00c2007c05a81a900261474034807700c246e48418628835302d48dc80130352028c71341a9827216540098d99016a13248dc800723c606a4051859508f638a46f580f5299603ac71189f90ed616843ce89fe8353004c32785951b3246e400380a3099237ac07a8e1101d6171c4c9815105f502d603b80b50a3a00e409a80b500ee14740358038816b004c00380770992445401c8ec5038616540758365038a3b0474280b51d5606a46a9833913f212cc2d0862113f506a60b38e2314da0a2c11140b5802601dc01c81c51d0a0d9476085150c9e03ac2ca85c705f6312405a81a886f312cc4fd437388b24ac21b6c45922b50d9609c8090869b002c7134349826a4eca19ccc25058a0cec914431f8ace352a189c4930d050c2e24985f485f7388c00a876b0cdd0a863568144851716843ce4219895e27a20eec13b253d06ee6878b1a831f11e466a82e10bed02d605a90ac8027004c88a818e835b09c47fe826a831f004c0c781ad00d201dc6d4807c831f004c03b80ab002601a403b807d035a0a8c16380f9000e195c23c86cd031e1d8c0ee80af09222c6c63481bb09fa064c70281290a55077600391c7015e380a0d6cbd50025064e28b85192682212a0c6c0f50289004e00980ed2386004a0a2c0c913e212bc50340c98d4e12c4a114013815e01dc00980a9007205142ca851d03c60b1c00384c901ea03ac09c899302ce0e0415089bf031a372414586cd2912149c41289fb1b8e140443893bb01921abc97d418d80ee02a401c81450b2a001c05780f50a3a132407589f90272478c6e285a10d3637320a2c007015202bc6dc41038b2a4baa07fc1e3027203ac2ca93bb01921d943b5818d085d004e05480770206147403e8595028a17f400384c9015e36ec07a80eb13f203fc09c801323c637342d08dc481ff04e407585950a4e4eec0648501062210bc07f81ac828b02a40a240e38926038a0a2c07700fa040c2ca851d000e13240578dc701ea03ac8fb89f91b8a16845258dcc81e3124c10c401382724a22003c00723aa004a003c013000e161c0c980f1014e05140588c6b03ba0ddc8eb94071d09077600980070b0e13fc0a280b123ae11ba003c0a7028a011c058800705f5051605380b10026064c003807703ba13fc2c380ad280e36dc10581451b7d07760568dc481e3064403b80a701e1051e0768a4a802746e40ee819308f202c4056819100ee02040348147000e389c8878e410cae0a6463590bd0922004c58d83f90afa114416284bf067e138a0eec19100ee020403481470326077436285d306c907762d480b1015a064403b808100d2051c0c9800708f2195c14c92df18d642f40ed924f07f215f416281dd067e0d0419691ed0cce175c3a191a5163635f480a430380420bf632b82992461064e053819285eb395c8eb903283270bd48ea80ad032637248eb80b11d890bd60c88077028e064c056808105fa475c64582f51c9d0bf603b9419237238b217ac06b00da04a40e085de8327064403b8147000e019432780ad01620bd417e926903250bf60c88077028e02b405882f50c9e001c032926905f71c6c6e242f5832201dc040842905ea01dc0c8808123720cd463a886b1bd607040fa42f580ee06440408007032710a426840298b5211dc25a4007814e064403b80290326124c0038479063e07ea16fc6c505bb174c32b920c85734d0410783cf18c907ee32b82190d060922003c00703f6064403b8193239a0c7c2ef41fba372001c0c8807703260b1c056833508ee14240c880770326001c16385a3092602b4214806b00da322408f85df221e03042a4838b05be136c06141c78d8a11e4249865705324b7ca6d81f303f5001e003819100ee47540c94007800e02c42d1819100ee00a40c980ad038e30bc97b91a91c4e4db4712400780ee06440c991d5237201dc0c881930b4602b401481c7000e124c19a8e2d08ee14249738e2302b60d5c30385490f2a1cd215bc4930db5082e9a1820a85270644241414da93a05320e0d4b303810a0e242926e84930a645a4423f858e3ab2109c4810b7107ee20e8bba83f306441a441ed8d02105a0e5c6b11955071e0f1848f0162071c7158d6d1ad215320e3c0b12372389c2848493038e082471641c78c9e07d42e086a902b6183a0c9c07d032600e4056838d23ae071c6db942b1b7e4e746e4847907fd071e28181c5025a11d46e441c5891e473a0c9c0ad01621bca0b8d0e10f5a1d642a1413389fe161c0c9407d838a051c03e80f123aa3ebc003824881e301f40148147038a00e475084ff0b0e438c74e80f11d4a11e43628c2f0b5e04cc17e80b282673a848718e9d09fe03c475286c508f2329465480af23ca4d342f6865703f2) (ReplayFast.packedGroup 6 0xb8c6ab89b122220b5c19a4057859a0c54111883d0b321654438903e80a701840d180d900260b1c03b80b3000e039c075851507020b1c00380770992264c4f1840d00a627241bb89d70e9a2804200944713620b5416d89bf13f6098412040538a2a0b2c16982cf137e088c4fd89b1033a090402b80531346098c08593568347001c009806101b203d403b82c7067206a426480590372001c0d1840d036e1684780905d235e354c80c41b98b2a414c2148eea836f2dfc1678b02835306e49c080b903d5043e2648a3f14b60b3c02c8a2881b33504030801301b2086c1e381b7000e039c075810f00ee13240d489bf05c6088c16b89b08437018400981b7000e039c075810f07020b1c03b84c90352278c206822306ee0b6c4eb89b10e9a511c2008a00836f001c030801301ce0b1c03b83390353024400390551de646bc6a9901283472b945b48bc305a212cc5e2410f8b1e165482840d9802603ac163807701660364003806101ce03ac264899303724e0405c936681cf04d409c8eea81b301dc0308013000e039c00384c901b206a44c940d98992004c163800700ee0ce40d181a900b6016408784b301b2067453641a3800e016c0d48a58821f043c1f3816f026a3bca073c4f101ce06a40db899903460b6c10d8986835304d477591f71de5068e4c482d31331039e26489e280c3039c0ae847700c2124c28481a880c30a5c073815d014603d400380eb18fe004c16380770312082c4c281a3133e0184122899d055e16644d284b313521ae416882bb1f49018600385a700c23e8c9688e58834710340d189a50b4e0abe0908fa6852f35040734021800e0084779407d81ca069403e428b9f4e439482b42859de6163c55285a709663c0435c8aa681cf0a140738013058e067c14581c5833e0554287847703890a2e1aa807716c6449a073c0e7050b4454003921884bf4454125c00703fa3a4c87b8ef2841b001c0fe80eb04963a4a105c16b02de3e8a0fec13502423a4a073c013000e039c206819f222a3c020e2c4930357166c3a2419f88ee0a12073c1550a1e11dc009807701d6039c09a819f092606a62cd80c38c2a1e3c02180c2833f001c779858f02de06aa073c155058e263c059805b14b1036e163828904fe36fa06cca8f153e0b3c551407d934a2a940cf8a18808711dc1748fc90c29004e0218013000e028c8dc8e2e80cb05bc03085a705e610cc4cf40618b1e05bc4d240138026010e0549115000e02bc9288dca8043438c770401fa4a2001c6e54013a22a3b1c003c077003e010c0408013000e2e82009c061003e01dc021808100d201f48dc8013000e37fc7df80211ae63f0c8e384391f79018603b801f008602040038ba100ee007c0218081000e004c03480e700fa46e403080211a26019415791c701b63ef2032c0070026007c7e280770086020403480e72372018403e80651f7a438c9b68fc080cb47942b480d901ee4b9c0fe8e228087010c051804300ca004c03b81a9037f008c92482ad036731ac85e81db041a0bf20d4c0652372007c00380130a3a13240d486c518d2319c021807701be380c8718e07035f124c0df40df8c96037a0d4cdfd1bfe382412b86b1046e111458287330d92383a06fcd4b09220a7c24086c5185e114c0df844d0cc216ba032c0430146010c00f91b90026001c6ff8e0b038a2b4c6a0939d1c0101860d48dfe8087007c03b807d0026001c0ed80430cae0a6463590bd2002493c52f8339058a0d0419680650042355c97a806105f9019603b8007002602ca030c3b9149d010e00f807700fa1474003848f00ca01840218ad302c2435428184c9035e06cc14a8a39038a037a0d7c63123b206ba021c0072372007c03081a900ee01f428e80130992010c105910f1fbd082e003801f00ee01f48dc8061035214742648013008610a48878e9c835f28ec752404380420ad40ed8077269a479411781af03660a541bb81fd01ae010a0d9c5eb1d3506be1c0863102ce05cc51c8a3f04be4dec0c09016835336e42148e0a80c3001c009801f23aa3a62021c1db269a15a40d6401f835206cc02191b9003e028c9428df0803f06a40d980690086007c03b800b06ea01820d4c1b300d206bc00f84810352010c8dc86570626028ca618e4a8367010c03b828a835f010c03b8039003e01840a992488353010c03b91150072007c14f86572372004c0518e27069a2f8c0304043803e001c021851d0992165405180f5066a04e432e404380860ad428e84c90026001c03b81a902c243540d741a9803e01dc00380130b2a1474264820b02ce05cc53684af14cd010e2ca91b90026010c0d480a308e106a600f80430902195c009851d0992165400380770416388c09f8313014603d407585f313f21b242d740438352010a0d7ca3f067203ac4c941a98a3a001c009801f00ee082c0b9865708f20c4c8f192671d81045632b829d06ee0d4c0d98114816b11e407140438026499c9748e84803f004c03b81a900d20a5c28e800b00c2007c8dc80b5008606a414b851d00d201dc03081af210637da14bc1a9008646e414b80a31c9d0a5e0d480a3052d0bd620385951ab90a5e2ca8043099202d48dc8013000e148c07a833513f20d9435982f50b4239920d4c0770352147414541a980ee06a4145d115007106a602184c9016a0ad4009800700ee)) (q (ReplayFast.packedGroup 6 0x49c403f4085800e021405b8107014601b473a4107812e02160038ddb04960c9c05b80071bb6021470b80931b86041c1a48e04820f001c04d8dda810b001c6408ddb010a01b46e140b7800e02dc04b80a31cea09f414082791e9e3d94798934325423c3205bc0b704aa370a05bc00704a2393c23c8ddb092a09f413c8e351c2e4d0c32b8c6b1be208141b780b7025213f40834255800e024c6ed4251800e376c140824b8126370a106c20d040909160c8808084832f348708bca80e710cc039422b935a26a434b89a680e704dc1888a4500e62cba113c46b060a15220d4c1a91575084e91a946d0425088e005808084372adc55c8697156908361de81eb0af1082e32b831303e642340ca41eb8a261d5c10241d1836649220dcc25700ee2c4421890e127ce2c3458787d115cd06de23c86c902c905f63598d3a82cb195c14e938a80131b2432b8479217a31ac14c843b0846107c3c68779231200240b2817c83571704a1f41a9a8da48d434841a3a2be09b437e4193855a49240118657229e31ac0d983b705ca450a0bed0bd03b6108c00e822b058905ce2bf934c82df11e416f416b88ee150a0aec0071ee104ae35884b11615042e27e848919cd0416159817c81af0a041438e1080ef0e147cd40658546064a02bc137025501562d18e3080271b242d692ae800f46e402a8013000e029c03b864680ab015402b800700ee387c7178065212e372a03bc0ad0025015602b80550026001c05380771dd601ac0948141268640f203bc0550026001c06b80e700ee304c71e40778026015407380770605039e2d487970556529c0ad941728861b840e840d78026029c00380ad1b95015602a8065814e004a02cc7e50af1015e058801280ab015400980ad00ee001ca0c80572372398a02bc007237210a47174055802602b400391b91b95014e23c843a80a32b4c096852a80431d9435a86688027001c009802101460142010c00700260084028d1b91c19008600380131d4e02bc00380130d81007e2878204802701440298013003e001c08292d11ca1007e00392511bf1004e00986d7003e00840ae805100a6001c07580f500ee062405480651cb23e8c04f91852069014e05180218026014400f81610dae014412f401f80a2001c00f80a301ea00840d180588043001c009801f00a2028c07580f500ee01540108189041626141578599134a12cc1a2401f80a2004c00f802121aa014c07a805880a7004c028801f0042001c03b80eb00ae02bc81781051f25008624984790a1201540d5401f80a2004c00380770312082c06b8055003e1b1436680210f2e4e5c21982f314262aa41578733025d008600f8479004211ac2504021803e1b1402a80e7278a008423c800700a6092c297828b03fa12ac1ef40e7803e12cc2a34021803e11e423986730966152200fc055000e082c32b801f02d6014c07384910a72042c010416b80aa001c10585310496042e14581fd0b322862073c4790a8a128c029c4790409007e32b801f08f21a240738719216e479402940e780aa001c105847908c212ac125828b03fa286c50f87bb1439035e86a84c91429015636484790f16169c2a4805525390246389948c80fb04044c2807d142501861b383a080ab15242ea854680a30144009805500c20c2c92880071cb20d9472840618026014424080e300aa03ac03091c3000e50d2030cc77002501560518050803f445400f40518026014423c80e3000e039c04891151de5014602884910926014e88a802080a3143c104801380c2004c0288055000e0bd48dc8e5080a3004c029805500a2035c20380eb2372001c6fc816b024a069a06bc00724a238f2028c05500a211ec02980130a1e054c06b8615056e03ac07a810b080e043c09b898e821f166c24987e9008615e2085c007237238f206bc05500a2014c00982c700ee03ac07a8061080e04dc0a9898f0866023c8c385a70c021a544cb8995273613ac4cd4061800e01540758053238638f202ac0a300a3004c16380770166004c02980510216001c76a840704190146029805100aa05cc0b3805981d6036202ac00700a6004c02880550216016202dc5df00dd016623b83131daa101c326849301d604dc02d859900b23c0202dcefd1daa09fc2cd8493058e27044cb89e526ee01661b6806080ab001c02a81a91df901560298013000e01542c7809f23263bca02ac0530026042c0298013000e4fec76a405180a6004c163807706720f74028816702e6043a028c013058e014c1ee8077067211dc02a805b00a201640b7859b0626193406b83090b32042c24980071e02456c03040d78b36143c249912d08ee0c4c11382b104c6035c00e835f01760d7415f87191da505be00982c700a60f7403b84f102de06a6029810b002505be0038efd1daa3bcc203816f0509042e2ef938280c33bf476a82511df1014e003801300c2014c08580eb0352028c0d182c700ee132406c8073137e06dc4e481bd134605ac8dc8df8836f0e04009800705960b3416489e313f6088c4d883b10b3209544eb874d140106a603080530216028c07a41a3827204847d0410b800e004c03b80eb00ad0366264899280af0b1c26181610166132435e40539a82068c0308013058e001c03b80530166039c07582c70992264c1e583c307620f1c4ff89cf13ae26fc02b89c927da) (ReplayFast.packedGroup 6 0x19ac2df8031281a0f6a018c25500d202040778431056a0abc0c8849108a600c41f08407009a0d2c127911c809b26f44f8870913c100c615480308097008c020c27501fa496a017c25500d2020407780a922d210c200ac0a900d2020400a927108610056051801524e210ba00ac64f24e203bc0178c470b4e0054a2887630d2a010200ac015033e0106942840a805f064405186ab004f16640c64021804249c4051805d076d008601080b708a6503493882ce8043008493883b68043116405b40138022088c1b6401183a60e1400883df0722038c1af8013268a0e3a009c021071a0a0c20f801107be00bc1ae8459004e1b3c1c58593002611b42d186ca80270a0c20f80e306be004c2fe80fe804f00841c6845905060e44071835f03a60e143568ffe80430a0c20f801107be00bc1ae839101c60d7c01580670826460c23685a309260e4400883df090e47d497240118506107c0088413250a3d4423680ad0719004614184c901c60d7c008838f0b820e44327841f00420e2c013835d0b4206ac3b583f3283609d400981db28560ddc23681ad0b2a03ac9a680f513f1009e071835f0506107c1c7839103561dac1f9941b04ea1d8c2e0864f00260eac9fe91e30826047c1bb8d1907b2196426483190bb22522008c01109a6114c2488283083e0a8c1bc816f071a051c1ae80550082113c1c580270d9e168425a846500960134236823302f2192439d925882df0a0c20f801109a602b4236859526dd015600884db09be17b42f784d308a612441c880e306be0a0c20f82a306f201041c586cf0b42012c23680b108420e142b6939d07e5012e2ca805480830a0c20f85930b790046229849107220a0c20f80e306be004c1518379089a0044020804b07161aac3b2814706ba164c336852504ea140ca22852d082616fc08f913122ee060410b404b88a6012c1ae81478506107c071835f07224ff4264893080971b3c8f2838d0922114c226802705460de42d084b508ca15e43d592590e76012c07289ea81c70e440e9801306f2038c004838a81c70a0c20f80e3071a05bc0a3838e81c70a0c20f816f071e004c0b986c901c60e2c2c98733025505ce141816f071e074c1c286b1002605cc1ef85e70afe132460d417383a605cc00941d3850602bc1c6841f01624114236416f82de004a0e5c6e7266904ae25884b317f1038e1b093a1213e4264258824c80734e5c9e29260806303d44de4013806200e4236801307be02bc8cb838c807302c4018c38505b60e44018927106bd00c61c88031070a0b6c00983df007200bc0e5835d071e124c2d18373210a0e32018c38505b600c41af9271072100c6236801307be11e41c88039005e16541ae8d9901c6104a009c031071a004c23680ef05b600c41c6812b26620e3a095c0310506004c236841f071a1654229849100ab03bc27a84d32306009c22640138506107c16d8031071a12440958453047211e43628c2f00260154058858503a60e2c1ae838509fe477c29280270ec61134269825d09e61cbc0e7423986be00c41c682db016200141c2412b8506107c018838d05b60e3c11c85c5072204ac1af92710d5251c40d583850c320e2c3b1842b0e5e1b4c884412b872200c41c682db071e171411c812b24560e2a095c39100620e3416d838f0b8a08e424880130b5a02c41c282570d6204ac9ac91688507147401c839080630b6c1c88039015e0e441c2927106be11e4056846d250a104c8fb80e306b900be156846f0003135c242858709fe46c422082830abe13cc27a85250002000c017803107de1d2437f8359278612dc41b85b30dbd0d2e98880fb24b24efa045cb9f0a1e0ddc893915f0696022c00f4007800e0e5a1b8c00706e10bbe00382ee88ff001c57d4475800e33ca238c00719c911be0038c9a88db001c735446b800e3c52234c0071bc1118e0038de288c3001c7b24457800e3c3222ac0071ebd112e0038f468873001c7924431800e3d02217c0071ba9108e0038cde883f001c73a441d800e3d5a20bc0071e11104e0038e68881f001c789440b800e3c1a201c0071b9d0ffe0038f0487ef001c7a243f3800e39c21f0c0071e9d0f7e0038e7287bb001c6ec43db800e3d6a1ebc0071e550f4e0038dda87a3001c6eb43cf800e31721e1c00718bd0ee60038f2c876f001c6e943a9800e33621d2c0071ba10e8e0038f288743001c78c4391800e39f21c7c0071cf10e360038db48717001c73f4385800e39ba1bcc00719390dd60038f1086db001c7b14365800e3da21afc0071cf50d760038e7686a7001c7b6434d800e3d221a4c0071eed0d160038f268673001c7b34335800e3d32193c0071e350c560038f1e8617001c7a14309800e3c82182c0071bb90c0e0038f6085fb001c7b542fb800e3dba17ac0071e7d0b960038f7285c7001c6ef42df800e3c8a16dc0071cd90b5e0038f3885ab001c79b42d3800e3c5a168c0071e750b3e0038f2e859b001c79842cb800e3dd2164c0071bc90afe0038f328577001c62d42b5800e33aa159c00719a50abe0038ce8855b001c64b42a3800e326214bc00718b10a2e2248b3c850b475412a427fa76a2fa2136c4ab1845098e20687a50b2211b212fce2305124bc212ac007010a094412a80971e8109560578251800e0214713809d1bb5092e2568bf6820f153c2c884c4816f)))) (q (q (q (ReplayFast.packedGroup 6 0xb1c03ec00d016501d623c92b1152e089c0594073946230bc19085d10c6601cc19b86fb0652139407d945680e7172c23c93070a92047c035805d092a1c1202ec00d071901460288e0a80ab0e9404e80931bfe2e846dc4051874a02746ff8093085236e2026c31f2629012e2a7843f09ae09fc1364049892a12a4255404595022f6c9bb8b528083103421a817c806f10a40084031801a008417e40238802032a00bc49b06490036006801705ae02a40df4017801a02a41a680a308c608d400680a322ca118a006c0a9001900564f08bb903362a8a006c29f0902003489d8023036500360228031006e005424086570626350400680a7053e028c8218257002e1b2422480a108662af457880df094a1e9405b801f0605005e12b86570d1a1a3c3898091264200641bd9203058a0cfc19680f301de26ec4db8697137100360228031006e195c23d80151a824b8414f86c5177617442e582dd246a00340208235002e09dc23881bb232e0cd2020c3a9037603a49ed82ce802f350455d801707520c442384017a5c2343c11e849f157d003632b829f08f61b1434782dd1776174400a83131a82029c97080a30836493c5bb86352476005c006837d2406087c03a8d7f21b60cc430b880b094608f201bc0151a82029c32b804500620a7c23d8327006e1b145dd82dd246a01741698235062206a431b8b30806f029c15980151a820114018829f01460b7c358823b006e1b24004805d0cc500de01886b10cae11ec00a8313014e0c246a08327053e10cc22483a308121e945ee84b117810056053804500620a7c051801500821b14364803700aa10cc12b9043157a0bcc1938409074500de02086c90d8a1a9c01b80a70062064c0248ad305a60e8c16f812d0a06149c02887cf0889012602086c5006e12cc25880e2808300dc00a80a70cae00c414f847b0d1e1d8c02081b70092021403e86b3081a2cec1e584250946306411e404995a6140c0284041853e11ec17685bf002a0114018819503ae07bc14f8055006e029c0228031009a0b4a01bc015014e195c970804500620a7c051847b0096015401b8315056a0f841668407046a0104364804927c21e143bc820a8093115c18a8303031205b45448b771525010618a83e1080e10cc1b28abd0d66095c3628b3a806f0a7c02a8015014e195c0228031014611ec01086d70e3e084c0c484330892010401b8017001a078403a85370a7e082458d84a501a60124179828b16761a5c59c404986120e8c359851a80831a3c362825720862b1455d8abd158e1c1c1cd80a1068d0056053865700620a7c23d80490096010402a80810e3e10cc179801501fe1a3a00ac0550cae1c7c06f86b30dae11ec3b18037001a01d429b853f04120054252827700e502061f08277059901560ed8054808300c414f80a700820172025c0690102012c64680ff8d8a00ba025c04525a2115a024c657053e11ec05380490b0a12cc251868f047a1d8c27e83a700a101260258193014e011403e86c50962038c56982d3025a0122071c045036e028c0c982570062410c042859715e90216974846a80fb06dc32b829f014611ec3478085277a09c480081bd06de0efc93e83b326f60b1419f832d01e60764080807d0456068410d40858cae0a7c23d868f0f261e043b181b703264b840228031014600340ef81e100ea047c1df83cb24760b1420d833d0dfa07cc042856b15a5021607186b30109038e23591f905f5037e71f827705a102de28e865708f61edc35980850966128c17683af0d1d0216206859707122b9c3629042809700c4053829f00aa076c02e804505fe0a7c23d8055001a01d408f804a80e7098c04f405d864e09dc169405588f606d40ca84a5047901160518045014e0e92022c0a3008a0f44018847b026e0154042805d05c61b1494284030cae17cc189858b06090176018829f014601141e8839f00820eda02ac02f053e0104018829f014601141e8840703220edc1b886570426109c03940458146029c1d2838101464a14177404180460742018c031037e0f5a018c0a3085e108c02280310d8a010417a93c1035e0c2a020c031053e1b140538423008a124417c80de8063029c1d083f700620bd46a584fd005e4fa421840318146494c217402f8a3a01a41114021805e171c017802104f641f2010c0a3015210bc0109045001500be01880a3005e0104010800b0152049c2054031805e0084005847b006202a4a6581031c4500c601780a907ad00be010800b006200bc026802108f603f489d402f8062002c051802e809b0bfc1dc404ba7ee105a018c02108f6028c6a0804b26be047c941803080973504010800b01460edc09383fe808302a4217402fa73a0f42010c0a70042002c23d802f05a602a4a6583a1273a0c9a017c0a724e202a41d040218016028c05383a51ea22b4a00ac2d1057e16443d282408017005405480a300d202040c8802f001600841db842f18fe1ab41e8840701ea03ac09b804102a600c69428402804301a404080a9005e002c018801507ae008407786ad0322028c07a814513e2166436782d08083008c92d898f0e122662018c0ef18fe064405180310922114c8ad843305e603d44f040318062503417a403180460104356864f0cd616fc9ca402f80d2020400a80a90146193c12a82cd08621ab401780130096) (ReplayFast.packedGroup 6 0x2c8456f8b0b09fa0e542d3917104a9033e07d8dcb1b8a373425587a5158e2c8c33f8b1881031ac49ea404d806e0a3402a404b845a0212022c0450096020402a80cf1cb2164425984b10099033e022804b010203ec1cc8dc50f4a01542c884790022125425580b526ee12cc53c40b589662f32047d37504a9020607d83991b99013653493771771012e022867508f203ec01b80b305e20c4c258805500960a740b18a58808b0624000808101f6013401b80550166028404780448103020473086b11ccd028614e80a0811f047c04780df04a9023e23c82f10cf61852022c0fb009a00dc23c8493011e02cc03a8275000202d428482f10072083433c867b01a2311402285730bf24ddc5e38bcf0f9e0f1473040b581f6013401b805500960a7453080b502c5023e026803700aa00040c480fb0b3609540678dc71b9a1aec399840d01be023c06840df806e04e402a40d197b24ddc53f40cf809a166c12a803700aa09d49ba408fa13a45ba040c6b30d76397a026c04d059206340268e670312000473086b1024e163c14e8293009a03ec6e6818900023984733804b0102064435882c9092a11e42d784af011e19e48cd8205003e0344299812907cd023e306860b04ae13a42c081f703fe08bc2774081800211e432b94c4809b000423c8189009a015420680cf08c6396472f84950b1e1aec2558081011d033e0c4804d00aa103400084790d6600a424a84ab01021664047d16f178d020684e843306aa0f24837859907e212bc5f491ff09dd013600081890136118c359805d07860c14263858d0b52095427f91bd0aaa05341e8404b83220a74219402981f602ca000c08100021b1422984910096026c01491d507a5012e02680810d8a0004229804b092203ec02a80b3262a52e470d85ed0e0a0212026c001185e114c07d8037009a02ca040c001185e114c07d8011262a0c7c07d800108a60044a5c85ed262a11e4362809b18a630bc02584910102195c58d808f097e1d6487480ce811f114ca5c85ed262a11e4362809b163612fc27180cf0c3a06dc047834e819f0e4c2d5409188a652e42f693150d8a11e485080cf0cae037a040c0fb18a61c142d74073892a0812025c34306620cf41a086ef0e4e11747dd85d304a5000602580810946000403582f702510006040804b00e600dc04d85a9060a0a5c1e783dd00020f4a040c04b0d8a0624040803701360c1414b83cf07ba00041e981490f2e0652040c04b010203ec059849500aa08a4042d26704a9020636280fb0166125402a804b031201cc0a487970f160bcc2198081010a396c72c85990d660a4a042c56105ee03ca040c78b1c863924870817d1c8d01ce12a926700a9012e0c480fb1b823154628804b1b86064c0c480fb1b82012c6e180110136015405a92e91b6d012e07d8011013601543628dcb009637142cd80730f160242025c0fb0022372c04d80550d8a11e42c7804b01020212025c0fb1b96004424a84af0b4e373435987a5009506568c783d0832700046e2417582ea37ca0c4c42f0312063604d8054831310bc23c8657092a0624713801f0c51062607d92671b7903ee04980fa830343bc93041778b2a03ac4fc416f80d63a620b6d1d5002100de04d80a7002200dc035412d825a50e201bc143013600dc0538010806f00dc0bb809b016205bc225403782ee05b401b847706ae02c40fa417782de05b401b847706ae17820b7c16d006e14246a3878b08fa4a642d284930d9206c42bd9349021105b601b809b02b200440b6816f016211e4218817704fa05941f04177813605640b9c06d002105be04d815902dd05b604d803702b2004436786c90da60db4230833918c210c20acc00d08c2008419c414f8a12124c89682e9097207a201bc03702b205b40a785a308ee124c284820d0086056c08f80b10a51053e2d184770926142410686d70136010c0a792a106e905b604d824482b3124c23b85090b46083436b809b05ca05b40088159008505b604d92e7083a056c0214037813605cc058809b086205b42308339004200da0b6c0f10b4605b404d80b10cae10c40f9831308ae09540c6836d086242f4166823706ca17f4006801104f2195c15a82af008e095c0bb83e1053a358c0d18ac10f261a4456287af0e1a48fa0bbc00d297a00420b6c09b02ee124c2d180f103020abc15a818908e614440b68461016210c412a8047031a16dc0c982cd03f60a640ed82b88327003484b8010831b0ad461781c707b64214166416d813605dc0c0816d0671062604d81770302124c10283390cae11840b6c02102d9060607885a30926026c28486d7040a083413080b114be4bb40c084b90c0e05e20c0c0c103624d8a0bcc30d0bb505de04d847702e711e423d816f88c205b600880b1085210c20a9c2c9060a1e94231412785f6049c0498ef4828f0dac1b4412785f6026c88a8ff082071d8c99240fb81f600842314101a3f20c1207fc49508e610540f5858281f7003423440f38806024c24e8db681c7169c0bb40df875a1a22069c49503da05aa05bc5a921e102063c5807280eb11e454b807c80e70154039825524ce01540398255185e01740498dc10b2a01d40408dc5252e36646db408198aa314400040758b2a4f62039c2c700aa01d4039808101260524048cdcd0b32021602a8dcd0d660b1c64682928103)) (q (ReplayFast.packedGroup 6 0x18b2020c009013610ba00dc3fb0226062a00bc0fb0036372c0208dc3006e0154629804d0182047c075805d09a6005c07d8009003636f435680411b86004401b8055250a459c6db8003211e110c6df80db1b82101c31f405d806e015407d801b0082370c2cd805d0021013607d801b0082370c008804d006e01542cd84b900bb4a5c31c404d806e03ec00d80411b8611dc00b80091b7a372c356801105e21424174926100ba01843c7804c80c300dc02a80fb003601046e184770a12166c2498dcd041a134c112405d81f6006c0208dc324c21d8c284849308ee458400b80091b7a372c3568c5318ae470406d866c809b0134132815f00a705fc08e404d81f6002400d8dbd006e01540208dc324c21e3c6df8407002e036c59a80fb0012006c6de80411b8649843c7801701b61fec5a14041806e01542ca801b01f600246de801701ea03ac1508dca807b076c01e8247058208c2014c32f06760cfc1538098803700dc88a8054802f00dc02a800701f644546e44009813a03ec0089419000f001c01491fb001200040148495000e11e407d8657053231ac0398b8325be0f54029884b2402005c0db871f0492536c0888727190e10445398848802f014c0148007217a0b0c0c4804d002e002402a801b0662325464880411905014e00390bd0312013400b800900aa1b2400d8331192a32446419463081a16443d280b4803711e40148495000e31ac1ea829925be195c039801b00a609540a3864080a7005c07d8dc5001201546e68591031210346e587a50916001c63584790052195c039804d0ac636dc9a181111b7e10cc09f8a648037001c14c92df0052002423c865700e6005c029812700ba006c2e785d71a1e46942e6806a80bb00242cc805480a7001c14c80290cae002402a849508f20174348801b0b16014a02ec00705324b7c014800900aa11e432b80730b9e175c8d280848037001c14c86570052125423c86910036014e12a87970c8100a60048029000e0aec1e1801700120154366805300ca040407940538012015436684790bee1d8c00393c900e20b8c14c865708c6005c182805d009a352c10283dd18720b240db922f08fe4f2c1e9404d800e005c9018c6a800f005c23c8007076e125432b8073009a480c3ac92ad0f6a0b0c8aa404d8012015400380531c421b2407d80811b76013440485a701090136026800700a6388436483b7013a11e40408109000201fc12b806100ed020600380531c42002402a83b7013a062407d8dbb009a384c13e878b011d01de36484790212200c25782911e95014e0048055000e0edc24a809d031203ec6dd804d1c2609f4203813b1c3e005c70c84790f6e1e9425580a108662cf2026c007001201541db8e1f092a02740c4800100fe1ac423c80171c3206dc2558e210b221e940258211020d012e2588722808b04ac1c34017800e005c0048055076e03ec0258dba802f124c23c80170cae07ec8c0822d26860dbc12a80f301be472a00dc00900aa11e4039869109fa040a00bc009092611e402e865703f6460436b8d1906de0f4c07985cd2395002604d8007076e0f0c00b82c90162002200bc09b08c6005c1e88037060a001c1db805d0f6e1e9414c90bd18d611241fc80b103120b1413e84090b922cf200bc01b006e001c70c830501ce392c00b81270b26501c0ba401b88f2006c05b84730a16143402294a706d24d0404d83c2808b001c022401b800e006c022c09b076d006e00d804504aa162427f863c808b005c04d82c880370aac23c8cf908f203ec2e785d700a600cc3388255003601cc0228c571a1e2ea46db4045802e09549a18c6b06de01146818dfa808b13fc2c48554803701749a18c6b080604a49dc401788f2001c364878d013601741db82ab19ce02dc1424007800e005c04e8000800f005c00085fd01f6001a00bc045003602040c4827904aa033c00b86c908f2013403b4081802e1b2423c804d013a01de0b283d0808b005c3648479009a03ec0b28dbe802f006c23c804d03c603ec04080111b7e37346e180d1006e015400b80df0b2e042c0c4825700ee1034022814d096628ac57383b10796195c137869125da1fc41f1414d821600dc07d8dcd00aa062420680451b8e372c3578a2f15d60f2c0a6868a821703ec04e801081a303ec0408011013a03ec0408dcd0036370c6e285890022372c3d2849508f212ac6e386af03c6095c03b81b9164612b457f4081809a078c04082e307a2042c0a980d10312095c13c8237053a112456340d181020b2400d80d102160c14171804d07a211e40f186cd054a194466a807118720f746a5820703e1042e04082c9009a0f4400d8251006e124c02a8029027a165c36682a50216063a040c01b04a202740c480812765028602a818901420112068c46301a202740c440d1803609e42318255019f01bc040c13d0319006e0688189019e125423c80810cae09e400f801a8103033c24a808108f2195c02a80fb05e2007c6e291f901e5053607d8dcd15da371a068c09d019f01341e8808107ea00a2040c1e3006e0204058818904ae026c02e82e304f208dc0db829d0892054c5634081809a026c1e8404d971203ec0088381092a078c23c80fb1712371c2e2804d1b8a02740c4825700ee09dc6e586b10102370406786c901362c5456180550cf21a1c276858f040a) (ReplayFast.packedGroup 6 0x3a6475180ed0d5a1704507402d8b3611dc2848037284a3a9c752941b1d45004e001849b0a12166c89684770f1e470426d820c802303e46948d27194a0a0435b40098006008423b82f10cb6166c284803702be0adc1748615021e010c0098715099a4a9c00484bd010e0dfc0ed801d04d600440ff827507ce01b402b8e9a8043000c2cd84770936142401f803b1a1a2a5c04186d526c615ec3d5818703010026001803708ee0bc43268011001208fc75286b71d45005e1ce90ab24c1004e001859b08ee126c284803702be1854021805880233f1c74c8fc50ade3f0a006c0930005002e001859b08ee126c28480c2801300dc5d040038012002c0088003002600348f1401380620d4a006c00d00a1002e8ea8003801609540ac80ed002244548d4805b00da000c13a80c5009e0c3c11981e7059a083c0099169016210c2009c36d0156174c218842908c100360a180a30021002e00b80b1002e002c0178009068a003400980108017005c017851d28320044026800b014a10e200bc02f002e0084020806c804300bc00b851d0022008401682e4804300bc05380208083010402e8011014e10e4318827b064e31fc169405d80820a042ef803504f211d416a81c10939010600484230742112c18580a700220a2414383d7038204a4205850723920dbc8c0864d07560d3200bc02f001a004400b805d008209d40e485a908ee02dc3cb94b70a162f5a02ec05d000e50340068011005e005c020827904fa018416780e70669018600680111a96143c24e4017801a005c008405d801a004401780ad074200d4020c00d02e500be0c880090a3a017400380f501d2010488a8011001a00bc00580310b1e02a42259197028a1154359849108a6456c165405d81464454008400980ba004401b8061001202bc00b402180420d12030d11500220176051800880b7475418a40558e161d0a013c6f70dca133200bcba10741004e36683090156038c2fe83a30f4a163439986af098e12bc0f280448013004c2fe80510012005c008800d001600bc2304017802e5064028802708f200dc18a865706264c5c22b4027804e00dc02a86d7087101560098027000e03bc02a86d722d2112a02ac6d72831009e01b842900f244541d04013802602a4055801080270144004802706da0fdc009842900a9009e01b800900b6009c01080b280b700dc03e402780a20024230844b000e00dc21c8493004e456c229919708a9009e01b8439000e03bc16586b3004d015636b815c80a305b40048051001a0084003851d099203b4053843901ea4fba028c009004200340288e3b00aa052c1e6837480ab002408f800d004210e4941800680a30084006815702a20dd4010800d250a10e2004c0410012004400380a900aa029c02840558012004402680090022010419c92e91a82103a028c345069a0ce417f841c80830024008804101520d32020c00900220104026c0a70689010600380090022010463f93a708390106003800900220034172800505ad002600491150689002600480b10699002621482e5001210a4172804d068a01048c7841d06a60d242c68051067216a4a0e92a1081d0146163806b2546047c08a840e809b0b1c034819101650106163801780d200dc05940098d92038c8ea8338800f005c003846901f600440048429085d005e00b80fb00b601046e180070272014200bc0fb0082016c6e1801723c63712020c06100ca0104037800901ad0106031806100b6095414a8065009a504c02a80f523c6010400b80091c520a04317404d80120134717812d1bf1013600b804d00ba04b46f9406180b60182032c00700b64572031c05b00ca09440388063239901c61288009000e03ec6e48dbd273a36fa032c0071cc6016c00b80fb04aa396471e81331b95018e00480070bbe0a24716405b8136019400b8009000e03ec02a805b0b4e012421980631b9236f46e58dcd1b7e036ca1840638b4e018c00380711c7a077473140718012001c038825f1c5901c600482f30b0a001c0388e650f4a02d40be40718d5a45ba031c017000e03ec6e28e5703ba027a02dc4770082005c004800701f6016c2a2811f00c6371472b94391c51018e02a804101ea03ac2c789f880b7019402a850f01e6018c00b8009000e03ec6e28e290246016a032c0650b52015423b8041002e03ec03893d301e6018c03b407180ca16a402a80170012001c07d80711b8a395ca698e2880e31e54032853f0b52015423b806301e6031c05d808b19c24dc463e406588ee12540208071254a007c03f809b00c901fe07d80170012001c6e28e570ab638a2038c01701f6056c0aa805501e601c403bd3171b8901c60aa815b00cb03cc031d1f900a9014604d80508083001c032805100c60104003809b085211a2032d11500c7132407d84771b9601040038dc90d5a004424a80171b8a01946e093b509ae018c91e80551b8e163c3808dcd09561e94610824b04d9019607d8dcb002e371424580071b92193c629801100820eac6db806529724c542f184b909c61b0c197833f0209019607d80110992001c6e480171b8a372c32783ab1b6e026c02a804108a6371c35b824301b6067c6e6406381f6026c0084061800e095409e8051013603ec0a1801080bb002407d8dbd0252002400b91e31c51013603193fc8083010402a800901f6))) (q (q (ReplayFast.packedGroup 6 0x21b44ee4009809a00dc004803d066e13740af80c08013013401b8009008a003e284859b016602d418d4009809a14242cd80b301a2042c05884770256001c023836f006e020439b80490a821c5405a829b0fca0154041808722be03b425e8009014e0c8c007914c816b11dc09585090b3602cc3ab878b0779029e05392851d0d029e09b83eb0706262a02ac30701f232946588c9f1986331c09286ad07d9012601b804582be031201ec10d009a0dbc067803d29764204930403d8dae0154284859b0162030c2298627009243bc9309385016a011406f803d014d015602a92fd24c1033e0268509010211dc8b0812b0dae04340038047006e033c07881071962330c663828f197d03c6284859b0162020436780c31016114c2bb87ab0092040a067c47701e21b5c284859b016205e4272803f02461ebc067845305d628dc0199294821b01342848477025600dc040832922c2041e0af8106819f033c15e8e3f1e023bfc1478efa821700dc07ac09f000d011e01b804d02be11dc01b80ab0b3a142408785728077071401d4025808e009204fc04701e90276023809e8137011c04e4011808e026a003c011000d00a60408028820f166c0a74039a2d600e200dc473003503fe395810c80bb11dc02e4075802201d2075c0852151014e19b8052818b11dc30a40c380f2456a03fc07f26a502e603c92b0816b020489a40b3810215e2000c011000102c6040912c8133024c8a9408f810244ba045c0db1b19021611d803880c700fc03f8450800b022c77e80051d6d01160438a7d01bd00c604b803101d6003460980848063022404b80390186036c03c8031008a0b9c05a4045812e00348ea80848063022404b80390186114c07085e301660034042804515a6018c098803080c703143278079016a456c07486ab002602dc24594c8808b025c0628045012e003408f8030808b025c07c80890072030c22980dd01c217bc1bb85ed001a021406d811b008a018c05c810b235e0262022c089012e00e4061845301ba0ddc08d80f9007e036c03c80530226138a01cc0970072011404791d50169023e0228039027a025c0768141025203ac0cf80e90e6613ec27c85850b1a134c07180b6808b00e409a813c807304f404b800d010a03fc04b800d010a03bc2fe803901d21ccc02286af011500e604b800d010a00e4047858f08ee03bc09e811f008e169c07a8121020e143c058403988ee025c0068085027a047c30a80390f1e04dc07540398b36025c006808501de17f402380e90072166439980f5141104f6941813c808b03a42cc8045213e051209ec097001a00c207fc13501fd04e640281cf01d1028e4f089f50f8a27ca050c657053a1a32044d40d0272028c01b80a1001a44540444139a782003404b8089222a0282099c51d009904b623c865700e5012619b9010806300c40b740138062004a004c03100110086018802080070124001403d807a000a048c091000501d6018807480e701cc001412b85e2000a000c0310001034e069800282470614001411d80621a6208ac6650005044e18e8002822313b4001410d8c8a000a085c3170005041e018853c820b00c41794103a342000a080c031077503fe01881c281f700c41aa40f3931a000a03dc07b000503ae0188e2281d300c462340e7952e000a071d29700050386a5c800281bf060c00140dda62a000a06dcce100050366686800281af44ac00140d1a54e000a067c0310da902360468002818b00c47e240c380623f0a05bc0311f8102d60188fbe816700c47e340b180623a12057c2c1000502b6018842c815700c421940a9806210d2053c031056102961618002814700c481140a180623ef204fc03104b502760188252813700c412b409980623ea204bc09b0005024e0bf80028107020c0014087810e000a047c0311d81022e0188ec6811300c475e408580623a62040c49b000501fe24c800280fb02240014079892a000a01fc03f000501de0188c4704763bea027c031009d01c60188fed22f63f02037c4bb234a132a032c58f0b0e3a7a00dc003010e03842b8801b04e5018e001808726cd018601894ce80bb000c24a859b0a12083202dc32f24bd01663da875706a1015e1f283e900ae1f5c3e78bd880af0fa45ed87dd1875014e001832f067605ec4c64051981e043439e404d801a0132027ce9904763a8a026c003006e01340b090d5012e001c07a80ed01b10136026800d0075013688a803700d62e8401886be8083000c28a807302fe126c94b858301fe168493e91788077000c01884c90082025c01b80f5000e126c28a817f225e01ec05f84af09624a5c269804d1d3e3afc77580ef134627e401d89fb032e166435686b113263bb47748ee702ce0f1c1d880531fad013600380bf02ee3a9c74c8a4701da49fc8b48e9d08a6333a020c003012e00dc07a84770992129c05f80068077268c4fc819d13c500c604e8002805f000c36b809d002500b63cb86c50399004e0068009806e2b4c0048011000e004c22992a1002f503474e4013800611dc2cd8a9700660bc432c8509093600248ad820d029e047c0088007006e1a72008c09700050026001803715a600240088c73012e11dc2cd8573023e0ed40034011800611dc1788659002e19342cd80371c62025c22d80070022002c07a811f002600b403580dd1d4e) (ReplayFast.packedGroup 6 0x1c0018191002602ac000800d0032015c010814900ed008623e803501ce0004003846701b2004c00c8003032202ac02b81270022041403c8021011a00ec031843700590086011802080774cb410a816a8043021c01f8020806b000c00984af020a06440558007013e001c07789e08023000c009800100f2006423e832b019600d4257843b000e064405581092132073c09c8e3f0022410c0fc403588fa001c03c80130656032c1978003020a064405580010032195c21d8109003e062c84c8011039e00f4093904300432b9c57885571519004e03c801908fa169c009880309820162009c47d0b4e039c00380190002004c084870d025a177428585b50e860cbc271806308cd004e23e85a7146200bc21e8073002619540104013946211f421e92fd0a8500060008727005e01e400c847d0212172c3824003801a025c02180030032004c2cd9261018a4d2401a4013812e004c750403581c6057a001c01908fa00bc00180010e4e195c40b8072800700d401d854f012e169c055801908fa195ca628003039d00d601d85a71c7e003404b85a701d214748c780348087006423e81088077006404b800d000e052400b402186560d9c9034019808e1e2c03c809700ea02ac00c803b0002008406c92bb0c12023201dc0470f16025c03a802f00f21c9c9cb862700890066023809700ea00bc3c8878b08fa012423980190d0e00ec39394c50c4e4e8a01dc0190d0e1e2c0248509024e14dc29a850f0a1603a423e8047000e025c0558075001a00bc3c8800101b2119c06d91a5189e17c422381710076004404e8201065e02f201dc03b025e0214580401980921424239878b08fa011c04b80ab00ea1e44346804f0002010c00c404f8c665312024c47d00e619ec03c82e124d9011e298812c808749b433b804300fa0962021c78b257649b433b82bd001a1e2c95d80430f221e2c3bf8101199604b480e850f1a39010e3c5812708fa01cc043850b0a6a2a5483381d4807f088404e4001807e025c05c800d01860bac0558657005e000c000809700f211f412c8073039e1a3c3448275260e080c8cb808a807f00fc03c802f0086169c3c58a31008b01143824043895e025c055802f00f200fc00680450086015c38281491995010e01f802f008a01e402183310e0901162e58c4e8087025c000802f00f2195c23e812b083208141a186ed0a6a30c451a403f8e5600fc03c802f0e0900fe30f862b0e5611f437b86f90de2194c2f6923902561a2490487ad04ea11f40958079012e0004039801f04b202ac27080890a6e003415e81271c7e080c01d813b024a3a5201dca17010e0f9a009c0690076004c003403b812e2e8405b40359d52169c74f402b812e00d40154037800e003404b8015002e00c401ac035006d00e601c8aab0aa62ab201cc55d07822fba01bc06d0057025c00bc0171952004c018802f00f200ac23c812d006e114c36280e101ba0b742f785ed097e3a5c382823509c60244197809b15e500de7538ea3005611e40098ea100f200dc36484ab1d521e9439984b100a100de0188ea31d4e1ac4027802b025a11e401f80131d4201e401b808d014a02bc01c906900c6038425f84e3095e0cbc04e8a911616155c0328059164500e6751804f08f232a401780790142536c74b801127e900de0968479042a018c21b8087005b195c9de8273053a0442015cea700563a8c22980dd1d4a193c0098ea10916134c750809f01da02fc44084f5265a117c2a889a080573a9432780310d5a004c750828f01d63a6c2f180630756134c3528ad3018e03b471b8e9e8027004c2cd804c8027004c01b804300723a8a009c03b008600dc0158e9d185e04cc009402b806e00ec5698043006200ac0228009005a477c74b402d8d8a0c0401681cd1d523a7c3b185930a061492022c03700762b4c0218ea50026019c7534013806e004c74f403b808600ec0044043806e01065d08030805f0104021807b005e010c03d800d222a4a1464f4043865200cc020809708ee010c00380e7001a1ba4022874308a6011c88a9490808f03e45d08ca4808b00cc020809700860034003804506521bd41998047015a1e3c2a540478066025c021800d000e01141999204808b0ca419b8c3101f200cc37a86e906661ec43a080a9057a34c40938cc901de163c50389e505b201b2021c0070082025c2d383330b361bd43d88329066e30c405486e90e82011469880ed0085011602080970b4e0ccc2cd86f50f620ca419b8c3101521ba43a08e1b01de010c8cb8d8b095e0372021c4af014501065218041023e025c006800700860ca419b8c3100d627a40778ca48087001c04b800d0082047c52184af00d60ca419b8c310086329407789f8808732e495a8595006e3292020c097000e0cdc1948a430082003407b804d01da264c4fc8d1f2569010600384af06520cdc52180f7017d00560208015134206744f6404181ca00540d28199155900f602b880d01d1008625884af0579003e0c88007001e03bc00384c9013e08644fc400f8b2a163c7724009800e002400791fd0131003e02680090a2a024c047807b006e02049b184770b36027c07683fd24fa04ac02086d704ca099c06b80f3011a014c87780210e7607549ed811c80130134003859b08ee002401b8081013e057c07685730086087400780d106fe)) (q (ReplayFast.packedGroup 4 0xa6c05d84b90eee045c1bd826504d205a4041801d004a00542588019240a1014056938d06c6083c0e5945d034e4f6c04a4019905a1a4c10786330395005607387f513d5002e04b85a7095e02ac08289e0800b025c003809f0012003400b80ef08ee01e4000800b0a1e007c0cf9127018e12ac04380bb1aa6001400984b3095e180a009c47700f2458401785450dc207a2005c007001a025c00b80ef013e000400480110b1e051423b8079001612ac0308015095e264400989f4802b265c50680138f4a07f2005c007001a025c04f801701de0024008858f0192000c08a8477005e169c3c78547019a152c2a480270e1e01ba004c00d00160022008d2851d19000ea06800680030004019847d0d92000c25980110a12017401480b121de034a008c0010966000c008872d276a0d6c069401180021b243628011220201e423e84ab0966001c0018467012e005400989eb01aa30c200ad101024e27ac61880fb00bd0046000807908fa1b2425584b3000e000c3628467012e0cbc2738657003e016c0088013023200540388fda802712cc01c804b07822ac2008c09701e9000e00086c90962038406e86c500fe000c03c80970dae04b407f801b0a1602ac8338036800712cc000cc8d0dae00640008013002200d400193c50e7e1c346224003806a) (q (ReplayFast.packedGroup 2 0xc00380fd0001000e00380970006003400b400393ee000600191150001000e00080970082001a000c009012e001c006801701de000404f80050016004c00180110b1e05144cb89ed03fa29ec04a86a908a604ba009c097000e003400b80ef013e0014005800908ee01e4000850f003e15242a280130e2a) (ReplayFast.packedGroup 1 0x1009a000c00680050002003a002d1150007000c01880068007001c006802a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29630 : (runProg 6 (evenMask 217) (s29630,get4 s29630 0) p29630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h72 h74 h85 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s29630 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3309,Z7518,(R u1 Z8 1)⟩,⟨Z922,(R Z5028 u42 42),Z922,Z922⟩,⟨(R u91 Z1597 91),(R Z5776 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z6782,Z2649,Z2649⟩⟩,⟨⟨(R Z326 u135 135),(R Z4081 u36 36),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1111,Z5188,Z1111,Z1111⟩,⟨(R u101 Z1941 101),Z6008,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2793,Z6917,Z2793,Z2793⟩⟩,⟨⟨Z621,Z4444,Z621,Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5382 u42 42),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),Z6246,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2948 57),(R Z7036 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z766,Z4728,Z766,Z766⟩,⟨Z1500,(R Z5555 u42 42),Z1500,Z1500⟩,⟨Z2433,(R Z6526 u119 119),Z2433,Z2433⟩,⟨Z3193,Z7301,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,Z7654,(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z5073,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,Z5822,Z1642,Z1642⟩,⟨Z2678,Z6805,Z2678,Z2678⟩⟩,⟨⟨(R u72 Z391 72),Z4168,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1132,Z5231,Z1132,Z1132⟩,⟨(R u104 Z2045 104),Z6040,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R Z2829 u183 183),Z6941,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u10 Z672 10),Z4524,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1357 u74 74),Z5413,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2339,Z6328,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7077,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z790,(R Z4927 u36 36),Z790,Z790⟩,⟨Z1516,Z5641,Z1516,Z1516⟩,⟨(R u104 Z2469 104),(R Z6694 u119 119),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3210,(R Z7386 u119 119),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7724,(R u65 Z129 65)⟩,⟨Z1015,Z5111,Z1015,Z1015⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z5872,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2694,Z6850,Z2694,Z2694⟩⟩,⟨⟨(R u10 Z471 10),Z4256,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1186 85),Z5320,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2106 121),Z6088,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2885 u40 40),Z6977,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4584 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1391 91),(R Z5474 u42 42),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,Z6377,Z2374,Z2374⟩,⟨(R Z3101 u108 108),Z7112,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z813,Z4959,Z813,Z813⟩,⟨Z1537,(R Z5716 u36 36),Z1537,Z1537⟩,⟨(R u34 Z2553 34),Z6722,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3269,Z7429,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z191,Z3860,Z191,Z191⟩,⟨(R u85 Z1072 85),Z5144,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1889 101),Z5966,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2764,Z6880,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z4328,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1229,Z5361,Z1229,Z1229⟩,⟨(R Z2217 u108 108),Z6125,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2930 121),(R Z7007 u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4656,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1424 91),Z5521,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2404 u175 175),Z6472,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3155,Z7158,Z3155,Z3155⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5002 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1559 27),Z5751,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2593 u98 98),Z6745,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R Z3289 u192 192),Z7460,(R Z3289 u192 192),(R Z3289 u192 192)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3314,Z7552,(R u65 Z19 65)⟩,⟨Z927,Z5039,Z927,Z927⟩,⟨Z1621,(R Z5782 u36 36),Z1621,Z1621⟩,⟨Z2656,Z6789,Z2656,Z2656⟩⟩,⟨⟨(R u72 Z336 72),Z4096,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1115,Z5193,Z1115,Z1115⟩,⟨(R u37 Z1971 37),Z6018,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2800,Z6923,Z2800,Z2800⟩⟩,⟨⟨(R Z644 u141 141),Z4464,(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5397,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6282,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),Z7057,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,Z4907,Z772,Z772⟩,⟨Z1504,Z5587,Z1504,Z1504⟩,⟨Z2438,Z6590,Z2438,Z2438⟩,⟨Z3197,Z7316,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7673,(R u1 Z89 1)⟩,⟨(R u91 Z977 91),(R Z5079 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,Z5848,Z1651,Z1651⟩,⟨Z2682,Z6824,Z2682,Z2682⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4184,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1138,Z5265,Z1138,Z1138⟩,⟨(R u104 (R u72 Z2052 72) 104),Z6044,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨Z2860,Z6945,Z2860,Z2860⟩⟩,⟨⟨(R u10 Z676 10),Z4540,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1378 91),(R Z5421 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6338,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7081,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z4933,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1520,Z5660,Z1520,Z1520⟩,⟨(R u104 Z2476 104),(R Z6701 u119 119),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3234,Z7399,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3763,Z7784,(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1026,Z5123,Z1026,Z1026⟩,⟨Z1811,Z5894,Z1811,Z1811⟩,⟨Z2698,Z6855,Z2698,Z2698⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z4276 u36 36),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1202,Z5327,Z1202,Z1202⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6098,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u104 Z2899 104),Z6981,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z695,(R Z4597 u42 42),Z695,Z695⟩,⟨(R u27 Z1396 27),Z5487,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,Z6390,Z2379,Z2379⟩,⟨(R u57 Z3106 57),(R Z7116 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u72 Z818 72),(R Z4970 u42 42),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1541,Z5735,Z1541,Z1541⟩,⟨Z2563,Z6728,Z2563,Z2563⟩,⟨Z3273,Z7433,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u85 Z1086 85),(R Z5150 u36 36),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u101 Z1894 101),Z5972,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u182 182),Z6885,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨(R u10 Z576 10),Z4348,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1236,Z5367,Z1236,Z1236⟩,⟨Z2222,Z6146,Z2222,Z2222⟩,⟨(R u121 Z2934 121),Z7024,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R u91 Z1428 91),(R Z5533 u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z6477,Z2414,Z2414⟩,⟨Z3174,Z7162,Z3174,Z3174⟩⟩,⟨⟨Z896,(R (R Z5012 u36 36) u42 42),Z896,Z896⟩,⟨(R u27 Z1566 27),(R (R Z5757 u36 36) u42 42),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2601,Z6765,Z2601,Z2601⟩,⟨Z3294,(R Z7477 u119 119),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,Z7557,(R u65 Z25 65)⟩,⟨Z932,Z5053,Z932,Z932⟩,⟨Z1628,(R Z5788 u36 36),Z1628,Z1628⟩,⟨Z2665,Z6794,Z2665,Z2665⟩⟩,⟨⟨(R u72 Z381 72),Z4116,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u85 Z1124 85),Z5204,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6024 u119 119),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2804,Z6929,Z2804,Z2804⟩⟩,⟨⟨Z654,(R Z4480 u42 42),Z654,Z654⟩,⟨(R u10 Z1324 10),Z5402,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2313 101),Z6302,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),Z7065,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,(R Z4911 u36 36),Z777,Z777⟩,⟨Z1508,Z5595,Z1508,Z1508⟩,⟨Z2445,Z6658,Z2445,Z2445⟩,⟨Z3201,Z7339,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7678,(R u1 Z104 1)⟩,⟨Z985,Z5085,Z985,Z985⟩,⟨Z1655,Z5853,Z1655,Z1655⟩,⟨Z2686,Z6828,Z2686,Z2686⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R Z4216 u36 36),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1147,(R Z5276 u36 36),Z1147,Z1147⟩,⟨(R u104 (R u72 Z2056 72) 104),Z6058,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2866,Z6953,Z2866,Z2866⟩⟩,⟨⟨Z680,(R (R Z4553 u36 36) u42 42),Z680,Z680⟩,⟨(R u91 Z1382 91),(R Z5433 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,Z6346,Z2358,Z2358⟩,⟨(R u44 Z3066 44),Z7089,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u72 Z805 72),(R Z4943 u42 42),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1529,Z5691,Z1529,Z1529⟩,⟨(R u57 Z2490 57),(R Z6710 u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7406,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3828,(R Z7835 u119 119),(R u72 Z172 72)⟩,⟨Z1031,(R Z5129 u42 42),Z1031,Z1031⟩,⟨Z1817,Z5953,Z1817,Z1817⟩,⟨(R u37 Z2714 37),(R Z6872 u119 119),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z531 27),Z4292,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1208,Z5338,Z1208,Z1208⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6110,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u104 Z2904 104),Z6988,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z705,(R Z4616 u42 42),Z705,Z705⟩,⟨(R u27 Z1400 27),Z5503,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2386,Z6400,Z2386,Z2386⟩,⟨(R u121 Z3136 121),Z7123,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z822,Z4984,Z822,Z822⟩,⟨Z1545,Z5741,Z1545,Z1545⟩,⟨Z2578,Z6733,Z2578,Z2578⟩,⟨Z3277,Z7440,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3879,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5165,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z5981,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2780,Z6890,Z2780,Z2780⟩⟩,⟨⟨(R u44 Z585 44),(R Z4384 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u72 Z1241 72),Z5372,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2242 44),Z6158,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2939 121),Z7028,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4692,Z739,Z739⟩,⟨(R Z1469 u21 21),(R (R Z5542 u36 36) u42 42),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2421,(R Z6486 u119 119),Z2421,Z2421⟩,⟨Z3181,Z7167,Z3181,Z3181⟩⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z5017 u36 36),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u91 Z1580 91),(R Z5762 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2636,Z6773,Z2636,Z2636⟩,⟨Z3299,Z7482,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R Z7566 u119 119),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z5066,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1632,(R Z5799 u42 42),Z1632,Z1632⟩,⟨(R (R Z2673 u36 36) u180 180),Z6801,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩⟩,⟨⟨(R u72 Z387 72),(R Z4152 u36 36),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u85 Z1128 85),Z5218,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1997 101),Z6030,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2813,Z6934,Z2813,Z2813⟩⟩,⟨⟨(R Z668 u69 69),Z4504,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1351,Z5407,Z1351,Z1351⟩,⟨(R u101 Z2322 101),Z6313,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),Z7070,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z783,Z4917,Z783,Z783⟩,⟨Z1512,Z5607,Z1512,Z1512⟩,⟨(R u44 Z2454 44),(R Z6665 u119 119),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3206,Z7349,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7700,(R u65 Z118 65)⟩,⟨Z1005,(R Z5093 u42 42),Z1005,Z1005⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5865,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2690,Z6835,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z443 65),Z4240,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1168,Z5297,Z1168,Z1168⟩,⟨(R u121 Z2093 121),Z6078,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2874,Z6958,Z2874,Z2874⟩⟩,⟨⟨(R u10 Z684 10),(R Z4568 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1387 91),Z5459,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6355,Z2367,Z2367⟩,⟨Z3089,(R Z7093 u119 119),Z3089,Z3089⟩⟩,⟨⟨Z809,Z4948,Z809,Z809⟩,⟨Z1533,(R Z5710 u36 36),Z1533,Z1533⟩,⟨(R u121 Z2525 121),Z6716,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,Z7410,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3835,(R Z7849 u119 119),(R u72 Z184 72)⟩,⟨Z1039,(R Z5138 u36 36),Z1039,Z1039⟩,⟨(R u104 Z1863 104),Z5957,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6876 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z4308,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1216,Z5350,Z1216,Z1216⟩,⟨(R u44 Z2177 44),Z6116,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u57 Z2920 57),Z7003,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z712,Z4640,Z712,Z712⟩,⟨(R u27 Z1404 27),Z5509,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2394,Z6458,Z2394,Z2394⟩,⟨(R u121 Z3143 121),Z7127,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4994,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,Z5747,Z1551,Z1551⟩,⟨(R Z2588 u98 98),Z6739,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3281,Z7455,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u135 135),Z3883,(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨Z1107,Z5177,Z1107,Z1107⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5986,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2786,Z6897,Z2786,Z2786⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4424,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u72 Z1247 72),(R Z5377 u36 36),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6233,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2943 121),(R Z7032 u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z760,Z4712,Z760,Z760⟩,⟨(R u85 Z1482 85),(R Z5547 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2429,Z6514,Z2429,Z2429⟩,⟨Z3186,Z7293,Z3186,Z3186⟩⟩,⟨⟨Z914,(R Z5022 u42 42),Z914,Z914⟩,⟨(R u91 Z1590 91),(R Z5771 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2645 u119 119),(R Z6777 u119 119),(R Z2645 u119 119),(R Z2645 u119 119)⟩,⟨Z3303,Z7487,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3311,Z7519,(R u1 Z9 1)⟩,⟨Z924,Z5036,Z924,Z924⟩,⟨(R u91 Z1598 91),(R Z5778 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,Z6784,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z331 72),(R Z4084 u36 36),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1112,Z5190,Z1112,Z1112⟩,⟨Z1958,Z6012,Z1958,Z1958⟩,⟨Z2794,Z6918,Z2794,Z2794⟩⟩,⟨⟨Z622,Z4448,Z622,Z622⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5383 u42 42),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z6249,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),Z7053,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z768,Z4732,Z768,Z768⟩,⟨Z1501,Z5578,Z1501,Z1501⟩,⟨Z2434,Z6577,Z2434,Z2434⟩,⟨Z3194,Z7303,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,Z7655,(R u65 Z67 65)⟩,⟨(R u91 Z970 91),Z5074,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1645,Z5834,Z1645,Z1645⟩,⟨Z2679,Z6818,Z2679,Z2679⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4172,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1134,(R Z5258 u36 36),Z1134,Z1134⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6041,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R Z2830 u183 183),Z6942,(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨Z673,Z4528,Z673,Z673⟩,⟨(R Z1358 u74 74),Z5414,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2345,Z6329,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7078,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z793,(R Z4928 u42 42),Z793,Z793⟩,⟨Z1517,Z5648,Z1517,Z1517⟩,⟨(R u104 Z2470 104),Z6697,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3211,(R Z7390 u119 119),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R Z7725 u119 119),(R u65 Z130 65)⟩,⟨Z1016,Z5115,Z1016,Z1016⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z5874,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2695,Z6851,Z2695,Z2695⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4264,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u85 Z1188 85),Z5323,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2109 121),Z6090,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2896,Z6978,Z2896,Z2896⟩⟩,⟨⟨(R u10 Z689 10),(R Z4588 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1392 91),(R Z5477 u42 42),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z6381,Z2376,Z2376⟩,⟨(R Z3102 u108 108),Z7113,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u72 Z814 72),Z4960,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1538,(R Z5718 u42 42),Z1538,Z1538⟩,⟨Z2554,Z6725,Z2554,Z2554⟩,⟨Z3270,Z7430,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3861,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1075 85),Z5145,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 Z1890 101),Z5968,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2766,(R Z6881 u119 119),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z558 91),(R Z4332 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,(R Z5363 u36 36),Z1232,Z1232⟩,⟨(R Z2219 u108 108),Z6126,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2931 121),Z7008,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z721,Z4660,Z721,Z721⟩,⟨(R u91 Z1425 91),Z5529,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2406 u175 175),Z6473,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3158,Z7159,Z3158,Z3158⟩⟩,⟨⟨Z883,(R Z5003 u42 42),Z883,Z883⟩,⟨(R u27 Z1560 27),Z5752,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,(R Z6746 u119 119),Z2594,Z2594⟩,⟨Z3291,Z7474,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3315,Z7553,(R u65 Z21 65)⟩,⟨Z929,Z5040,Z929,Z929⟩,⟨Z1622,(R Z5783 u36 36),Z1622,Z1622⟩,⟨Z2658,Z6790,Z2658,Z2658⟩⟩,⟨⟨Z346,Z4104,Z346,Z346⟩,⟨Z1121,Z5194,Z1121,Z1121⟩,⟨(R u37 Z1972 37),Z6020,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2801,Z6926,Z2801,Z2801⟩⟩,⟨⟨Z645,Z4468,Z645,Z645⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5399,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6285 u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),Z7059,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z773,Z4908,Z773,Z773⟩,⟨Z1505,(R Z5589 u42 42),Z1505,Z1505⟩,⟨Z2439,Z6598,Z2439,Z2439⟩,⟨Z3198,Z7334,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7674,(R u1 Z92 1)⟩,⟨(R u91 Z979 91),Z5081,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,Z5849,Z1652,Z1652⟩,⟨Z2683,Z6825,Z2683,Z2683⟩⟩,⟨⟨(R u72 Z396 72),Z4188,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1139,(R Z5269 u36 36),Z1139,Z1139⟩,⟨(R u104 (R u72 Z2053 72) 104),Z6046,(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨Z2861,Z6947,Z2861,Z2861⟩⟩,⟨⟨(R u10 Z677 10),Z4544,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1379 91),Z5424,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6340,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7083,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z4935,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R Z1521 u158 158),Z5662,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨Z2477,(R Z6702 u119 119),Z2477,Z2477⟩,⟨Z3247,Z7400,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3776,Z7786,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1028,Z5124,Z1028,Z1028⟩,⟨Z1812,Z5910,Z1812,Z1812⟩,⟨Z2699,Z6869,Z2699,Z2699⟩⟩,⟨⟨Z512,(R Z4280 u42 42),Z512,Z512⟩,⟨Z1203,Z5329,Z1203,Z1203⟩,⟨(R (R Z2166 u74 74) u108 108),Z6100,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2900,Z6983,Z2900,Z2900⟩⟩,⟨⟨Z699,(R Z4600 u42 42),Z699,Z699⟩,⟨(R u27 Z1397 27),Z5490,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,(R Z6393 u119 119),Z2380,Z2380⟩,⟨(R u57 Z3112 57),Z7117,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z819,Z4972,Z819,Z819⟩,⟨Z1542,Z5736,Z1542,Z1542⟩,⟨Z2568,(R Z6729 u119 119),Z2568,Z2568⟩,⟨Z3274,Z7435,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z3874,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5156 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z5973,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u182 182),Z6886,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4356,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u72 Z1237 72),Z5369,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u44 Z2229 44),Z6148,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2935 121),(R Z7025 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z726,Z4680,Z726,Z726⟩,⟨(R u91 Z1429 91),Z5535,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2417,Z6478,Z2417,Z2417⟩,⟨Z3178,Z7164,Z3178,Z3178⟩⟩,⟨⟨Z898,(R Z5013 u36 36),Z898,Z898⟩,⟨(R u27 Z1570 27),(R (R Z5758 u36 36) u42 42),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,Z6767,Z2616,Z2616⟩,⟨Z3295,Z7478,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7559 u119 119),(R u65 Z26 65)⟩,⟨Z933,Z5062,Z933,Z933⟩,⟨Z1629,(R Z5789 u42 42),Z1629,Z1629⟩,⟨(R (R Z2668 u36 36) u180 180),Z6795,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4128,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u85 Z1125 85),Z5211,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6026,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2805,(R Z6930 u119 119),Z2805,Z2805⟩⟩,⟨⟨Z660,Z4488,Z660,Z660⟩,⟨Z1329,Z5403,Z1329,Z1329⟩,⟨(R u101 Z2316 101),Z6304,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R Z7066 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z778,(R Z4912 u42 42),Z778,Z778⟩,⟨Z1509,Z5601,Z1509,Z1509⟩,⟨(R u44 Z2447 44),Z6659,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3202,(R Z7341 u119 119),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7679,(R u65 Z115 65)⟩,⟨Z989,Z5089,Z989,Z989⟩,⟨Z1656,Z5854,Z1656,Z1656⟩,⟨Z2687,Z6830,Z2687,Z2687⟩⟩,⟨⟨(R u72 Z400 72),(R Z4220 u42 42),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1148,Z5285,Z1148,Z1148⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6060,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2868,Z6955,Z2868,Z2868⟩⟩,⟨⟨Z681,(R (R Z4556 u36 36) u42 42),Z681,Z681⟩,⟨(R u91 Z1383 91),Z5443,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2359,Z6348,Z2359,Z2359⟩,⟨(R u44 Z3069 44),Z7090,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z806,Z4945,Z806,Z806⟩,⟨Z1530,Z5696,Z1530,Z1530⟩,⟨(R u57 Z2499 57),(R Z6712 u119 119),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3262 u119 119),Z7407,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3829,(R Z7840 u119 119),(R u72 Z173 72)⟩,⟨Z1036,Z5131,Z1036,Z1036⟩,⟨(R u104 Z1850 104),Z5954,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u101 Z2732 101),Z6873,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z541 91),Z4296,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1210,Z5340,Z1210,Z1210⟩,⟨Z2170,Z6112,Z2170,Z2170⟩,⟨(R u104 Z2905 104),Z6989,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z706,(R Z4620 u42 42),Z706,Z706⟩,⟨(R u27 Z1401 27),Z5504,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z6449,Z2388,Z2388⟩,⟨(R u121 Z3137 121),Z7124,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u72 Z823 72),Z4989,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1546,Z5743,Z1546,Z1546⟩,⟨Z2580,Z6734,Z2580,Z2580⟩,⟨Z3278,Z7441,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3880,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5171,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z5982,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,Z6892,Z2781,Z2781⟩⟩,⟨⟨(R Z612 u74 74),Z4408,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1242,(R (R Z5373 u36 36) u42 42),Z1242,Z1242⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6160,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2940 121),(R Z7029 u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z747,Z4696,Z747,Z747⟩,⟨Z1470,(R Z5544 u36 36),Z1470,Z1470⟩,⟨Z2424,Z6497,Z2424,Z2424⟩,⟨Z3182,(R Z7170 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z5018 u36 36),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1584 91),(R Z5764 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2641 u119 119),Z6774,(R Z2641 u119 119),(R Z2641 u119 119)⟩,⟨Z3300,Z7483,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3508,Z7638,(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z5069,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,(R Z5807 u42 42),Z1635,Z1635⟩,⟨Z2674,Z6802,Z2674,Z2674⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R Z4156 u42 42),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u85 Z1129 85),Z5221,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1999 101),Z6031,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2815,Z6935,Z2815,Z2815⟩⟩,⟨⟨(R Z669 u69 69),Z4512,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1354 u74 74),Z5408,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2325,Z6316,Z2325,Z2325⟩,⟨(R u121 Z2981 121),Z7071,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z784,Z4918,Z784,Z784⟩,⟨Z1513,(R Z5611 u36 36),Z1513,Z1513⟩,⟨(R u104 Z2463 104),(R Z6668 u119 119),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3207,Z7350,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z7718,(R u65 Z125 65)⟩,⟨Z1008,Z5102,Z1008,Z1008⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5869,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2691,Z6836,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z450 65),Z4244,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),Z5314,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2096 121),Z6080,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2877,Z6971,Z2877,Z2877⟩⟩,⟨⟨Z685,(R Z4572 u36 36),Z685,Z685⟩,⟨(R u91 Z1388 91),Z5460,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z6357,Z2368,Z2368⟩,⟨Z3096,Z7094,Z3096,Z3096⟩⟩,⟨⟨Z810,Z4951,Z810,Z810⟩,⟨Z1534,(R Z5712 u36 36),Z1534,Z1534⟩,⟨(R u121 Z2529 121),Z6717,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,Z7423,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3841,Z7850,(R u72 Z185 72)⟩,⟨Z1040,(R Z5139 u42 42),Z1040,Z1040⟩,⟨(R (R Z1868 u98 98) u108 108),Z5958,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6877,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z550 91),Z4312,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1219,Z5352,Z1219,Z1219⟩,⟨Z2207,Z6121,Z2207,Z2207⟩,⟨(R u57 Z2923 57),Z7004,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z713,Z4644,Z713,Z713⟩,⟨(R u91 Z1421 91),Z5510,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,Z6460,Z2398,Z2398⟩,⟨(R u121 Z3144 121),Z7139,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4995,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1553,Z5748,Z1553,Z1553⟩,⟨(R Z2590 u98 98),Z6742,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3282,Z7456,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u135 135),Z3884,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1108,Z5183,Z1108,Z1108⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5993,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2788,Z6898,Z2788,Z2788⟩⟩,⟨⟨(R Z616 u108 108),Z4428,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1249,(R Z5378 u36 36),Z1249,Z1249⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6234,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2944 121),Z7033,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z761,Z4716,Z761,Z761⟩,⟨(R u85 Z1487 85),(R Z5548 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,Z6516,Z2430,Z2430⟩,⟨Z3187,Z7295,Z3187,Z3187⟩⟩,⟨⟨Z918,(R Z5025 u42 42),Z918,Z918⟩,⟨(R u91 Z1591 91),(R Z5773 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2646 u119 119),Z6778,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3305,Z7506,Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3312,Z7533,(R u1 Z10 1)⟩,⟨Z925,Z5037,Z925,Z925⟩,⟨Z1606,(R Z5779 u36 36),Z1606,Z1606⟩,⟨Z2652,Z6787,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z332 72),(R Z4088 u42 42),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1113,Z5191,Z1113,Z1113⟩,⟨(R u37 Z1969 37),Z6014,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2796,Z6920,Z2796,Z2796⟩⟩,⟨⟨(R Z640 u141 141),Z4456,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5386 u42 42),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),Z6257,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2951 57),Z7054,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z770,Z4904,Z770,Z770⟩,⟨Z1502,Z5579,Z1502,Z1502⟩,⟨Z2435,Z6586,Z2435,Z2435⟩,⟨Z3195,Z7304,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3534,Z7656,(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z971 91),Z5077,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,Z5839,Z1647,Z1647⟩,⟨Z2680,Z6820,Z2680,Z2680⟩⟩,⟨⟨(R u72 Z393 72),Z4176,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1136,Z5261,Z1136,Z1136⟩,⟨(R u104 (R u72 Z2047 72) 104),Z6042,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R Z2831 u183 183),Z6943,(R Z2831 u183 183),(R Z2831 u183 183)⟩⟩,⟨⟨Z674,Z4532,Z674,Z674⟩,⟨(R u27 Z1363 27),Z5415,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6333,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7079,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z796,Z4930,Z796,Z796⟩,⟨Z1518,Z5656,Z1518,Z1518⟩,⟨Z2471,Z6698,Z2471,Z2471⟩,⟨Z3219,(R Z7395 u119 119),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R Z7732 u119 119),Z139⟩,⟨Z1018,Z5116,Z1018,Z1018⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z5882,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2696,Z6853,Z2696,Z2696⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4268,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1199 u119 119),Z5325,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2112,(R Z6093 u119 119),Z2112,Z2112⟩,⟨(R u104 Z2897 104),Z6979,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4592 u42 42),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1393 91),(R Z5478 u42 42),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2377,Z6386,Z2377,Z2377⟩,⟨(R Z3103 u108 108),Z7114,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z816,Z4962,Z816,Z816⟩,⟨Z1539,(R Z5721 u42 42),Z1539,Z1539⟩,⟨(R u34 Z2557 34),Z6726,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3271,Z7431,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3862,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1077 85),Z5147,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1891 101),Z5969,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2768,Z6882,Z2768,Z2768⟩⟩,⟨⟨Z565,(R Z4336 u42 42),Z565,Z565⟩,⟨(R u72 Z1233 72),(R Z5364 u42 42),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2220 u108 108),Z6128,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2932 121),Z7022,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4664,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),Z5530,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2407 u175 175),Z6474,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3172,Z7160,Z3172,Z3172⟩⟩,⟨⟨Z884,Z5005,Z884,Z884⟩,⟨(R u27 Z1564 27),(R (R Z5754 u36 36) u42 42),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2595,Z6747,Z2595,Z2595⟩,⟨Z3292,Z7475,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3316,Z7554,(R u65 Z22 65)⟩,⟨Z930,Z5041,Z930,Z930⟩,⟨Z1626,(R Z5785 u36 36),Z1626,Z1626⟩,⟨Z2660,(R Z6791 u119 119),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u69 69),Z4108,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1122 85),Z5197,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1973 37),(R Z6021 u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2802,Z6927,Z2802,Z2802⟩⟩,⟨⟨Z647,Z4472,Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5400,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6293,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),Z7062,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z774,Z4909,Z774,Z774⟩,⟨Z1506,Z5591,Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z6600,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3199,Z7337,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,Z7675,(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z5083,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z5850,Z1653,Z1653⟩,⟨Z2684,Z6826,Z2684,Z2684⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4192,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1140,(R Z5270 u36 36),Z1140,Z1140⟩,⟨(R u104 Z2054 104),Z6054,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2863,Z6948,Z2863,Z2863⟩⟩,⟨⟨(R u10 Z678 10),Z4548,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1380 91),Z5431,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z6341 u119 119),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7084,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z4936,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1527,(R Z5665 u36 36),Z1527,Z1527⟩,⟨(R u104 Z2481 104),(R Z6704 u119 119),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R Z3258 u119 119),Z7402,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3780,Z7795,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1029,Z5126,Z1029,Z1029⟩,⟨Z1813,Z5918,Z1813,Z1813⟩,⟨Z2700,Z6870,Z2700,Z2700⟩⟩,⟨⟨(R u27 Z518 27),Z4284,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1205,Z5333,Z1205,Z1205⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6105,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u104 Z2901 104),Z6986,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z700,(R Z4608 u42 42),Z700,Z700⟩,⟨(R u27 Z1398 27),Z5491,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,(R Z6394 u119 119),Z2381,Z2381⟩,⟨(R u57 Z3118 57),Z7119,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u72 Z820 72),Z4979,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1543,Z5737,Z1543,Z1543⟩,⟨Z2571,Z6730,Z2571,Z2571⟩,⟨Z3275,Z7438,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z3875,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5158 u42 42),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z5974,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u182 182),Z6887,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4368,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1238,Z5370,Z1238,Z1238⟩,⟨(R u44 Z2230 44),Z6154,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2937 121),Z7026,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z728,Z4684,Z728,Z728⟩,⟨(R u91 Z1430 91),Z5537,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z6479,Z2418,Z2418⟩,⟨Z3179,(R Z7165 u119 119),Z3179,Z3179⟩⟩,⟨⟨Z901,(R Z5014 u36 36),Z901,Z901⟩,⟨(R u27 Z1571 27),(R (R Z5760 u36 36) u42 42),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,Z6768,Z2623,Z2623⟩,⟨Z3296,Z7479,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7561,(R u65 Z27 65)⟩,⟨Z934,(R Z5064 u42 42),Z934,Z934⟩,⟨Z1630,(R Z5793 u42 42),Z1630,Z1630⟩,⟨(R (R Z2670 u36 36) u180 180),Z6797,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩⟩,⟨⟨(R u72 Z385 72),Z4144,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u85 Z1126 85),Z5214,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6028,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2810,Z6931,Z2810,Z2810⟩⟩,⟨⟨(R Z665 u69 69),Z4496,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1344,Z5404,Z1344,Z1344⟩,⟨(R u101 Z2317 101),Z6305,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z7067,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z780,Z4913,Z780,Z780⟩,⟨Z1510,Z5604,Z1510,Z1510⟩,⟨(R u44 Z2448 44),Z6660,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3203,Z7347,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z7680 u119 119),(R u65 Z116 65)⟩,⟨Z1001,Z5090,Z1001,Z1001⟩,⟨Z1657,Z5857,Z1657,Z1657⟩,⟨Z2688,Z6833,Z2688,Z2688⟩⟩,⟨⟨Z406,Z4224,Z406,Z406⟩,⟨Z1158,Z5293,Z1158,Z1158⟩,⟨(R u104 Z2058 104),Z6066,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2870,Z6956,Z2870,Z2870⟩⟩,⟨⟨(R u10 Z682 10),(R Z4560 u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1384 91),(R Z5455 u42 42),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,Z6353,Z2361,Z2361⟩,⟨(R u44 Z3072 44),Z7091,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z807,Z4946,Z807,Z807⟩,⟨Z1531,Z5703,Z1531,Z1531⟩,⟨(R u121 Z2516 121),Z6713,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3263 u119 119),Z7408,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3830,(R Z7846 u119 119),(R u72 Z178 72)⟩,⟨Z1037,Z5134,Z1037,Z1037⟩,⟨(R u104 Z1851 104),Z5955,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2734 101),Z6874,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z544 91),Z4300,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1212,Z5341,Z1212,Z1212⟩,⟨(R u44 Z2171 44),Z6113,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R Z2907 u119 119),(R Z6990 u119 119),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z707,Z4624,Z707,Z707⟩,⟨(R u27 Z1402 27),Z5505,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z6450,Z2389,Z2389⟩,⟨(R u121 Z3138 121),Z7125,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z826,(R Z4992 u36 36),Z826,Z826⟩,⟨Z1548,Z5745,Z1548,Z1548⟩,⟨Z2582,Z6736,Z2582,Z2582⟩,⟨Z3279,(R Z7442 u119 119),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1095,Z5175,Z1095,Z1095⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5984,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2783,Z6895,Z2783,Z2783⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4412,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u72 Z1244 72),(R Z5375 u36 36),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R Z6162 u119 119),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2941 121),Z7030,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z752,Z4700,Z752,Z752⟩,⟨(R u85 Z1475 85),(R Z5545 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2425,Z6509,Z2425,Z2425⟩,⟨Z3183,Z7171,Z3183,Z3183⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z5020 u36 36),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u91 Z1585 91),(R Z5765 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2642 u119 119),Z6775,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3301,Z7485,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,Z7640,(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z954 27),Z5071,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1636,(R Z5813 u42 42),Z1636,Z1636⟩,⟨Z2675,Z6803,Z2675,Z2675⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4160,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u85 Z1130 85),Z5224,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 Z2042 104),Z6032,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2824,Z6937,Z2824,Z2824⟩⟩,⟨⟨(R Z670 u69 69),(R Z4516 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1355,Z5409,Z1355,Z1355⟩,⟨Z2329,Z6325,Z2329,Z2329⟩,⟨(R u121 Z2982 121),Z7073,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z787,Z4921,Z787,Z787⟩,⟨Z1514,(R Z5616 u36 36),Z1514,Z1514⟩,⟨Z2464,Z6676,Z2464,Z2464⟩,⟨Z3208,(R Z7351 u119 119),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R Z7721 u119 119),(R u65 Z126 65)⟩,⟨Z1011,Z5104,Z1011,Z1011⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5870,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2692,(R Z6837 u119 119),Z2692,Z2692⟩⟩,⟨⟨(R Z455 u74 74),Z4248,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1176 85),Z5316,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2100 121),Z6082,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2880 u40 40),Z6973,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z686,(R Z4576 u36 36),Z686,Z686⟩,⟨(R u91 Z1389 91),Z5463,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2369,Z6358,Z2369,Z2369⟩,⟨(R Z3099 u108 108),Z7107,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4956 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1535,(R Z5713 u36 36),Z1535,Z1535⟩,⟨Z2537,Z6719,Z2537,Z2537⟩,⟨Z3267,Z7425,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3858,(R Z7852 u119 119),(R u72 Z186 72)⟩,⟨Z1041,Z5140,Z1041,Z1041⟩,⟨(R u37 Z1885 37),Z5959,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,Z6878,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z4320,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1224 u8 8) u152 152),Z5357,(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨Z2209,Z6122,Z2209,Z2209⟩,⟨(R u57 Z2927 57),Z7005,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z717,Z4648,Z717,Z717⟩,⟨(R u91 Z1422 91),Z5518,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z6469,Z2401,Z2401⟩,⟨(R u121 Z3149 121),Z7141,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4999,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),Z5749,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2591 u98 98),Z6743,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3283,Z7457,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u135 135),Z3886,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1109,Z5184,Z1109,Z1109⟩,⟨(R u101 Z1939 101),Z5996,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2790,(R Z6899 u119 119),Z2790,Z2790⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4432 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1254,(R Z5379 u36 36),Z1254,Z1254⟩,⟨Z2276,Z6236,Z2276,Z2276⟩,⟨(R u121 Z2945 121),(R Z7034 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z764,Z4720,Z764,Z764⟩,⟨(R u85 Z1493 85),(R Z5550 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2431,Z6517,Z2431,Z2431⟩,⟨Z3188,Z7296,Z3188,Z3188⟩⟩,⟨⟨Z920,(R Z5026 u42 42),Z920,Z920⟩,⟨(R u91 Z1592 91),(R Z5774 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z6779,Z2647,Z2647⟩,⟨Z3306,Z7508,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z3313,Z7538,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z926,Z5038,Z926,Z926⟩,⟨Z1620,(R Z5780 u36 36),Z1620,Z1620⟩,⟨Z2654,Z6788,Z2654,Z2654⟩⟩,⟨⟨(R u72 Z334 72),Z4092,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1114,Z5192,Z1114,Z1114⟩,⟨(R u37 Z1970 37),Z6016,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2797,Z6921,Z2797,Z2797⟩⟩,⟨⟨(R Z643 u141 141),Z4460,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5387 u42 42),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z6269,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2953 57),Z7056,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z771,Z4905,Z771,Z771⟩,⟨Z1503,Z5584,Z1503,Z1503⟩,⟨(R u44 Z2436 44),Z6587,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3196,(R Z7305 u119 119),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z7657,Z88⟩,⟨(R u91 Z973 91),(R Z5078 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1648,Z5847,Z1648,Z1648⟩,⟨Z2681,Z6823,Z2681,Z2681⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4180,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1137,Z5264,Z1137,Z1137⟩,⟨(R u104 (R u72 Z2050 72) 104),Z6043,(R u104 (R u72 Z2050 72) 104),(R u104 (R u72 Z2050 72) 104)⟩,⟨Z2859,(R Z6944 u119 119),Z2859,Z2859⟩⟩,⟨⟨Z675,Z4536,Z675,Z675⟩,⟨(R u27 Z1377 27),Z5417,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6334,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7080 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z4932,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1519,Z5659,Z1519,Z1519⟩,⟨(R u104 Z2475 104),Z6700,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3233,(R Z7397 u119 119),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7783,Z141⟩,⟨Z1019,Z5121,Z1019,Z1019⟩,⟨Z1799,Z5890,Z1799,Z1799⟩,⟨Z2697,(R Z6854 u119 119),Z2697,Z2697⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z4272,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1201,Z5326,Z1201,Z1201⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6094 u119 119),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2898,(R Z6980 u119 119),Z2898,Z2898⟩⟩,⟨⟨Z691,(R Z4596 u42 42),Z691,Z691⟩,⟨(R u27 Z1395 27),Z5481,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,Z6388,Z2378,Z2378⟩,⟨Z3105,Z7115,Z3105,Z3105⟩⟩,⟨⟨(R u72 Z817 72),(R Z4969 u36 36),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1540,Z5734,Z1540,Z1540⟩,⟨(R u34 Z2560 34),Z6727,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3272,(R Z7432 u119 119),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3864,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1083 85),(R (R Z5148 u36 36) u42 42),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1892 101),Z5970,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,(R Z6883 u119 119),Z2771,Z2771⟩⟩,⟨⟨(R u10 Z567 10),Z4344,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u72 Z1235 72),Z5366,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2221 u108 108),Z6145,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2933 121),Z7023,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4668,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1427 91),(R Z5532 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,Z6476,Z2409,Z2409⟩,⟨Z3173,(R Z7161 u119 119),Z3173,Z3173⟩⟩,⟨⟨Z894,Z5010,Z894,Z894⟩,⟨(R u27 Z1565 27),(R (R Z5755 u36 36) u42 42),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2600,Z6764,Z2600,Z2600⟩,⟨Z3293,Z7476,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,Z7556,(R u65 Z23 65)⟩,⟨Z931,Z5043,Z931,Z931⟩,⟨Z1627,(R Z5787 u36 36),Z1627,Z1627⟩,⟨Z2662,Z6792,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z380 72),Z4112,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u85 Z1123 85),(R Z5198 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1974 37),(R Z6022 u119 119),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2803,Z6928,Z2803,Z2803⟩⟩,⟨⟨Z648,(R Z4476 u36 36),Z648,Z648⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6301,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),Z7064,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z775,Z4910,Z775,Z775⟩,⟨Z1507,Z5594,Z1507,Z1507⟩,⟨(R u44 Z2442 44),Z6657,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3200,Z7338,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R Z7676 u119 119),(R u1 Z103 1)⟩,⟨(R u91 Z982 91),Z5084,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,Z5851,Z1654,Z1654⟩,⟨Z2685,(R Z6827 u119 119),Z2685,Z2685⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4212,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1141,(R Z5271 u36 36),Z1141,Z1141⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6056,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2864,Z6950,Z2864,Z2864⟩⟩,⟨⟨Z679,Z4552,Z679,Z679⟩,⟨(R u91 Z1381 91),Z5432,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,Z6345,Z2356,Z2356⟩,⟨Z3052,Z7086,Z3052,Z3052⟩⟩,⟨⟨Z804,(R Z4942 u36 36),Z804,Z804⟩,⟨Z1528,(R Z5671 u36 36),Z1528,Z1528⟩,⟨(R Z2484 u108 108),Z6706,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R Z3259 u119 119),Z7405,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3784,Z7833,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1030,Z5127,Z1030,Z1030⟩,⟨Z1814,(R Z5946 u119 119),Z1814,Z1814⟩,⟨(R u37 Z2703 37),Z6871,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z529 27),Z4288,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1206,Z5337,Z1206,Z1206⟩,⟨(R (R Z2168 u74 74) u98 98),Z6109,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u104 Z2902 104),Z6987,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z701,(R Z4612 u42 42),Z701,Z701⟩,⟨(R u27 Z1399 27),Z5493,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z6398,Z2382,Z2382⟩,⟨(R u121 Z3132 121),Z7122,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u72 Z821 72),(R Z4982 u42 42),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1544,Z5739,Z1544,Z1544⟩,⟨Z2574,Z6732,Z2574,Z2574⟩,⟨Z3276,Z7439,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z3876,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5163 u42 42),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z5976,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2778 u38 38) u182 182),Z6889,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨(R u44 Z583 44),Z4380,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u72 Z1239 72),Z5371,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2233 44),Z6156,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2938 121),Z7027,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,Z4688,Z733,Z733⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨Z2420,Z6482,Z2420,Z2420⟩,⟨Z3180,Z7166,Z3180,Z3180⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z5015 u36 36),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u27 Z1572 27),(R Z5761 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2630,Z6770,Z2630,Z2630⟩,⟨Z3297,Z7480,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,(R Z7562 u119 119),(R u65 Z31 65)⟩,⟨Z935,Z5065,Z935,Z935⟩,⟨Z1631,(R Z5798 u42 42),Z1631,Z1631⟩,⟨(R (R Z2672 u36 36) u180 180),Z6800,(R (R Z2672 u36 36) u180 180),(R (R Z2672 u36 36) u180 180)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4148,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u85 Z1127 85),Z5215,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1995 101),Z6029,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2811,Z6932,Z2811,Z2811⟩⟩,⟨⟨(R Z666 u69 69),Z4500,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1348,Z5405,Z1348,Z1348⟩,⟨(R u101 Z2320 101),Z6308,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),Z7068,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z781,Z4914,Z781,Z781⟩,⟨Z1511,Z5605,Z1511,Z1511⟩,⟨Z2451,Z6662,Z2451,Z2451⟩,⟨Z3204,Z7348,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7682,(R u65 Z117 65)⟩,⟨Z1002,Z5091,Z1002,Z1002⟩,⟨Z1658,Z5863,Z1658,Z1658⟩,⟨Z2689,Z6834,Z2689,Z2689⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4228,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1167,Z5294,Z1167,Z1167⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6068,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2872,(R Z6957 u119 119),Z2872,Z2872⟩⟩,⟨⟨(R u10 Z683 10),(R Z4564 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1385 91),Z5457,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,Z6354,Z2365,Z2365⟩,⟨Z3074,Z7092,Z3074,Z3074⟩⟩,⟨⟨(R u72 Z808 72),Z4947,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1532,(R Z5709 u36 36),Z1532,Z1532⟩,⟨(R u121 Z2519 121),Z6715,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R Z7409 u119 119),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3832,(R Z7848 u119 119),(R u72 Z179 72)⟩,⟨Z1038,Z5135,Z1038,Z1038⟩,⟨Z1854,Z5956,Z1854,Z1854⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6875,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z546 91),Z4304,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1214,Z5346,Z1214,Z1214⟩,⟨(R u44 Z2175 44),Z6114,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2915 57),Z6991,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z711,Z4636,Z711,Z711⟩,⟨(R u27 Z1403 27),Z5507,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z6457,Z2392,Z2392⟩,⟨(R u121 Z3142 121),(R Z7126 u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z830,(R Z4993 u42 42),Z830,Z830⟩,⟨Z1550,Z5746,Z1550,Z1550⟩,⟨Z2585,Z6737,Z2585,Z2585⟩,⟨Z3280,Z7443,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1106,Z5176,Z1106,Z1106⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5985,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2784,Z6896,Z2784,Z2784⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4416,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1245,(R Z5376 u36 36),Z1245,Z1245⟩,⟨(R (R u44 (R Z2246 u42 42) 44) u172 172),Z6166,(R (R u44 (R Z2246 u42 42) 44) u172 172),(R (R u44 (R Z2246 u42 42) 44) u172 172)⟩,⟨(R u121 Z2942 121),Z7031,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z754,Z4704,Z754,Z754⟩,⟨(R u85 Z1481 85),(R Z5546 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2427,Z6512,Z2427,Z2427⟩,⟨Z3184,(R Z7172 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z910,(R Z5021 u42 42),Z910,Z910⟩,⟨(R u91 Z1586 91),(R Z5767 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,Z6776,Z2644,Z2644⟩,⟨Z3302,(R Z7486 u119 119),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3510,Z7642,(R u65 Z62 65)⟩,⟨(R u91 Z964 91),Z5072,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,Z5819,Z1640,Z1640⟩,⟨Z2676,(R Z6804 u119 119),Z2676,Z2676⟩⟩,⟨⟨(R u72 Z390 72),Z4164,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u85 Z1131 85),(R Z5225 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6038,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R Z2827 u183 183),Z6940,(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨Z671,(R Z4520 u42 42),Z671,Z671⟩,⟨(R Z1356 u74 74),Z5412,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2332,Z6326,Z2332,Z2332⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7076,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z789,Z4926,Z789,Z789⟩,⟨Z1515,Z5636,Z1515,Z1515⟩,⟨Z2465,Z6690,Z2465,Z2465⟩,⟨Z3209,Z7385,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7723,(R u65 Z127 65)⟩,⟨Z1013,(R Z5106 u42 42),Z1013,Z1013⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨Z2693,Z6838,Z2693,Z2693⟩⟩,⟨⟨(R u10 Z460 10),Z4252,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u85 Z1177 85),(R Z5317 u36 36),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2102 121),Z6086,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2884 u40 40),Z6976,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z687,(R Z4580 u36 36),Z687,Z687⟩,⟨(R u91 Z1390 91),(R Z5472 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,Z6365,Z2371,Z2371⟩,⟨Z3100,Z7109,Z3100,Z3100⟩⟩,⟨⟨(R u72 Z812 72),(R Z4957 u42 42),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1536,(R Z5714 u36 36),Z1536,Z1536⟩,⟨Z2541,Z6720,Z2541,Z2541⟩,⟨Z3268,Z7428,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,⟨(R u85 Z1070 85),Z5141,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z5960,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2762,(R Z6879 u119 119),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z555 91),Z4324,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1225 u8 8) u152 152),Z5359,(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨Z2214,Z6124,Z2214,Z2214⟩,⟨(R u57 Z2929 57),Z7006,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4652,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1423 91),Z5519,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2403 u175 175),Z6470,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R u121 Z3150 121),Z7142,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5000,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2592 u98 98),Z6744,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3284,Z7458,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u135 135),Z4080,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1110,Z5187,Z1110,Z1110⟩,⟨(R u101 Z1940 101),Z6005,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2792,Z6900,Z2792,Z2792⟩⟩,⟨⟨Z618,(R Z4436 u42 42),Z618,Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5381 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),Z6237,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2947 57),Z7035,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z765,Z4724,Z765,Z765⟩,⟨Z1496,(R Z5552 u42 42),Z1496,Z1496⟩,⟨Z2432,(R Z6525 u119 119),Z2432,Z2432⟩,⟨Z3192,Z7298,Z3192,Z3192⟩⟩,⟨⟨Z921,(R Z5027 u42 42),Z921,Z921⟩,⟨(R u91 Z1596 91),(R Z5775 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,Z6781,Z2648,Z2648⟩,⟨Z3308,Z7509,Z3308,Z3308⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29630 ok29630)
