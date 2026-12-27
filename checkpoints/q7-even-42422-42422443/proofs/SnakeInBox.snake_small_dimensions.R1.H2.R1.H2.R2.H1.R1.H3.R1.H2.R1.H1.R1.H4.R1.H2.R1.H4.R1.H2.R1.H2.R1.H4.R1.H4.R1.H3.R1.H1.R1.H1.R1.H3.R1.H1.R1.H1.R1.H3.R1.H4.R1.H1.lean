import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s24111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264898035527627112476) (lf 57349) (lf 57349)) (node (lf 10625756967207516209176) (lf 107761535320076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 909391) (lf 9372081034554964132026)) (node (node (lf 7379454317793767399558) (lf 6862999537914772619308) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315267629) (lf 8781650056275731136526) (lf 7315267629) (lf 7315267629)) (lf 9224371956933029675162) (lf 3227913)) (node (node (lf 83418980840616371454885892) (lf 9298276029010826690656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515687) (lf 8707854079378573721626) (lf 1515687) (lf 1515687)) (lf 141302345474209) (lf 3260747)) (node (node (lf 51129237069837) (lf 107761266884616) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543153) (lf 8781650085962545086532) (lf 4362543153) (lf 4362543153)) (lf 13503584176538450182222) (lf 131951597060120))) (node (node (node (lf 1089541) (lf 1080966175619760156) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773784) (lf 129751768203276) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 22549364808) (lf 1139548161054703836)) (node (node (lf 918828891648401540) (lf 8412670155297269645356) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049777679) (lf 96766955749396) (lf 61026049777679) (lf 61026049777679)) (lf 123709890928797) (lf 3195157)) (node (node (lf 14429642899) (lf 8781280757807751200776) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 8781532972581023940640) (lf 12953526441) (lf 12953526441)) (lf 13134604257418382426180) (lf 3342685)) (node (node (lf 121506572230805) (lf 8781650052977196253192) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 130857722298476) (lf 565315) (lf 565315)) (lf 141303419363565) (lf 1134999474738790440))) (node (node (node (lf 13221666949) (lf 6641602572536254922782) (lf 13221666949) (lf 13221666949)) (node (lf 6912548903) (lf 9445426598155821203470) (lf 6912548903) (lf 6912548903)) (lf 117112149942421) (lf 2105473)) (node (node (lf 88520417992845) (lf 8264979113515059462196) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403384938639) (lf 8707854076080038838292) (lf 131403384938639) (lf 131403384938639)) (lf 69825364451359) (lf 3195173)) (node (node (lf 101715631349909) (lf 6493920521460625080328) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857181) (lf 129753110380576) (lf 3959857181) (lf 3959857181)) (lf 7315742819) (lf 3342701)) (node (node (lf 52229017165839) (lf 6493920523659648335884) (lf 52229017165839) (lf 52229017165839)) (lf 15503908999) (lf 8121131093) (lf 1135009370343440442))) (node (node (node (lf 1122313) (lf 7379472340983537303592) (lf 1122313) (lf 1122313)) (node (lf 101166882300070) (lf 8191237152325639897102) (lf 101166882300070) (lf 101166882300070)) (lf 1794139) (lf 141304358904033)) (node (node (lf 1812127763) (lf 1080989267377553466) (lf 1812127763) (lf 1812127763)) (node (lf 132503030800529) (lf 8191147086930162090010) (lf 132503030800529) (lf 132503030800529)) (lf 9371954918370892693662) (lf 3506487)) (node (node (lf 120409073885339) (lf 7231844327605877866504) (lf 120409073885339) (lf 120409073885339)) (node (lf 11658900736126092673052) (lf 120958090969136) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 1639370194860933164) (lf 3416479)) (node (node (lf 122606218076303) (lf 7231844329804901122060) (lf 122606218076303) (lf 122606218076303)) (lf 1695949) (lf 17181909236) (lf 6346382606463792283672)))) (node (node (node (node (lf 155655) (lf 6862963500321660567580) (lf 155655) (lf 155655)) (node (lf 88521357598865) (lf 120955675049996) (lf 88521357598865) (lf 88521357598865)) (lf 7449731087) (lf 8658067565)) (node (node (lf 221195) (lf 8412526040109193527340) (lf 221195) (lf 221195)) (node (lf 368653) (lf 6493947549655459119124) (lf 368653) (lf 368653)) (lf 68725718556701) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 1135043461646352504) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 129752707727386) (lf 1368215) (lf 1368215)) (lf 140752589668512) (lf 3211601)) (node (node (lf 51129505521685) (lf 122054918258696) (lf 51129505521685) (lf 51129505521685)) (node (lf 8657575969) (lf 122060555403356) (lf 8657575969) (lf 8657575969)) (lf 132507192090855) (lf 954848892573876252))) (node (node (node (lf 4630585349) (lf 9298023790048298139676) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 7231790287708884205582) (lf 1368227) (lf 1368227)) (lf 14295916691) (lf 70927023726655)) (node (node (lf 25840603750407) (lf 9371909854331165917228) (lf 25840603750407) (lf 25840603750407)) (node (lf 12819243183) (lf 8117450179329202356244) (lf 12819243183) (lf 12819243183)) (lf 139103053717661) (lf 3375385)) (node (node (lf 1253401) (lf 5903597689503081414664) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1310752) (lf 16711622809) (lf 16711622809)) (lf 134156258156770) (lf 3318163)) (node (node (lf 121506840682637) (lf 140746616209416) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953868501719538221060) (lf 8707863122861712195676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 132507124990128) (lf 1026915282704957484))) (node (node (node (lf 2617319431) (lf 8264916051025648255006) (lf 2617319431) (lf 2617319431)) (node (lf 11745419427) (lf 8117288046444081840142) (lf 11745419427) (lf 11745419427)) (lf 134704470204565) (lf 70927023808609)) (node (node (lf 97317584773263) (lf 1080969475765305396) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416622121) (lf 8781650059574266019860) (lf 35737416622121) (lf 35737416622121)) (lf 105785658228184424664121374) (lf 3359023)) (node (node (lf 720660063086346376) (lf 81372987424776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389091357) (lf 107763951239216) (lf 8389091357) (lf 8389091357)) (lf 16040960235) (lf 3309935)) (node (node (lf 86441664369572614550798358) (lf 81373255860236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 126458200129670) (lf 16712114389) (lf 1008916277358231624))) (node (node (node (lf 9740205152082650513412) (lf 1080962877890134056) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745468579) (lf 120955809267726) (lf 11745468579) (lf 11745468579)) (lf 6376087579) (lf 9482770506747171700928)) (node (node (lf 14161191059) (lf 9150593972437638709312) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 107762474844186) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332690051105) (lf 3326269)) (node (node (lf 981886983952629915) (lf 87970057289736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 8781650074967428808752) (lf 8523341871) (lf 8523341871)) (lf 132507057823917) (lf 3539327)) (node (node (lf 8191075032088930599054) (lf 87970325725196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1925327) (lf 8523849851) (lf 6641602569237720039448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297933718055750565916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 130851279847436) (lf 88521223381137) (lf 88521223381137)) (lf 16040845519) (lf 139105067180253)) (node (node (lf 1206988891270258698) (lf 7084387488397454164012) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686285) (lf 84672327663636) (lf 11879686285) (lf 11879686285)) (lf 12839492372788973043740) (lf 3162383)) (node (node (lf 7822230220957885309060) (lf 5460866824533992112136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543145) (lf 8117360113933724549152) (lf 4362543145) (lf 4362543145)) (lf 15369789603) (lf 3342673)) (node (node (lf 1946329101) (lf 140746616209416) (lf 1946329101) (lf 1946329101)) (node (lf 141300197744801) (lf 140752253354076) (lf 141300197744801) (lf 141300197744801)) (lf 131407411994799) (lf 756691608480841758))) (node (node (node (lf 172037) (lf 8412724189696705167388) (lf 172037) (lf 172037)) (node (lf 6778363945) (lf 81373390077966) (lf 6778363945) (lf 6778363945)) (lf 981902380739747986) (lf 141304358887647)) (node (node (lf 96217938927759) (lf 1080989266438029356) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 9445615752638705991700) (lf 131403519221927) (lf 131403519221927)) (lf 9298167940976811278492) (lf 3195163)) (node (node (lf 10330320810210796666888) (lf 8117206978352254140424) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819325083) (lf 120957017227296) (lf 12819325083) (lf 12819325083)) (lf 134156258156740) (lf 3539297)) (node (node (lf 990879889489084556) (lf 5903597691702104670220) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 130856648556636) (lf 125908377215173) (lf 125908377215173)) (lf 2056437) (lf 131953073455150))) (node (node (node (lf 10134560903) (lf 9297933719155262193694) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 7231916388498450808846) (lf 1384489) (lf 1384489)) (lf 1098995421161226388) (lf 70926889590849)) (node (node (lf 97317584773257) (lf 1080989266974900276) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369129474381414440) (lf 9445804903823055896596) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 140202833862815) (lf 3211569)) (node (node (lf 828750302635262088) (lf 7231817306008113594376) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362444829) (lf 8781532981377116962864) (lf 4362444829) (lf 4362444829)) (lf 16040943843) (lf 3506547)) (node (node (lf 122606352326811) (lf 7231817308207136849932) (lf 122606352326811) (lf 122606352326811)) (lf 13490495625) (lf 16980549813) (lf 1026943870007279712))) (node (node (node (lf 110511187370119) (lf 1080969474959999016) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772115117) (lf 130851414065166) (lf 15772115117) (lf 15772115117)) (lf 14832853203) (lf 9482761497348356702400)) (node (node (lf 945840594210685075) (lf 1135039060378615872) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12349513876) (lf 8781532969282489057306) (lf 12349513876) (lf 12349513876)) (lf 8657838173) (lf 3195205)) (node (node (lf 18143888236565) (lf 7231916385199915925512) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 129755526299716) (lf 17114341567) (lf 17114341567)) (lf 9298240007368016167116) (lf 16107307075)) (node (node (lf 8191210140077751713934) (lf 7231916387398939181068) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15906480325) (lf 16980599019) (lf 1080987066072563736)))) (node (node (node (node (lf 1204359) (lf 8412526031313100505116) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 8781641047976964751372) (lf 106113677861009) (lf 106113677861009)) (lf 184724396556360) (lf 139104664527069)) (node (node (lf 112710479126669) (lf 8265006130714777223212) (lf 112710479126669) (lf 112710479126669)) (node (lf 129754184654988) (lf 87970862596116) (lf 129754184654988) (lf 129754184654988)) (lf 123709890977949) (lf 3293455)) (node (node (lf 10671562903) (lf 8117197971152999383048) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 107762877497376) (lf 12953526453) (lf 12953526453)) (lf 1876069) (lf 3195229)) (node (node (lf 88521223397525) (lf 8781641045777941495816) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 140752387571806) (lf 869299194036617376) (lf 869299194036617376)) (lf 8855513644349823500462) (lf 131951999713310))) (node (node (node (lf 10000343173) (lf 9298167905236374257692) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923201055637508) (lf 7231817309306648477710) (lf 10773348923201055637508) (lf 10773348923201055637508)) (lf 51132995510293) (lf 1153061709118554334)) (node (node (lf 927837190414786694) (lf 1144046258291195948) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040452263) (lf 129752305074196) (lf 16040452263) (lf 16040452263)) (lf 53332690034719) (lf 3178785)) (node (node (lf 10330428900450345582600) (lf 8781289765007005958152) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362559533) (lf 122056528871456) (lf 4362559533) (lf 4362559533)) (lf 16040911015) (lf 3195245)) (node (node (lf 18144022454287) (lf 8190993956846249820172) (lf 18144022454287) (lf 18144022454287)) (node (lf 1026932878649892996) (lf 129757271130206) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2056403) (lf 131953476108340))) (node (node (node (lf 11208351879) (lf 1080987066475216926) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 96766553096206) (lf 3825541129) (lf 3825541129)) (lf 14967038163) (lf 141304359002353)) (node (node (lf 792721505079378056) (lf 1080969476167958586) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318390276241) (lf 87971265249306) (lf 97318390276241) (lf 97318390276241)) (lf 9371954918371161194702) (lf 3359031)) (node (node (lf 85232590957989897477251082) (lf 84671522357256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8389042221) (lf 129754184122416) (lf 8389042221) (lf 8389042221)) (lf 2056427) (lf 3449251)) (node (node (lf 122606352326799) (lf 84671790792716) (lf 122606352326799) (lf 122606352326799)) (lf 876623) (lf 9298276040562678857908) (lf 1135032460087623780))) (node (node (node (lf 6198790635083801870468) (lf 1080987067146305576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128655344124066) (lf 8707854072781503954958) (lf 128655344124066) (lf 128655344124066)) (lf 16846151899) (lf 3514795)) (node (node (lf 46732801155093) (lf 1080989269927690336) (lf 46732801155093) (lf 46732801155093)) (node (lf 16376045716) (lf 129752707727386) (lf 16376045716) (lf 16376045716)) (lf 12987084341976450695200) (lf 3342661)) (node (node (lf 15944730714125) (lf 96766150443016) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 120959433146436) (lf 12819226783) (lf 12819226783)) (lf 9298226494919463764140) (lf 131952938606636)) (node (node (lf 35736342732825) (lf 8707655913298387664908) (lf 35736342732825) (lf 35736342732825)) (lf 15906480269) (lf 17114816731) (lf 8412426952121298173980))))) (node (node (node (node (node (lf 155653) (lf 1080956280014962716) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 8707745985290935238668) (lf 88521357631641) (lf 88521357631641)) (lf 647183) (lf 2072701)) (node (node (lf 7379454317793767399556) (lf 7084360466799689891884) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288702989) (lf 9445732842930482954254) (lf 3288702989) (lf 3288702989)) (lf 1810525) (lf 3326217)) (node (node (lf 83418980840616371656237060) (lf 9372063005305799114848) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515671) (lf 122056126218266) (lf 1515671) (lf 1515671)) (lf 140752589668572) (lf 3293515)) (node (node (lf 6241361947) (lf 8781532959386884407304) (lf 6241361947) (lf 6241361947)) (node (lf 4362543137) (lf 130855037943876) (lf 4362543137) (lf 4362543137)) (lf 13503516619794991923246) (lf 711654512695427100))) (node (node (node (lf 872488965) (lf 9297996768450533867548) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 140746884644876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 5839167571) (lf 1153060609204256988)) (node (node (lf 918828892453732493) (lf 1080980470344876076) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11142328850567662002214) (lf 8707655917696434176020) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 123709890863261) (lf 3227925)) (node (node (lf 10671546503) (lf 9445363544462503018504) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9445615759235775758368) (lf 12953526425) (lf 12953526425)) (lf 130307497681093) (lf 3162463)) (node (node (lf 121506572230797) (lf 9445732839631948070920) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 140753327095916) (lf 1613893) (lf 1613893)) (lf 132507192107185) (lf 810742500590780460))) (node (node (node (lf 882786900221427845) (lf 7084324430306089467934) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11342766243) (lf 6493974567954688507918) (lf 11342766243) (lf 11342766243)) (lf 134705007206597) (lf 70927023841401)) (node (node (lf 97316511015053) (lf 1080966177230372916) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458745999) (lf 8781641052375011262484) (lf 131404458745999) (lf 131404458745999)) (lf 69825364418591) (lf 3227941)) (node (node (lf 101715094446217) (lf 7231790284410349322248) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389091381) (lf 130852622024736) (lf 8389091381) (lf 8389091381)) (lf 8255283307) (lf 3162479)) (node (node (lf 52228882915343) (lf 81373255860236) (lf 52228882915343) (lf 52228882915343)) (lf 126458200178888) (lf 8389566549) (lf 1008911879311720512))) (node (node (node (lf 40134926082057) (lf 8264916056523206393896) (lf 40134926082057) (lf 40134926082057)) (node (lf 96768366002312) (lf 107761669537806) (lf 96768366002312) (lf 96768366002312)) (lf 6376104027) (lf 141304358904001)) (node (node (lf 10109185061857406386195) (lf 1135039059975962682) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 132504104607889) (lf 96767358402586) (lf 132504104607889) (lf 132504104607889)) (lf 1843297) (lf 3522871)) (node (node (lf 102815008776339) (lf 87970057289736) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592287) (lf 8781641067768174051376) (lf 4362592287) (lf 4362592287)) (lf 1639378441399517228) (lf 3359103)) (node (node (lf 122606218043535) (lf 87970325725196) (lf 122606218043535) (lf 122606218043535)) (lf 1794253) (lf 140754200461496) (lf 8264843990133075312664)))) (node (node (node (node (lf 286727) (lf 7084324429206577840156) (lf 286727) (lf 286727)) (node (lf 106113677910169) (lf 122055186694156) (lf 106113677910169) (lf 106113677910169)) (lf 1827023) (lf 8658067549)) (node (node (lf 1155085) (lf 1080962878158569516) (lf 1155085) (lf 1155085)) (node (lf 892973) (lf 7231817312605183361044) (lf 892973) (lf 892973)) (lf 12839492374438441861204) (lf 3260685)) (node (node (lf 7822230220957885309074) (lf 1144050660901109880) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104465954029718) (lf 8781713113267584204826) (lf 104465954029718) (lf 104465954029718)) (lf 140752589652128) (lf 3244369)) (node (node (lf 2214830093) (lf 1114120) (lf 2214830093) (lf 2214830093)) (node (lf 70922862469153) (lf 1802332) (lf 70922862469153) (lf 70922862469153)) (lf 140203907735783) (lf 1026906486611935260))) (node (node (node (lf 1409392645) (lf 1080973872201269276) (lf 1409392645) (lf 1409392645)) (node (lf 1859747) (lf 81373390077966) (lf 1859747) (lf 1859747)) (lf 14698602707) (lf 14093889002893577404478)) (node (node (lf 9961593097067773902854) (lf 1080987067414741036) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702671) (lf 8191237155624174780436) (lf 11879702671) (lf 11879702671)) (lf 9298167940976811344076) (lf 3490073)) (node (node (lf 18143619751945) (lf 6493893499862860808200) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 129753110380576) (lf 1531963) (lf 1531963)) (lf 129757741859012) (lf 3342687)) (node (node (lf 121506572181645) (lf 8781713103371979554824) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940559313576148996) (lf 8781650099156684619868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140753663541424) (lf 131952939237420))) (node (node (node (lf 1543626759) (lf 8412490003615593103390) (lf 1543626759) (lf 1543626759)) (node (lf 15503515811) (lf 87970459942926) (lf 15503515811) (lf 15503515811)) (lf 1098999269653364932) (lf 70927023808577)) (node (node (lf 88520417976457) (lf 9298023803242437673012) (lf 88520417976457) (lf 88520417976457)) (node (lf 11215908654132681343016) (lf 129752305074196) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 105785658228184424395685918) (lf 3506479)) (node (node (lf 828750302635278484) (lf 8707529810309797806088) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362510381) (lf 8117450194722365145136) (lf 4362510381) (lf 4362510381)) (lf 15906726115) (lf 3342703)) (node (node (lf 88521357615255) (lf 8781316788803793485836) (lf 88521357615255) (lf 88521357615255)) (lf 126458200178822) (lf 16712114357) (lf 131954818285640))) (node (node (node (lf 9740205152083657170950) (lf 8264979106917989695528) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12550791341) (lf 122055320911886) (lf 12550791341) (lf 12550791341)) (lf 6107586587) (lf 9482770506747171569856)) (node (node (lf 10403111059) (lf 9298167925027583557696) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827363070096) (lf 8117450182627737239578) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8657838175) (lf 3350935)) (node (node (lf 981886983818403986) (lf 8707583853505326350344) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 120959433146436) (lf 8523341855) (lf 8523341855)) (lf 139104396091565) (lf 3277185)) (node (node (lf 8191210140627843104918) (lf 8707583855704349605900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1925339) (lf 8523833451) (lf 7084324427007554584600)))) (node (node (node (node (lf 1106053) (lf 6862999529118679597084) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 140746884644876) (lf 106113677893785) (lf 106113677893785)) (lf 14966972559) (lf 141304224719085)) (node (node (lf 9887652997285959254020) (lf 1080966176693501996) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906250925) (lf 8707556838504631844884) (lf 15906250925) (lf 15906250925)) (lf 12839492374438441811996) (lf 3211535)) (node (node (lf 1677910035) (lf 5682227753418909384712) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 96767761055776) (lf 4362543129) (lf 4362543129)) (lf 15772475619) (lf 3490133)) (node (node (lf 51129237020685) (lf 8191345235418162102280) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197695665) (lf 1818718) (lf 141300197695665) (lf 141300197695665)) (lf 140203773452463) (lf 774706006990356510))) (node (node (node (lf 4630683653) (lf 8486511165991677591580) (lf 4630683653) (lf 4630683653)) (node (lf 6778429481) (lf 8707529813608332689422) (lf 6778429481) (lf 6778429481)) (lf 1744981) (lf 141304358887615)) (node (node (lf 113810124972175) (lf 9150611975841031946284) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458762415) (lf 120956211920916) (lf 131404458762415) (lf 131404458762415)) (lf 9298154428528259072156) (lf 3277083)) (node (node (lf 10330428900450345598996) (lf 8190993954647226564616) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16845856923) (lf 8707854082677108604960) (lf 16845856923) (lf 16845856923)) (lf 1892455) (lf 3391845)) (node (node (lf 990878240020267148) (lf 6493893502061884063756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 140752253354076) (lf 125908377182341) (lf 125908377182341)) (lf 2007267) (lf 837768496401563700))) (node (node (node (lf 11208302727) (lf 9371720695450234617886) (lf 11208302727) (lf 11208302727)) (node (lf 2751782921) (lf 96766553096206) (lf 2751782921) (lf 2751782921)) (lf 1098999269653250196) (lf 70926889394241)) (node (node (lf 720655664502898824) (lf 1135039059573309492) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 97318524493969) (lf 7231844337501482516506) (lf 97318524493969) (lf 97318524493969)) (lf 122610245099679) (lf 3260721)) (node (node (lf 1269787) (lf 84671522357256) (lf 1269787) (lf 1269787)) (node (lf 8389140525) (lf 120958090969136) (lf 8389140525) (lf 8389140525)) (lf 16846282987) (lf 3539315)) (node (node (lf 88521357582479) (lf 84671790792716) (lf 88521357582479) (lf 88521357582479)) (lf 13490487432) (lf 16443547861) (lf 131956428898400))) (node (node (node (lf 110510650499205) (lf 7822320299542938452008) (lf 110510650499205) (lf 110510650499205)) (node (lf 128654538801314) (lf 140747018862606) (lf 128654538801314) (lf 128654538801314)) (lf 16846135515) (lf 3162371)) (node (node (lf 1220629) (lf 1144046259633373248) (lf 1220629) (lf 1220629)) (node (lf 16376070325) (lf 9445615755937240875034) (lf 16376070325) (lf 16376070325)) (lf 6510321697) (lf 3227973)) (node (node (lf 18143888236557) (lf 96766150443016) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 130855037943876) (lf 12819325103) (lf 12819325103)) (lf 9298240007368016167084) (lf 774706001822973982)) (node (node (lf 1318945) (lf 96766418878476) (lf 1318945) (lf 1318945)) (lf 13758931085) (lf 16980599003) (lf 6641539521041959993372)))) (node (node (node (node (lf 1335431) (lf 1080962877084827676) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 122055186694156) (lf 123708011454609) (lf 123708011454609)) (lf 184724396556360) (lf 1153060609606975724)) (node (node (lf 112711552966797) (lf 1080969475228434476) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 8781370836397368541204) (lf 1433647) (lf 1433647)) (lf 139103053766869) (lf 3326223)) (node (node (lf 10268893319) (lf 8190984947447971807240) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 8117450185926272122912) (lf 12416622761) (lf 12416622761)) (lf 59930162520133) (lf 3244381)) (node (node (lf 88521223397517) (lf 9445723832432693313544) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231119008) (lf 1933420) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 9372026984762365821102) (lf 1134993977180651550))) (node (node (node (lf 13221568645) (lf 1080989265364287516) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370584068) (lf 84671925010446) (lf 10773348927599370584068) (lf 10773348927599370584068)) (lf 12544308438262509879316) (lf 1153061709118423230)) (node (node (lf 927837191354318991) (lf 1080980470479093806) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819226767) (lf 130851816718356) (lf 12819226767) (lf 12819226767)) (lf 69825498701911) (lf 3211553)) (node (node (lf 88520954929301) (lf 9445372551661757775880) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362559517) (lf 8707863089876363362336) (lf 4362559517) (lf 4362559517)) (lf 130857387704486) (lf 3244397)) (node (node (lf 52229017165851) (lf 78074720927756) (lf 52229017165851) (lf 52229017165851)) (node (lf 1026937276696404100) (lf 130856782774366) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1859795) (lf 1135006071808557108))) (node (node (node (lf 1171591) (lf 1080989265498505246) (lf 1171591) (lf 1171591)) (node (lf 97318121824393) (lf 8707655914397899292686) (lf 97318121824393) (lf 97318121824393)) (lf 122609976631447) (lf 141304359002337)) (node (node (lf 792721505079361672) (lf 9298023806540972556346) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833321) (lf 8707583863400931000346) (lf 132503030833321) (lf 132503030833321)) (lf 8265145767599913156766) (lf 3408183)) (node (node (lf 85232590957988797898440714) (lf 8707556831907562078216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389042205) (lf 130853695766576) (lf 8389042205) (lf 8389042205)) (lf 1941613) (lf 3506553)) (node (node (lf 122608365609119) (lf 8707556834106585333772) (lf 122608365609119) (lf 122608365609119)) (lf 647179) (lf 1693423836756607032) (lf 136355549151352))) (node (node (node (lf 7379382255801213173892) (lf 9298167911833444024360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 8781641049076476379150) (lf 1417261) (lf 1417261)) (lf 14967070875) (lf 3383707)) (node (node (lf 83417800140907063963435012) (lf 1117024664016584800) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466967) (lf 130852219371546) (lf 466967) (lf 466967)) (lf 141302345490653) (lf 3162443)) (node (node (lf 1946378261) (lf 8781442887394336833544) (lf 1946378261) (lf 1946378261)) (node (lf 17114325167) (lf 8707854102468317904964) (lf 17114325167) (lf 17114325167)) (lf 9298240007367613317292) (lf 131956428505099)) (node (node (lf 10625756950164884652056) (lf 8781442889593360089100) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1062970472097415308) (lf 17114816699) (lf 1080950782456741916))))) (node (node (node (node (node (lf 286725) (lf 9297915703657241051164) (lf 286725) (lf 286725)) (node (lf 88521357631633) (lf 8781532961585907662860) (lf 88521357631633) (lf 88521357631633)) (lf 7449862223) (lf 8389615725)) (node (node (lf 106507) (lf 7822230229749414133804) (lf 106507) (lf 106507)) (node (lf 7315267629) (lf 129751902421006) (lf 7315267629) (lf 7315267629)) (lf 68725718605909) (lf 3178765)) (node (node (lf 117110136316053) (lf 9372081019704308629600) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 8707863086577828479002) (lf 1564839) (lf 1564839)) (lf 123709958095008) (lf 3342667)) (node (node (lf 18143888187405) (lf 9445615746041636225032) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 140750642741316) (lf 4362477601) (lf 4362477601)) (lf 13503584176538449985582) (lf 774704907478728732))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 5903624714399380570126) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14430150867) (lf 2089087)) (node (node (lf 918828892453707908) (lf 8265105209906579554348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11142328850567594819598) (lf 8781442893991406600212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 139103322218653) (lf 3277077)) (node (node (lf 14429708439) (lf 5460875831733246869512) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 120957017227296) (lf 12416524441) (lf 12416524441)) (lf 134706081079493) (lf 3211615)) (node (node (lf 88521223348365) (lf 129751499767816) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 140753461313646) (lf 55531042054213) (lf 55531042054213)) (lf 141303419363505) (lf 864785696119324716))) (node (node (node (lf 1105927) (lf 7822194193255813709854) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 7231844330904412749838) (lf 11745435815) (lf 11745435815)) (lf 121510330671253) (lf 70927023841377)) (node (node (lf 88520417992841) (lf 9297996781644673400884) (lf 88520417992841) (lf 88520417992841)) (node (lf 8781505959783715618958) (lf 122055723565076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 105785658228184424664186958) (lf 3309861)) (node (node (lf 101715631349897) (lf 81372987424776) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959791645) (lf 140748226822176) (lf 3959791645) (lf 3959791645)) (lf 7449960547) (lf 3211631)) (node (node (lf 52228882882575) (lf 8117234002149041668108) (lf 52228882882575) (lf 52228882882575)) (lf 117661570236550) (lf 16980582645) (lf 131954281414720))) (node (node (node (lf 9740061028098481635332) (lf 1080958479843557416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 8781532962685419290638) (lf 101166412513416) (lf 101166412513416)) (lf 6241869851) (lf 141304224686273)) (node (node (lf 10134659219) (lf 9371846814931498893376) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320616) (lf 8707655920994969059354) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 6510338141) (lf 3359035)) (node (node (lf 120409073901723) (lf 8117288043145546956808) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523358271) (lf 122057602613296) (lf 8523358271) (lf 8523358271)) (lf 1639378441399468076) (lf 3383707)) (node (node (lf 122608365592719) (lf 8117288045344570212364) (lf 122608365592719) (lf 122608365592719)) (lf 1925325) (lf 16712106168) (lf 6346391613663047041048)))) (node (node (node (node (lf 548871) (lf 7379472334386467536924) (lf 548871) (lf 548871)) (node (lf 106113677910161) (lf 1146892) (lf 106113677910161) (lf 106113677910161)) (lf 1958095) (lf 8389501021)) (node (node (lf 1206980094170578948) (lf 9297969755648862617644) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7315234829) (lf 8117261028144852451348) (lf 7315234829) (lf 7315234829)) (lf 12839366271999406669852) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 1144052859924365436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 7231916398394055458848) (lf 1515577) (lf 1515577)) (lf 6913040483) (lf 3260753)) (node (node (lf 51129505521677) (lf 129751499767816) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691323553) (lf 129757136912476) (lf 106115691323553) (lf 106115691323553)) (lf 132507192058031) (lf 131951865495580))) (node (node (node (lf 106501) (lf 9371846795140289593372) (lf 106501) (lf 106501)) (node (lf 6778331171) (lf 8117234003248553295886) (lf 6778331171) (lf 6778331171)) (lf 14430134419) (lf 14093889002893577273406)) (node (node (lf 9961593105863866925062) (lf 9298167914032467279916) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040468655) (lf 107762072190996) (lf 16040468655) (lf 16040468655)) (lf 8265136760400524181660) (lf 3522841)) (node (node (lf 31338296188949) (lf 7231763262812585050120) (lf 31338296188949) (lf 31338296188949)) (node (lf 4228341787) (lf 130852622024736) (lf 4228341787) (lf 4228341787)) (lf 134155788370116) (lf 3375457)) (node (node (lf 720662262378037388) (lf 9445795890026731372552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910645915652) (lf 9445732885811436437596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140753663525040) (lf 1135001673762045996))) (node (node (node (lf 2617368583) (lf 1080958479172468766) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 8707583856803861233678) (lf 15503581351) (lf 15503581351)) (lf 990909030104334484) (lf 70927023611969)) (node (node (lf 97316510998665) (lf 1080987067951611956) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369121227842879528) (lf 130851816718356) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 123710025195735) (lf 3522863)) (node (node (lf 828746454143238280) (lf 8781316786604770230280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362510365) (lf 8191237171017337569328) (lf 4362510365) (lf 4362510365)) (lf 16846266603) (lf 3482023)) (node (node (lf 88521357615247) (lf 5903651734897633214476) (lf 88521357615247) (lf 88521357615247)) (lf 1646665) (lf 16980549861) (lf 131955623592020))) (node (node (node (lf 9740205152083657170948) (lf 1080966176425066536) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15772016813) (lf 1163278) (lf 15772016813) (lf 15772016813)) (lf 8255135771) (lf 9482770506746634698944)) (node (node (lf 14161207443) (lf 9371954901322555981888) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8191237158922709663770) (lf 1482805) (lf 1482805)) (lf 6510338081) (lf 3547567)) (node (node (lf 981886983952621714) (lf 8781370829800298774536) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575611) (lf 122058944790596) (lf 12953575611) (lf 12953575611)) (lf 132507057627309) (lf 3309953)) (node (node (lf 8191210140627843104910) (lf 8781370831999322030092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 128657491869900) (lf 8523833435) (lf 8412490000317058220056)))) (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 8191345237617185357836) (lf 106113677893777) (lf 106113677893777)) (lf 16040714383) (lf 141304224719069)) (node (node (lf 95117487743109) (lf 9297996777246626889772) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 7231844334202947633172) (lf 15906218125) (lf 15906218125)) (lf 123709890978005) (lf 3244303)) (node (node (lf 2080579607) (lf 5903588682303826657288) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 8707655924293503942688) (lf 3825541145) (lf 3825541145)) (lf 15504007331) (lf 3490135)) (node (node (lf 6241361941) (lf 120955406614536) (lf 6241361941) (lf 6241361941)) (node (lf 141300197695649) (lf 129757271130206) (lf 141300197695649) (lf 141300197695649)) (lf 9372026984762366017742) (lf 1008893187614048286))) (node (node (node (lf 565253) (lf 1080987066340999196) (lf 565253) (lf 565253)) (node (lf 10773132750418941853700) (lf 8781316789903305113614) (lf 10773132750418941853700) (lf 10773132750418941853700)) (lf 51132995625029) (lf 141304358756543)) (node (node (lf 783713206245908614) (lf 9298185928430976794668) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221903) (lf 122055723565076) (lf 131403519221903) (lf 131403519221903)) (lf 9298167940976408625308) (lf 3326235)) (node (node (lf 10330428896601853558792) (lf 78074452492296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451705688218) (lf 8781641058972081029152) (lf 137451705688218) (lf 137451705688218)) (lf 196819494387750) (lf 3457383)) (node (node (lf 990879889489035404) (lf 7231763265011608305676) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026937276964864197) (lf 8781713149551467921500) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2007251) (lf 864790094165835828))) (node (node (node (lf 1122439) (lf 8265006123018195828766) (lf 1122439) (lf 1122439)) (node (lf 3825606697) (lf 8117360104038119899150) (lf 3825606697) (lf 3825606697)) (lf 1761367) (lf 14167680482238421270592)) (node (node (lf 792713258540826760) (lf 1144046258828066868) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 87971265249306) (lf 106114751783057) (lf 106114751783057)) (lf 140202699612319) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 8117261021547782684680) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8389140509) (lf 122057602613296) (lf 8389140509) (lf 8389140509)) (lf 1958123) (lf 3252619)) (node (node (lf 122606352326807) (lf 8117261023746805940236) (lf 122606352326807) (lf 122606352326807)) (lf 647235) (lf 16443547829) (lf 131956697333860))) (node (node (node (lf 92919001325701) (lf 1080973873006575656) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124076) (lf 8191345238716696985614) (lf 128655344124076) (lf 128655344124076)) (lf 14832853147) (lf 3195139)) (node (node (lf 46730922074131) (lf 8412724213885960978504) (lf 46730922074131) (lf 46730922074131)) (node (lf 134152768102548) (lf 122056126218266) (lf 134152768102548) (lf 134152768102548)) (lf 70925010313249) (lf 3260741)) (node (node (lf 2214830107) (lf 8117360100739585015816) (lf 2214830107) (lf 2214830107)) (node (lf 12819325087) (lf 140750642741316) (lf 12819325087) (lf 12819325087)) (lf 8855504637150434525356) (lf 131952670171176)) (node (node (lf 53328528793625) (lf 8191147079233580695564) (lf 53328528793625) (lf 53328528793625)) (lf 15906611405) (lf 16980598971) (lf 6862900449926877265948)))) (node (node (node (node (lf 1335443) (lf 9297969746852769595420) (lf 1335443) (lf 1335443)) (node (lf 7084274890716363292816) (lf 8781650055176219508748) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 22549217352) (lf 1153060609606975708)) (node (node (lf 774704907479523460) (lf 9298023798844391161900) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61027123601455) (lf 96766955749396) (lf 61027123601455) (lf 61027123601455)) (lf 121510733455517) (lf 3391763)) (node (node (lf 14429659287) (lf 76974940848136) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 8191237162221244547104) (lf 12416622745) (lf 12416622745)) (lf 64328745918533) (lf 3277149)) (node (node (lf 121506840682651) (lf 122054918258696) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027620231053472) (lf 1949806) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 9372026984762097385646) (lf 1008898685172187176))) (node (node (node (lf 10000375941) (lf 9298185919634883772444) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599370633220) (lf 8117261024846317568014) (lf 10773348927599370633220) (lf 10773348927599370633220)) (lf 121510330785989) (lf 1153061708313116862)) (node (node (lf 927837191354310790) (lf 1080987067548958766) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040583343) (lf 8191345242015231868948) (lf 16040583343) (lf 16040583343)) (lf 53332690001951) (lf 3277089)) (node (node (lf 88520954929289) (lf 5682263782215928414216) (lf 88520954929289) (lf 88520954929289)) (node (lf 8389140539) (lf 8781650066171335786528) (lf 8389140539) (lf 8389140539)) (lf 1925227) (lf 3260781)) (node (node (lf 18144022421519) (lf 8781289767206029213708) (lf 18144022421519) (lf 18144022421519)) (node (lf 1026937276964839556) (lf 140752387571806) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 137455329886418) (lf 1144013271063314484))) (node (node (node (lf 1237127) (lf 1144046257351671838) (lf 1237127) (lf 1237127)) (node (lf 101716705222793) (lf 8781442890692871716878) (lf 101716705222793) (lf 101716705222793)) (lf 14967038103) (lf 141304359002305)) (node (node (lf 1204243) (lf 1080987068354265146) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 7231916395095520575514) (lf 106114751733905) (lf 106114751733905)) (lf 9371954918371161194654) (lf 3424567)) (node (node (lf 102815008792731) (lf 8781343808202534502408) (lf 102815008792731) (lf 102815008792731)) (node (lf 8388976669) (lf 140749300564016) (lf 8388976669) (lf 8388976669)) (lf 68726792478821) (lf 3187075)) (node (node (lf 87421577519247) (lf 8781343810401557757964) (lf 87421577519247) (lf 87421577519247)) (lf 876635) (lf 206716307144760) (lf 138554572406908))) (node (node (node (lf 7379454313395251101828) (lf 1080989266169593896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 401453) (lf 122055320911886) (lf 401453) (lf 401453)) (lf 14698569883) (lf 3178761)) (node (node (lf 83418980732527781374738436) (lf 1135039062526099552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1396149973103722518) (lf 8191345245313766752282) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123710025212065) (lf 3195211)) (node (node (lf 51129237069845) (lf 107761266884616) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 8781641078763290329156) (lf 17114325151) (lf 17114325151)) (lf 1957999) (lf 131956428505155)) (node (node (lf 10625756967207516225564) (lf 107761535320076) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1695823) (lf 16846250171) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 90119) (lf 6641602571436743295004) (lf 90119) (lf 90119)) (node (lf 106113677910173) (lf 9445615748240659480588) (lf 106113677910173) (lf 106113677910173)) (lf 6375989263) (lf 70926889492573)) (node (node (lf 122891) (lf 8264952087519248678956) (lf 122891) (lf 122891)) (node (lf 59926672416781) (lf 140747018862606) (lf 59926672416781) (lf 59926672416781)) (lf 68725987057749) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 1135039062794535012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 8781650062872800903194) (lf 1564823) (lf 1564823)) (lf 1153045214564941984) (lf 3178833)) (node (node (lf 2214830101) (lf 120955406614536) (lf 2214830101) (lf 2214830101)) (node (lf 8657575985) (lf 9445804930211334963268) (lf 8657575985) (lf 8657575985)) (lf 13503584176538181550126) (lf 864776900026302492))) (node (node (node (lf 73733) (lf 1080969474154692636) (lf 73733) (lf 73733)) (node (lf 1335331) (lf 6493920524759159963662) (lf 1335331) (lf 1335331)) (lf 14698586323) (lf 70927023726687)) (node (node (lf 1171471) (lf 1080981569856520236) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 107762072190996) (lf 11879702695) (lf 11879702695)) (lf 139103053717709) (lf 3326229)) (node (node (lf 14429642887) (lf 5682236760618164142088) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 122056528871456) (lf 16711622825) (lf 16711622825)) (lf 1099008066820260036) (lf 3277151)) (node (node (lf 121506840682645) (lf 130851011411976) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910847266882) (lf 122060555403356) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 141303419347121) (lf 954857688666898476))) (node (node (node (lf 1006706695) (lf 7895981169550786134046) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 87970459942926) (lf 15503532199) (lf 15503532199)) (lf 134705007206549) (lf 70927023841345)) (node (node (lf 97316511015049) (lf 8265006135112823734324) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450033) (lf 8707863083279293595668) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 3326245)) (node (node (lf 6789122479188201341064) (lf 8191020976244990836744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389091373) (lf 8781713116566119088160) (lf 8389091373) (lf 8389091373)) (lf 8255299691) (lf 3285391)) (node (node (lf 52231030431759) (lf 8191020978444014092300) (lf 52231030431759) (lf 52231030431759)) (lf 126457663258758) (lf 16712114405) (lf 1135012668878323776))) (node (node (node (lf 9740205143286557491204) (lf 8264952085320225423400) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882300040) (lf 9445615749340171108366) (lf 101166882300040) (lf 101166882300040)) (lf 8255168603) (lf 9482770506747171700960)) (node (node (lf 10403094675) (lf 1080987068756918336) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 8781442897289941483546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 70925010329693) (lf 3309885)) (node (node (lf 981871590655615122) (lf 8191075019440519381000) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228243487) (lf 8707863098672456384560) (lf 4228243487) (lf 4228243487)) (lf 139104396091627) (lf 3441023)) (node (node (lf 7010483411371519295630) (lf 8191075021639542636556) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1794255) (lf 17181909176) (lf 1080956279746527256)))) (node (node (node (node (lf 286739) (lf 1080958479038251036) (lf 286739) (lf 286739)) (node (lf 123705863954577) (lf 129751768203276) (lf 123705863954577) (lf 123705863954577)) (lf 1695887) (lf 141304224768237)) (node (node (lf 1206988890263601156) (lf 9371756731943835041836) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7315234829) (lf 8191048004439824875540) (lf 7315234829) (lf 7315234829)) (lf 12839492374438441861148) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 5239505895649074839560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 96767761055776) (lf 3825639449) (lf 3825639449)) (lf 15504023779) (lf 3293521)) (node (node (lf 6241394717) (lf 130851011411976) (lf 6241394717) (lf 6241394717)) (node (lf 141300197744817) (lf 130856648556636) (lf 141300197744817) (lf 141300197744817)) (lf 140203907735727) (lf 1134992877669023772))) (node (node (node (lf 4630618117) (lf 1080980469271134236) (lf 4630618117) (lf 4630618117)) (node (lf 3557138473) (lf 8191020979543525720078) (lf 3557138473) (lf 3557138473)) (lf 14698569875) (lf 115457138711704186097745982)) (node (node (lf 9961593105864873598986) (lf 9371954890327439704108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524477583) (lf 8781532965983954173972) (lf 97318524477583) (lf 97318524477583)) (lf 9298167940976811344028) (lf 3162395)) (node (node (lf 31338296188937) (lf 78074452492296) (lf 31338296188937) (lf 31338296188937)) (node (lf 1414197357364863002) (lf 8191345248612301635616) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1099008066820260036) (lf 3514795)) (node (node (lf 990879889489084564) (lf 9445804897225986129928) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747322053) (lf 129757136912476) (lf 117111747322053) (lf 117111747322053)) (lf 1666398940121808978) (lf 1144008873016803372))) (node (node (node (lf 9597689991) (lf 9150359766565317345310) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 8781370833098833657870) (lf 15503515783) (lf 15503515783)) (lf 1098999269653364884) (lf 70926889590881)) (node (node (lf 97317584773261) (lf 9298167918430513791028) (lf 97317584773261) (lf 97317584773261)) (node (lf 1369129474381430828) (lf 8781713109969049321492) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 123710025162911) (lf 3178801)) (node (node (lf 828750302635278472) (lf 6493947543058389352456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389140533) (lf 107763951239216) (lf 8389140533) (lf 8389140533)) (lf 1941739) (lf 3424627)) (node (node (lf 105014166282395) (lf 6493947545257412608012) (lf 105014166282395) (lf 105014166282395)) (lf 4899512329) (lf 16980549845) (lf 131955757809750))) (node (node (node (lf 92919001325703) (lf 8265006128515753967656) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550774947) (lf 129751902421006) (lf 12550774947) (lf 12550774947)) (lf 14967087323) (lf 9482770504547611443392)) (node (node (lf 14161240211) (lf 1117024661869101120) (lf 14161240211) (lf 14161240211)) (node (lf 434197) (lf 107762474844186) (lf 434197) (lf 434197)) (lf 70925010329633) (lf 3178821)) (node (node (lf 1286173) (lf 9445453616455050592264) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1605700) (lf 12953575583) (lf 12953575583)) (lf 139104127590573) (lf 16107307019)) (node (node (lf 8191210140627843072142) (lf 9445453618654073847820) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14832738501) (lf 17114833147) (lf 1080958478769815576)))) (node (node (node (node (lf 1335429) (lf 8264952078723155656732) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 120955675049996) (lf 123705863938193) (lf 123705863938193)) (lf 6510207049) (lf 141304224653533)) (node (node (lf 95118293082253) (lf 7822284272944942678060) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 87970862596116) (lf 130304007577741) (lf 130304007577741)) (lf 139103322218715) (lf 3260687)) (node (node (lf 10268893331) (lf 76974940848136) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 8781442900588476366880) (lf 8120639513) (lf 8120639513)) (lf 1053968771944571042) (lf 3178845)) (node (node (lf 6241361933) (lf 8707854069482969071624) (lf 6241361933) (lf 6241361933)) (node (lf 141300197630113) (lf 130856782774366) (lf 141300197630113) (lf 141300197630113)) (lf 9372026984762366017710) (lf 1026907586123563038))) (node (node (node (lf 9463472261) (lf 9150593952646429409308) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927599370633250) (lf 6493947546356924235790) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 64327672045637) (lf 140203773386943)) (node (node (lf 927828394321764486) (lf 1135039059036438572) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11745419407) (lf 1212436) (lf 11745419407) (lf 11745419407)) (lf 1826911) (lf 3490079)) (node (node (lf 10330428900450345598984) (lf 8707502788712033533960) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362559541) (lf 9445723845626832846880) (lf 4362559541) (lf 4362559541)) (lf 16040911075) (lf 3178861)) (node (node (lf 1302559) (lf 78074720927756) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 9445804943405474496604) (lf 954875284611965060) (lf 954875284611965060)) (lf 2056419) (lf 1008905282241953844))) (node (node (node (lf 10134610055) (lf 1080969474288910366) (lf 10134610055) (lf 10134610055)) (node (lf 3288670217) (lf 8191147080333092323342) (lf 3288670217) (lf 3288670217)) (lf 188022797295638) (lf 14167680481138641207360)) (node (node (lf 792721505079378060) (lf 8265006138411358617658) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132503030849681) (lf 8117288053041151606810) (lf 132503030849681) (lf 132503030849681)) (lf 140202699579551) (lf 3326257)) (node (node (lf 85232590831888008332066826) (lf 8191047997842755108872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3557138461) (lf 1441840) (lf 3557138461) (lf 3557138461)) (lf 1925347) (lf 3408249)) (node (node (lf 105014166282383) (lf 8191048000041778364428) (lf 105014166282383) (lf 105014166282383)) (lf 745551) (lf 16443416757) (lf 1117018061578109028))) (node (node (node (lf 110512261243017) (lf 1080980470076440616) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344107682) (lf 120955809267726) (lf 128655344107682) (lf 128655344107682)) (lf 14967070931) (lf 3252619)) (node (node (lf 29139004497941) (lf 1080987070233313366) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152768102548) (lf 1261594) (lf 134152768102548) (lf 134152768102548)) (lf 8657838113) (lf 3293509)) (node (node (lf 51129505521691) (lf 8191147077034557440008) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325179) (lf 8191345268403510935620) (lf 17114325179) (lf 17114325179)) (lf 9298240007368015970476) (lf 131952938418187)) (node (node (lf 53330676293663) (lf 96766418878476) (lf 53330676293663) (lf 53330676293663)) (lf 14832738445) (lf 17114816747) (lf 8264852999531353325596)))) (node (node (node (node (lf 89070240841860) (lf 7084387479601361141788) (lf 89070240841860) (lf 89070240841860)) (node (lf 8264866511433774596240) (lf 9445732841830971326476) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 22549364814) (lf 1153060609606910172)) (node (node (lf 918820095555379332) (lf 9371810775139363586092) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 61026184060943) (lf 8191147083631627206676) (lf 61026184060943) (lf 61026184060943)) (lf 139103053766813) (lf 3178773)) (node (node (lf 10671546515) (lf 8707493781512778776584) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 107762877497376) (lf 16711622837) (lf 16711622837)) (lf 7315693637) (lf 3293533)) (node (node (lf 86322065875085) (lf 8707863076682223829000) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 2097280) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 9372022478413690945710) (lf 131952670801960))) (node (node (node (lf 13221601413) (lf 1144046257217454108) (lf 13221601413) (lf 13221601413)) (node (lf 3154452519) (lf 84671925010446) (lf 3154452519) (lf 3154452519)) (lf 121510330785941) (lf 1148555359906676926)) (node (node (lf 79724190736521) (lf 7084387492795500675124) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040452239) (lf 120956211920916) (lf 16040452239) (lf 16040452239)) (lf 69825498701855) (lf 3326241)) (node (node (lf 88520954912905) (lf 5903624711100845686792) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857197) (lf 9445732852826087604256) (lf 3959857197) (lf 3959857197)) (lf 7449976939) (lf 3309933)) (node (node (lf 34636831121423) (lf 5682263784414951669772) (lf 34636831121423) (lf 34636831121423)) (node (lf 15503909065) (lf 8781713150650979549278) (lf 15503909065) (lf 15503909065)) (lf 8121131109) (lf 864793392700719162))) (node (node (node (lf 1368199) (lf 6641602578033813061672) (lf 1368199) (lf 1368199)) (node (lf 828759099802173576) (lf 107761669537806) (lf 828759099802173576) (lf 828759099802173576)) (lf 122060220809366) (lf 141304358969537)) (node (node (lf 1812111379) (lf 9298167921729048674362) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 96767358402586) (lf 132504104607913) (lf 132504104607913)) (lf 9371954918371161129118) (lf 3473719)) (node (node (lf 120407194837147) (lf 9445426594857286320136) (lf 120407194837147) (lf 120407194837147)) (node (lf 11658900736126495326236) (lf 8191345257408394657840) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 1639378441399517284) (lf 3219847)) (node (node (lf 105014032031887) (lf 6493974566855176880140) (lf 105014032031887) (lf 105014032031887)) (lf 12175328519692063621130) (lf 141303956283577) (lf 139654084034686))) (node (node (node (lf 7379454317793297612932) (lf 1135039058768003112) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702989) (lf 8707863079980758712334) (lf 3288702989) (lf 3288702989)) (lf 16846119067) (lf 3211529)) (node (node (lf 83418980840616371656237074) (lf 1144046261780856928) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564857) (lf 120956614574106) (lf 1564857) (lf 1564857)) (lf 141302345490593) (lf 3244363)) (node (node (lf 1946378253) (lf 8191237149027105013768) (lf 1946378253) (lf 1946378253)) (node (lf 1581121) (lf 122058944790596) (lf 1581121) (lf 1581121)) (lf 69826438324271) (lf 774702708455473176)) (node (node (lf 10625756967207516225560) (lf 8191237151226128269324) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 778319) (lf 16846119099) (lf 6346436651858344083484))))))
set_option maxRecDepth 524288 in
private def p24111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23a416c3cf04ae10843e5c2d10ed331ec387465387b23232317c08d0d0a1a1c3ae875f0d5e19fc0ab800900d10a9615283ef0ca62e2a152c6530f960ffc20183d9054a13dc3178b6c8e7f0324359c2b5017118be359862f00b6297a359cc9d16d518be1f08b19192a2dc40ec80b7017a0324062829b169218bc4be42a5854a2dd2329c2a509e22e7a317c2870046023c34687290e7e1b542b18653059d18160118068882f1d1c359432d8b36169414c42a59902100427183e307c20a9426c863116e632041f183e109c60a9426c863109b631e41f7832d19020f8c1f084e3054a13643188401077f13cc5c742a596de0fbc15284f317150a965b783ef190231e43e5840108060f6c1ec83d709c60a9419683bf191218345d043bf87de0f846498bb5166a016c05b80bd051e0324062829b16c626640118c91011d0cb63e58401080618bc64981d916690a961f7840309c60f8c1f0863109be18bc196817f05490cb61968a4903c22b5a196c1d903a228f2152c3d707b60f841f184e30c62137c0db8c4b02a60fbc1ff84170802100c1ec862f077e0a3c2b180910c0a1a3434287290eba1b543578159065a0a92317c40307b60f646458b2b03b229ba152c63107de022c32083e507c20efc1478563067a0a943178a4916220afc366c5a50b3518be1f781d914ed0efe59981d914f10a961f283e1059e0b4414d823f0b3e0a941df86cd0dda1da431788e5105a081c0d84c7998f20fbc64ec3f713f931e6640840309c60f8c1f08c9d07e631e452f863109be07645b58c9f89e62c6264ec401080626dc50484e307c60f8427989e31422076464dc63109bd326601d807e992f01541e883c6992b29a41f78a5e992729941f78a7a99231a3439486d5191f095c1664c8987c60f84647863109be06dc6448a4714de074451d818118960a342b14c4b8e6e1cfc3ae87290d5e1a346254c8983b207845958ad503020a346444c8f87c22cb45388ba100b6076405b80c50192263c5ad8023050e3236642808e9917183414781971913158c5e880908e3f319438f4c8787220e541854c8597a2158a641cb8909e62c9a640c3ff172531fe1ff8401172d31de338858f0cd520ae15f80b88f970ffc20b840108060fc41fc83f518fe31dc6408a6117022ddc4ff805b0b4213cc3e58b1d057e2f240e6820515da06044154c8198fe31dc1f884170806138c1f283e307c231e42d086310f96137c2cd80b114bd31fe1fa83f116d631f62788b7498ef0fc41ff8c7716d931ee39486d498ef0fc41f283e118ee31e42d08631077e165263cc40116e531de1fa83f10802100c27183e307c2136c26c863116fa299427981d9164131d6388872108360f5c2464c45805e3112639c015179b0fe40524243979a0c2c1e383c90486102c00f842d08bd31c602083ef088a0eda5fcc3f517f131be042802b030a0232636c07d00f60c940a54c6b83a6075c1854c6989e61082633c02b01262f442b04c658e521cfa270c3f30149137627083e709b9318e090845e8db30ddc36c4c618bea186a348c6910eba19f262fc30305fe07c2382c70507bd3176378870898b700bc62cc08f18af106c62ac68f0dd61c42340c7550d01314e3af87388ec71d943b14c5188d2070c0ab4c4f81be055a626cc43011d312e046800302ad1bc63af86f09893055c623cbd50d09311604683a918871a3c37586f898831c8c3ae87068dcb1d943724147860e051a61fc5b90c3930f61bd8598987706544ea4c398bde18e23adc17d15a504d60f6813485eb0c642e882f48cf3173430e41ed8cf21d6a0f3c37d03cd07a60f4830703d930de0fd8c358d0e30ce3af86ba8e9b174430e47358e9a1cd2618c5cb063e178a617c6a902651b662fd863a8cf719ec36c82fc97bb04cc17e8bdd0d511aae2ea82f68cf319e43554c2d8bf616f2615c1a704491a963a386a498531094228462388ea059a30fc6230b62187a613c11d184b109422f4c238b8e3042298c5cd0c4216dc294452b8b9e188228ac24b0a2a14ea1cfc5b10b72113a0a8c52b0b6614c20a4c151060605221cec39f05fe0e72485c6170ce212ac193c327121317242f248ef91de2424323890a9843074460fc0e702cd30760d4803f013d306e0d28c19807a027a1c7c393071e0c2a60bc73b0de71d543794c1587ee00f40d5809e978f00fc5e345e7807e0fcc0504453864e179a226c44d0b6a114a609c5b10b72112a133c11d029d098e131830104cd304619385e486530ca42f34c0f86521792606c24d1817143c29d4c098b8e1782603c02d04fe023c602c2cd18071a1c3af86d0980302dc05c807d00f604941bc8325179919de04786890cee1bcc1d54bff8d162ff63a3871c97f70e8428f803507552fe62a783ec97ef15241f64bf5845616f25f9c2950ae92fc601a83a1075608ec37b86c58e521b125f7c4770b792fb614f80ac97d7153c5f4c2950aed2f9e23d83ec979f00b45e7808f810a023a056c08701592f9615580b897c701f403d8be1864a09825efc6c10ebe19fa5eec7650db12f6e3428bd98eba1a425ebc13d06152f563ae86ae97a71ac43af869297a31cfc394868c979f08e4361c6890eaa1b0a5e6c24706152f2e1bb85fb06692f2620a80bc978f0fcc1dc4077864a04745e1814d0816015403b83c6978b091c29d4bc3823a117a5e0c05d0795) (q (ReplayFast.packedGroup 6 0x4fc291825b0a7601da6c5c4390751362618d85d705ed361e0db837f04453616338866f0bde18fa39ac0b9040a02f22fdc3770bf618fa36dc7350db5360e14d82cc9b0302dc02b830a9a8710246a143df882e0f7a6bfc46309192f5e0a28bd69afb14b42bc4d7b8d1e0232054c085053609d4139832b044e02a4342808c81532f5433980a902a901de03b83c89af30dcc19a4d7782c211f423f8bf504ed35061f885250af2173c1de42a9872e13fc17482eb0552097409e81d51a8135d62e7861c9ae70f341e34d4b8066352a6b8c3d100aa01ea6b7c0df02fa055a6b6c5ff13a935ae08f8123003d35a65ec80aa9acf105c34b80aa9acb037c0ab4d6388a212ca6b0c6070ac9357e06782911a06005c04e4d5d803201ea681c2911a052f9e2088be69ab70edc6acc5d30a511d3e1f5874e9aaf181c2b14d55984e0f126a9cd190755354618e82f29a9f033c6a24d4d9a1e01e26a5c561182e34b26a4c6a70e81351e148809c9a8b0a442f346eb8c5a1bac3b34d43808e2fb26a0c39701a2088a69fc199183d34f6207805b053602f269dc46502b134e622085bc9a6f064c01580929a6b01041de4d338ac60f742474c0183323002698c01704e534be23d874e9a5b10e41d64d2b8c6219b2694c13d04b9349e01d805507a201f2692c69d0ecd348e23280df02b533be011808c95af04fc56b4ccb87de010422283bc996b011c0554141850e239209dc13b02820c2a64dc40d0789324606482b5082a02ea633c047015931461f482729893103c02d882a988b103c02d80bc9803039c084490b811e0004056476d83861d0c3b5c0090155161629f829f0b09097612d825d06151d96207805b016d1d861f78d208ebf0fd4485475d809e30023acc08518891d4e0428c6680ef109403b47518056312233bc3a10ced1d3e2088c9a8e8f104465a4743811231421d4c3a107510eb61d083ac874f0e841d343ab87420eaa0aac08902a9056e044815a82b302240ac41578112055a057c087015d02ae04380aa811b02140464091810a0242049c08501251cbe0cc8cee8dfb105466546ed88223242356c6ed0d591bae3ac86fc8d3b1d6434e46e98dd61ba2363c6eb0d8d1ad637586b48d4f1bac353469b8dd61a6a370c75f0dc100463af80108d831d7c36047158e5e1c52389c72f0e25038e3b080e28e671d8439946c98eca1b22394c7290ed91b9e39486e68e471d1c3b546dd8eba1b72339c75d0ce51c0e3ae87428e031d7439145af8ea616ba37fc7510b5d1bf63a785ae87bf1c041ef46fb8dfe0f7a370c6fd07bd1b7e38183de8dbb1bec1ef42fd8dc20bf236dc6df05f91a7636e82fc8ceb1b6c17e40e38d3a038a008c675002119ce33980109a4300ec1dc4c63885a318a160c4150581347e0648d1d80b6103c5f247278e8e1c9a624c08502f2037c62480929a370074137816a9a331bc433f4d17881a0fb267dc47319f5073e12e825b039e072c18547498e521d2268ac6270b091ace20a86b28cef00bc146851f0ced344e2fa82769a1f01446874d11819e0fdc0d48291014534260658d089a1f014c1854a3d819e0fdc51e4d0d8c0614642b24c1d87de033c60e4d0b982e1582684c3f70352341e01b809e8d071bac3414d0587de3072041c19d0c45020604080130105186e2e6861a9a07155415682729a030f5c67fc60d091d0b0602c82c1017133f618d810683bb07741854cfb88e216f267ccbcb199532de17781008dc70bf437686e2996319b4658866e8d631d7c3584c338aae32da38ccc330e3133de33f86878ebe1a1a67ac299116d0f5601983d707aa10e424883a90e3b1c743a386f499e710e45154cf199e228540c189d699e305fc0cb8afc99df073463c45f98bf218ea676c60d0ac533ae14c87aa8c5f008c3174ce984da0fb25e4c04f15af00e403c439986de0e640f746d58e520a6c36a82ce93ab0dd419a49cd939a062c0ba818f13a9279615f8bc8939b27940cb8183139927964f2817f15ad1cf61ec83d70c1a1cf2673c4f5091d0e66181839899cb0e141674ce38ab216f2670c55504e91b5e37586d699bf10942de473d8e7a158a66ec03d033e039c0874cc1857e155466046b78e5e1ada66dccd10b7931b608c8c6c99b3123466bcca10e1133560d7809e9623078458847398e721d7c384475587de324a350c3ef0ea901b63af86a080d701b4000806a8eab1d542554551888610f42a84cd3864209823aac443087a154a351c7550d4533462ab83ec999f15642ab85bc8d5f1abc3ae86b8999b013c05f80b899970afc64a4cc985a21da46344cc78402331638886bf8dd61afa2a9c3ed0aa3154c2a885bc99870e140fe4cc184f2006c05e4cbf859e07f414d81b7017932f628f85609977037c07d4cb98252042265bc22b04f1326e27f8c9a996b18dc26f46218b6616dc3104cb38c62166a658c5c50c4132be2378c92989f066c627809e89cf139c2474c4f87c6059a1edc3db07ae313a656c13f00f532ae1bf82ce9953006c5da4ca788661242347c6eb0d1d1af63a386bc994b0cac651c555053209d2650c75f0e31327612b8068992b15542cd473d8e7a2ff42474c938aaa0fb2648c46f0c6213ec26f4c89809e02fc05b4c81831e123a63cc0e70c45312e02780c5016d2ed62aa82789623039c53cc47b02cd29261fb80c1147b06a404f48e58046) (ReplayFast.packedGroup 6 0x2a8c06f8bb89da327d447089c097732b945518b6711c2296a3fec22107ce2f04643412788ea11cc74d839708e211bc1f58c6308be049c67d822b04ee007c04a82988feb1994110847508e63a6c1ca8ecf0bca3b323f9c7fd0fe60d0c3fa490795962ee454280df11c305ec3a148d1920e23841a188d08e8737345e987429d9f30cc67d4ecd8b261634333466584420fac1f386150cba19942ca8ecb8a6e33ea764c29904ed3b1e5378b9515721d4457c4ec588e611d41f183e7057e32446608d6d19462ed400b8a489983088474d8cc09d8714fc20086dc9ad3011c6b486849d8310842b083cd0a320eea366c6310d993afe0db84cb88aa132a75ec76b02ad3aee0c0846502ad3ae60c98e0f1d6f2ffc2464eb58e121bc46c544b58d121a1c37987090752106c21984e3095f12bc1f184b49c0b05c47024eb38246046403d4eb1805e399a2f1c0370bc53abe31384c8990b32140494ead80760f443ae4d8d97ae3632691cd2302020d0c2484d6f88ca35ba755c41518953aa638e84909d4f1ba439046b58d6a1c82752c3a91d471c742464ea198aa107a6c6c0d11b19383e015819301191a7e62e83a887b700bc04640fd825605c406f80fd0d3e2f645ea83da8bc70fe4707457b8c7a18e417f85b10bc515ce2b983e50af51cc6126853a8d5b1ab43984249803e09241854137822a07d409b45f18be217cc1f6462b86d218aa74fc2c303ae02ea063ce9f018e03244b14e9f961e03144b94e9d87de0fb2193cc23064e0eea2e2c66f0cda17146084e9b86da0cd22edc05b081e02e20f6c5c1026607b42ed4e9982ba275274bc3d90e16107274ac403083a394c0564e938a9215da273c46309cd3a4606780a29d1f11bc20883ec9d1b00b4146808e9d1710741ec85609d13100420e4e8789ca1062648c2ab0aaa105439f8c9107da006c0e68e859ada2ed2741c62711fd3a060c68e491c9d39fe1be863e9cfb13c420c4e7b8a7a180c2bb4e798d0232e2708ce11183d39de0ce8e7588ea12b2739c03d035602926eec0251bb939c62248d389cdf11ec736c19f183d39ae7348c551c9d39a60118e67831a0232732ce4b0835398e0d48dd29cc311d40b5467d9ad219f2610c1991841397e20981d9016d397630b850109620fac2b84e5b8956152e2a6854b088610f42de4e59872e0baa72bcc650ac139566b487069ca71a6c3884e518e0e2f6465a4e4f89e6106a726c6c70e81392e34187108ceb0044071c0e30ce9392662a808c9c8f008c2b08bd197a2023a722cc55011d390e23286e09c8300ac0474e3f97b21b3a71ec5110a1e007c1e483c70816318a71dc4fb096138e62058c269c6f102c1e34e358de20ea2719c5490b3538c62ea82f29b6715546d94e2f87561bdc37c86c50d0608e400580689c5b1464715c6030af138a62fa833497bf2f7c11c4e2787f23642712c0c305220aac05080b907ca006c1394e238a1e16f22acc4790ab1388623c84771c0d1b7e63286de9c3f00d428f83ac997300a41d48cb900cd387629c859e997310cc65c4e1b898e11541e24553881a154a70cc29f015d1d762078055078e1d741e24dfd806e37f25f6c40917d9385e1fb81a3013d384e70980fc9c2b12c425685cf0be216f2709c00900cd077e06f81de9a33011c0198ddd1a32362a708c37502d5362e0198d8a9c1f0334706c2970141382e0e084e91bd1382623f847d1c0f148c29285bc9aff35fc6f2869b0e4115662ac83ec87b7011c1ed4e05804a011c6ee867f0cfa1ac45ec83da98db31b403d4e03837232d2700c291014937fe01f83f31bfb033414880a09bf7147c6fa4df987a231c26fbc3f50ae92f3e28c8bce9beb14fc2b04ded809e37b26f9c5cd0a5137c62378bf885ef0c7417b4def83c607941854d7f89d235fa6f6c0c717c937ae0d080e702d5116e22d843081bb03740ab41df837611a40ab40598a2a0f2a02bc05700b20c2a0eec1df03b91c4e2078bf88dff1c4c37f4dc19b820fb2357c6af03f537a66f281fb0d7a1a5a6f3c05f061537962038de487b706e41ed80aa9bcb07040554de381562f6c0464de18a922f9a6efc04700cd370e6e1808c9bbb04ac0334ddb86e60b126eac3f91ba9376601b80cb013d375e07b81569bab0a540524dd387f2033c14b80a29ba3310c6964dcf84fe023a28bc22b0a2d1d460e18750854f0a9c1394dcd880e070c0574dcb820e175c08442438bea275203bc24300ed37260ec84131895371e062804f105710544154dc58a0212c239fc4150e7d370e62183aa9b8315342a585bc9b5f0fd46d74dbf820e04242eb82f29b7b15dc1f6860308c212426ddc0df02f21d0a6dcc5a70c2e15da6dbc68f0e09044608882349b6b33ec2de854d07d936ce15f82789b630fc41f64daf8aea15e430b85aa9b5b14ec2dd845e9b5711fc199816a9b530a4c2ba4da78a92345a088c2ed0217044400a810a9b4b11cc23a83349b4709fc12b8da191ca33dc3024d9f8a9e0a4c1394d9d839a02f26cdc47d0b7936661fa85710c33186467d83ec9b2f073469f4d6582f235926cac19308721d626c9c3f9006e032c6c8c2950141363e34380929ae300ec6b84d8d84ba01e231bc3f504b7185c2b842438b4610342a480d100aa0fc401d83d11ae20edc03e83c5028a04f461382430c6e0acc2cd407781a201541f8803b07a235c469083b700fa))) (q (ReplayFast.packedGroup 6 0x11c4039813f027a03c401d8145015211cc24d84430c6619ac74d80730b1e3b3a319c6330cbe343c00f476d98ba106a3b1c3cf0052019a332c02f011d171e20180ac824f0ae415e830a815302a460780728247185c09340a988ea11bc1f583e307ce18542e484af02de06a40918a0d051202a22c7c2b9057a2f5a054c0910d0a02a457b444784ee0ab414c40a997261764536407387ce0f8c1f5847508e601cc0d4812308e211bc5e080a9058e163c3328287088e328c19a8845060e035422f8055078a0a641e88273044e1d8a223c44700e611d423982bd066a163c0548665050e0b1c5e083e707c60fac0d4812305321db2223c07308ea11cc15e8335053605bc2c780a90cca0a1c048868d18f60b1c5e084470352127c24e83eb07c60a6413b8017077a171c6558c768ccb163c05482c71782111c1f383e307d611d42398073034e06a4091849f093a1f9414d82bd066a1fcc14c828904ee005c1de85d50b8e31dc1bf82150cca1e9c3bf87a301f22a4a3f9c07307ce0f8c1f5847508e606a409187e501520b1c5e0858f057a0cd414c82890edb1db413b47e58b1e02a41638bc107ce0f8c1f5847508e601cc0d4812308e211bc6518335108a0c1c06a845f00aa0f1414c828907a209cc3b6c2270ed9163e03981a91419056e383841e81532f0422383e707c60fac23a8073034e06a4091849f093a11bc23080a902b6172c2c78397055a16943368bcb04ea2ed413d8227002e0ef43b68a0f11a21ef628f8a008edb069c23a846f08c23b1c3b1c16f01221a3436281a9034e11d4237846111c200b428f823b05de2ada2eccbd517b2101c3b6458f94a627cc1448b55153a1d4456f430f8d0e1c2420e415b81522f04223847508e601cc0d381a9093e12742ec8c910ee6328c63b839505e102a6237847507ce0f8c1f5847300e6069c0d48123093e111c2e38c9117821dcc651829b139e31dc10a8ecd0ec6175428c849d02de11840f986410152056c2c7830e82b700ac04686870e121a145ea8bd90d1a31946b98a3714ae296c14780df1aca056c1ff85650686107c25f87bc8ee72f2c74d866a815311d423783eb144e2a7c54489c10b8e17540e18aa305320a343f9802d0fca1dcc3fa8113015132461cb85a50ce12f062238073093e12740f986410b42049c2ea85c70ce20854103830f8f721e043e687990fb60c3c07c811503d9213e2d08e92908b3a6474d82228feb210442788450fca0c5c07c81ec8ec7081c74c8c771945111e1f383e307d611d403981a90246111c767865f0ec609dc13d849f034e06a40b787f49213095c4a447f588de11d414d87f5024e242428c847108e6381c5318699079a0f3c49a80551921242609389091782101c28c829b08e211cc23a80910d0a2f64056804519220f3434c8e0715dd32461f38ecb078d2f0623a846f1605242614d87f3121200ac093829b0fe6242428c80930d1a1a143628bd90536100c056800b14430bbc11d490988de2b123f9cdcd0e861a4c0018d8e8ec701cc2238ecf055a0fac0d4865f1d911a660178dc28ccb11bc34c465f845633ea223c47508e601cc24f8bcb066a3a6c33582ff0bc9048e15f87351922006c1398bb519f2168414c407388e611d41f38073057e3b146608617024e35b44e48ece812b14dc1e5407380e611d423780950cbe048c1ba826f03e335ac0f841238cbe025403981230c2a111c257412388ea11bc76b81f10246047c7678269003d111e03980950cbe126c332847508de0f9c2e484468ccb11d423783e3041a0e441cb809f03e2048c08f801f04d20a6476789c9024d197e039847508de0fac1f38d6d04ee09d411582bd03e2049467d8615095e1724332409588ea01cc1f58017012a35b413b4095802e01cc23a8095055a3a122c6c51f1441025604a876300e611bc23a80170fe607c409283e30b1a397414c4095921201cc2378475002e1fcc0f8812507ce02541128d6d0cba197c3328bb48ec701cc2378475002e1fcc0f8812507ce1d8c4e4c6150ba612ba484c07308de11d400b87f303e204941f3858d121218543b147f593b21fd406f89c8921311bc23a8c5f095e242433347f386f20dd45da458d802e01cc23a846f07ce35b45da82bd0b1a2f040f847638fe633ea396c7630e593b5e1bc8ece9dab100c05747f38a6e2f02332cecd1781111e33586710c66162c0f88125178101ce33284af00e6111c2eb87f29da3100c20e4bb998ba10723f9c22108ea11cc74d846f17261fcc57b469f883a00cc34f47f38fe605ec55b47f38fe6070c5364907920e2c22093c3eb07c616842b840738cca088423a84731d360e5c1c88395043e0f8c09385a11d260a5476782b900e5273e4e789b31382037c76848e195de298c5008b7f0ea22ab23fac9c913b226ec4708a1a80e7168406a82f307d60f8c2b884af07ce098402a807307623262039c0550a5a143c18583c7079601cc09081071851049e332822107220e541f583e70fea049c331859f05722ee42574cb781be32da5b3c0270ffb011c034469996ce1ff46e686930d321ac463d8dbb059e2a8a3feca5b0ffa28ca5b3cb67158e1ff63fe82ce9da705fc0484d73880602b420e80451ae52ee61f58bb90a2e33ea5dcc3e702a20ec4185805d078d1ff636886871c81049e11087f5043e0fac1f385990572049c3fe4ae595ca) (q (ReplayFast.packedGroup 6 0x12b26e8c02f1ba2383a694c4f1083d1d661d0875889c300fc2704c79834231e212ec3d11a4101ee75a8e4e80a7014c03d8d2900f9014e029805117ae09740404cad807232b2772c29f180d3b8e6f38c551d0931862e88c609dc3102c1f64edf82ce0f9c05b4edd99ee01aa743c3ff1d0d37de2a78df6913b0ffc44e4edb808e3792715c463091d35462e88d5083bf05c40ef4cb9833e039c65c4e13891e14f47154c7581861aca353c4f3079e00a421c812b031231d434186a71c253b660cf8b108bc317242f04c2188f630823b1c48d07fe2ff43b14ed781920bea767c54f04e52236203888c9d9b00ec1e883b69d97009c6554e518806394472747f587ee1fd26b6c1651ad93b2612b8caa9bd3362c099489d89da106a2cec4031c9d0c8e0e08de88417082c19145978b3a0fa42cb431989ca3b0c38b889c85ef04740a541058bae041417b42f386321744179437b86f618f26b4c4031ad233ba361c6c3047531462328c51188e0242763c1c115e93ace28c86988d3b012c026869c98db0dbc1cd4c4f989e291c0dd8a6a989f070c0dc8b268df71bcc37d409f839a066c627809f00320f8405b414386f201ec03e8eb318da050c122830a9d8b068c0f44eb7849a0b1274cc63503b6137a229c32908a60202395c69b0e553a160c6809086230b3418882ce94070a0c5014e7d84fa339273ac1a30149399614181970121373e0168dce9c7f095c13f82d08a43038408a8156888f111c2904c19833e306271bc27d120d38966a1829f1c350d1620383449c3738fc1664de789e6107a6e6c31d05e1202e095880a9b8710940864d8f857e16a25e0c05b0e1e2f043a483dd0b0135ee15a80c30bb535ce66b848e93830a444e04d53809606f4055467d8cfa019a69fc0470046107438487070e161a1c5ec868119de02ac033816f036e04a41104d3181ce34fc23e86231b96112c0844cf9803614541e34cc180aa0f1a111c1b70252138c1114cab8806011c20e8e4b00d132461fb81a31a0d072e07581cb02cd31de18d82f098af063c6614c518302055a5ffcbff0121303e7508e0e9783103c38787070e921c0426484c5036e115405e83cb053614cc2c34ae5817a083c05c4aa389ca2a7e1ff841e951310041ff8b80950b00ec1dd4a5b8c1a14fc6424a578802362c62e8e7c8a6b09042868534837f06fc65a4a37882a016c29b83c693f3100420f49cf8ece18b24e0c0c3055627040508013002e314405c49c185560f841f28d311c49241e1c282d091c311940bb815691a3063c274889d88c633fa44ac7390ac1224601483cf07512236231870117b213a46f281c1008a386a2b3c3f507d6159c2594883850e023a440c2870ca52116092845e902f123c6bd8720886311ec22c80ef0861202e12b806a9013030417dc1d90ec904e675b8090826304e417d81308b97008c3f2405d80ba379a18fc5cb063e0bca403c3f3076d1fd60d18e7489b311bc20584d88fe705fc2ec43bd807e0ef23f2c0470806399403347a7803a005c086477f8512024221dc42308751dce11988168ec71c3420d475786de07ac181839a8e6702342018ea08d23315c04645178a2e2dc232cc709084118ce0238403196a1a443b1459f82e60f6a2c7c05b081e0f1228bc3cf13190c8e191839a829f0c1c17f814e89a30f142058508888f1774399875687870f3c20d41478646051c1cd43b580760ef21d9c40308350d160e18cb4865b0fbc1da42bd87ee06a405142b989a20df431e421994c6147c54242139c6e117a0a2c35106ae0d1445f41238246049c40383371015049e091833b0682220a091c80911020d34448411b851227e2054c0a9113a223419b8894815302a44488343110502a619e834f110101c65e5859a8087010c30a8ecb0086185430b807107d633ec0a8851680e700a46a9876280870f8c0218213093a01cc08d8219013e004c2378c2707ce02a423a84730ee6005c5da8ecd0795046e03980a9042611d4239877308de309c1f386710cd631dc2c58bb500360f2a021c11b042602a4648807100e611cc23a87730efe0e440a281230ba63b3c32f82b90b1e049c08b813b00850516054847508e61dcc6488ca31d9a01cc3bf8391042601c465182b917ae0f9c2378c2707a60f0a08dc46f00e602a41918671028a01c41e983e708e22f0c335858b078501c608d8071076602a424d844308e611d41f58cfb0a2e3b3415e407182361114221849b00e202a4039832d18ee0e540a6865f022d0cb608d84430152126c2398475057b1dcc767411b8236084e25781a90425046e038807308e211d423783e30c06185c24f8615065a357c01f8a49014a0ef41db827b0a3214a41e6822b0a1e045c15e847507d60f9c7678bcb0b3d045e08d8117003d0af615e82b902760a6c09480f1003e011422389070aca1d0436b82cd04ae3a5449a444795ca1594223873b0d02009c03344479d2a24aa196c6150c2e11cc23a83eb07c60f9c196844707790cb630a861708e611d41f583e7002e18cc767827317960cb2319c2ad057a0a6419a8276888f14a4115850f0c6616542cc8bcb088d18ce2d286590532167c13b82bd066901c6039847108ea0f8c684813f027a00ec0788633077a0edc038801f0456084c30b86150a51084e054807308e611d42578c910ee6084c3bfc67118ee1684651463388ea) (ReplayFast.packedGroup 6 0x44450682c101b91ad67cc86b51add0b061e783cd131600dc060875c82771c7c2b240dd822228340608f71005203747b7813b0582004c76f8e5f1a160ffc1d08adf16b60224234853f0df50b0606e8f6f0276027c52488091f4904ee0608f951f262d54524809f01820b0474f83a316a62b7c2728fa9153a069409d82bf1056006400d8109176a304c19a4f6f9d2e03765ac80dd002600f47cb8ba11d121c2438786f118f63dbc06082bd04f6092612b8d830bb50376060809f1f5a12dc7d184e508c63a1c384805b0eca2be465086b10de206dc0eb81d304923e644488301157210cc0d2813b0212060c06e4fad90122e52685c3a116d22b845fd851f0a7e1bbc6858f7904f60af45af4fab834a02727d4cd8b0e3a3e620f6c11503d93e9e22a81b71de93b7e0098015018207340cd8ede9f470ffc20e870f18f61c243588a49013e030458084690eca176c0db829b1f46027413d8c8e9f4705bc0d2815701be2b027ccc465087205f42464f71822228347d18b9b1f3225cc7d18b9b1f323dc44c74f999b9200dc684809f1f323e965a98b5507423a1c3838adf1ef22d6a7cccf991a123dc45c74fa380b63e5a7d0c73908313e7e0a887d49f3b10044d04f9b850a18342b24f9997f6147c140860d1eed3e5e060882a9f2b004c4154f9381820afc78b46fb8df62fea7c7c4f108413e363068183091d3e2e5e58ca297e30734041476d8eda362a124c40f0bb61d940eb8c6b0492093463183ca801f00a409582ef030e003c5f84cbb82ea04ac1778cba9ecf180c2574c5d836e31e21b8c4e30fe9003e00780fa82870dc431e41119ece050c50681111f1631742008b5a98bb31747c64f8b82222c3c0888f8d1f1e3e2c0148b550a3e3c027c8c70918d13e2e7c68111161e3e2c7c88f2117f53e2e20a8f8a9f2313cc5a94f8f822225ca7c6c11116b13e2e1fb8cae82233a5c0884f8987a60f1a21dc0e703d50446595843b02223a5c7c48c6917193e263878c7b1e47095c71b480b882a0afc37e8f230179044674b811084cf318c0878109063a099a088c43b02220fdc44e8e89081e2e546578ba0822300a4384870b0d821bc434088910866202c12b806b00d204a40058ab91ce606ac13d811090171c2c340880a9f0f11547a741f983f2200a69ecd3d18ad3e1613d82ce9ef302247bc4e3b89ca259a37fc46f1c7510ee74b898c8847108c37f843a9f070a147c0c60d1eff14fc2b14f7d850a1834699c18f1a653dee1fb81ab096503d607a86729ef311947614f718a7e3dc27bbc6f718ca15927bac76d17f50c6623183189ee718c427d866e9ecb00d428f8f6481d703ac00f4f71806a147c1408d0a98bb317420e4f6f9572362c5c64f6d883a1da416646eb809e279214ec29d0dd533961428ce482c7047c0b14f6b83763d827b4c18719853d9e506840f199a2e6c05f8d8f8746054428f8d8f0fa9317662e8bfa9d2f2fec01a851f05021bcc74b8d0a9ecb14fc6854f6389da320a69ec2cf036e34f27b0c17519850b0e0f282c3188933b61428cec9ebf318c00f4f5988ca3d627aec3cf1315050e20781428dd31ba43a04f4d9e9a15927adc00f02013d660bb848c9ceb0fdc73a4f57811211946f38f559d861c1a7a9c1a308ea12ca7a8c18704013d3e0dd8469098d0f7e044846907be077a7a6c2d118a61b427a5c0e7033e04227a4c1a31e8f11d40b44f458a3e0a042b04f438c2a16f20a1c3cd079e262c0a18a0c82c70dd40b181ea8287013c05f80371912050c6664895912a2a7a781c3f71e053d060c581fc9bd711d46f544f589ea3cfe1c481fc9e7b134c1e54f13836a3c4c0d84f3b87c60fac2bb4f39839a05a22b3c3f50ae6159c2bc4ea388723a8c6c54f3782fe064449e4f358126310c1d44f3388ca118c4ab4f3188020ffc5d549a389ca13c44d14f2f827e2f22796c02f1c8b391420e4f2b92de13c44b24da98a9e36a259fc4e509e22cfa6dac3f51b693c261f08f089e53169c20982b50a9232ca780cf0111393c9e23481bb02b13c962a782ab04e90e96247849307ae0e9420d4bad89da13dc5d64f23836e18942644d9b88fe366a6bcc2771af209ca54fc4ed153d3c763438f1c9e4331742104f1f87c60fac2bc4f1d8e122a8a78dc4ed07fe3a8278ccea101193c5e20981d901753c5620980bc9e27039c0b64f1187c20fa42bc4f0f8b6216dc2964d8198d63602786c12506150c8619082649a2b101468a4ded881e37b2785c3ab18ba3a1a6bbc6030ae531061ec8c4080a703440294d31833234c252dc28f14b531461f58d769217100c485414583023142093c145024d01ce1e780728ea311a43a84e5d87ea39720f6c31703d9322e0428c8a9d3313fc74c40fd804a03f2769c28f1da5010e28080429b2b0e846ca4d2d806634b2105c36f0415027e060809e812b103404a4e9f882a3a7a697c1d11a5d342e68583aa9ce70fdc7394807807e201a1dec3f307793c261f485769e0f31747684f059e021072781c4751a2d3c0662e83aa9dff0a240474efd881637c277dc475033a12c277cc38b059d3bde62e8e889deb118c2634ef38a7e160a620c46309ca15fc5518c4109913bc67588eef8d0e3bb63848de69dd7372c2254ee997720ea2773c03901ce32b409f819901a201fc083831b04c1300601c813f180130f661e85949d6b143c5e24e0f89fa)))) (q (q (ReplayFast.packedGroup 6 0x1546403855120153df62798de70e1232846298f7c9e2b09746ac8ecc900b060467747a1900a025c3d0481f809e3c52093cded17b9048e0918127103e204c19c8814903f0d2c19f881ea02709f4054501189d613945c84b99973213c45c4500f8e121a1c6e7500d9c0e0972805c3ef1d1d402605c8379016d401e1fa8617109d40160d28dd8a007069406c442d83020232090c42d024203c2800c02d19cd3ffe02d840f078d3ff635881569ff70fcc60d4ff98806319a7fbc41119653b7663d8edc9feb0fe40608c1a9fe70f3c7448e531a853fc612b8c068f8f15243e34fef9bda03727f6c2ef10bd360e12b8d830221242e38487070d0e2f64485407583ee107a037c07500de007a752ccc503f912d60178699011e05bc25a47c787ea3a3a03dc4f3006601ec21c83d71d491efe1e78e968f6b1ed43df83430f8d230e1a7833d118528860188a209fd70fdc6fe4fe9880606e465a8bd91fcf1c1c6f34fe5879e2f727f1c3f51b4d3f560b98f1b19dd3f1606187649ebf0ad420a85490b461662348c02b0d21331e66383c29ddf20a41a1881e863b042418e810e9caf0a3472b8e8c8a27144c5064ec3879e2dba289c5131bda3b0c7af8fc51ebe10047778b8a9ebf100463883cd1faa1072761cfdf1fc22dba524c05b081e2922619c305186614ea524ca4919f23d7a003c007001a3b0a7e2cfc50e121a1c7edc18b1fb53f162008fc49fc30f3c33b4d25831e3492777ceef1cd13a0e2848e829fb70a3c0484fcb953e2622289cab71fb6283402d840f080231bc7e5868d0d0e1d24384841d13f22a7c1e684e314920f1c29986fb053631145c9845903c2134c5c583ef1d3a144c0d68e149fb73f6c7efcded13153f761478e449fb72dbc1e78677141908be119822f1be93f661e78fb69ef33de43834fd79d123f5638486871d193f4e016808e9fa337d46328edc9f9f10cc4034fcd83c202f27e5c4f3181d3ece0dd81df08d23eca374c18705de0a2c30486e89f93153c6d84fc7882637c27e2cde7130d38361fc8e0c9dbf1f7c15c87988dd33b7c37485649a4b1834249400f97f61bd4352851f0516003a1c1c3831a493c961498f249f8700b42c0c581153d3f062d38da89f7f13dc20f4db987d20f846dc4fbd8062061c17780fa9f77142447f46c383220bbc36180929f731ce46fa4fb79dee2fea7dac2ab1b3d3ece358872509913ec620083ff14393ebe6e680809f5b05d44f44f71831a3dc208cc1191b7d2b060c88ac0987f16d461f4a8d82fe065c5464a9382e606145494fa98a5a17542e987a69f4b133c22f4bad89e62eb27d1cea1011d10fe21f80e902112c060bf819716012b6e0bf818b15b53e660238ddc91c310e45c6476b83721dac4704f978316065c5994bdd97ba29b22b3c3ab0752146421985669d670eac11887fc9a270fd42b98f3b1d6612c2560c1971581342e6898d7897bb0a246854315862a011c63380ab047e2f724d1c9a3132613ac4cd4f95852615da707c46f034e383a1d2c4f10c160e927c9c60b09cd3dde1f584b285bf100454041bf85be0892071ce03037e038a5eec11506ce2f727b9c22904f13ace0b78eb29ee305cc5804f6f8a3236a27aacb3303022b6a790c13f0072015403c4d779e420eaa364cd77074904ce09986a90d920a8a7a3c3f51b513abe12882e4871f102423481c31d5d0ace1c78f7285630ac4159830a9e6b18c464a4cf7811e1a1c384868517b2100c67b8f17996a3be60fa83b2992b0ab464a4ef38556311276fc60907120d82229c45301923b7c2ed4dad83a636b276fc2ab08a53b763878e889d3f0f3c4c74d4b879e262269bc2ab1e2d338e2758418988734dc6218d2c97a32f442b247d78a3e352a327c4070db9114e33b83cf051a0f34671855b005e0e8c0a8851f14da262c5cf808f08060344346868708a6319438487d70aca193c20f4e578d1a14fc72b4e5f80aa0f2271ac019078938ae0cb8abe8cfb011c33e4dfb836e05526e1cf551d11122e1ee848a990b14fc6424d8f8a3e3ddc5fd4c858c1206446424d6f8a3e18242b24d0b805e339a67bc8e519ee377a671c28d19c635bc2d2851f005e342c0474d6f8a3e156c1d1815101a21f52685c68d18ca37d45ce4ce7880639125e8c02f17a1338e7ae86768f470d3c3d14ca580160d6c11d4c2b851a00bc047868d18ca37ec4c74c059b3605b25dfc13f1855296e0cb8a5a962310cc71a4a4980b60f12404c60719cd1d7601784ab096210cc0b78f348e5b253421c89988b2309e46198ce282f305e404640dd81ba2d5a2c0c1731c9114762008e448a37318c6e1845e88db095c76e8dce88d713a4715429d84ae0a6c60340dd81ba0a741e78b9b131603146c785da853b3a5c5cd40dd81ba00bc04583a317360a1c441868d0d0a1a1c6328c7b0e922f543848e97079a0f3c4c58b29009e2a7c20783c7172614cc2c88af702e60a745ce8f4507ba0afc62281b7194a056214ec02f11061a1c3848a9f0d1a1d246328685050e02141d084010a7e27e46fa8ec30df6160427b851d0a3611ac236829c8b2314cc0f08c4505361bec77c8b9d173e164437683fb17cd10ee0d08b1081eb06747a340e581ca10ea033c0f500cd119e2a384670db918b6316872d09f11c7e60288828df7100477942c187fe2efa0ecc40f1895027e76f809e8223104c0ec80bc81bb) (q (ReplayFast.packedGroup 6 0x391251bc3d3146d3b2601483cf1d912ee620183cf177122be073819f007a22ba837cd0b0aed41b60cf901e9d5b0314756506b8a9e0fe41f64ffd868a070c23480df1ffa1a4a759c3cf008e3acc34a85c6a01340240f5453980be14e41e34cd999b21062834c2951d9d173e2e78427089d18de28c86368d430fe414a906489430a7c39b874118ca001c38186d70e1e1614167864d13f1052e08b814a893b128424e84a90d4140ee1e9858e99671524282850b0c9f10442d08cb28bd3021c32741f5890e07d432285e8a05717fc0b08e9a82d30e6c636836d02d107e60fc87e69f9f10941094f898bee30e42bb4f71880234a270dc43320551c1629f84090e0932c629986fa939f18c465840fd9c0a3f3c07e469d80b6103c7c445ed853e102470d4365879e32aa003c4010e6e1c0c3a086d717b20a7c2c28bed015e0b3c1888365000e130434e85ed139d3d9e34e89ce8f83008c72247bb8f760cdc3e047398e72107a6c8c68d075a31942198f670ac908c61e78029046232aa626c367022a19ea18ac0470806023c67b83151b412a562928d9095170f3c81d4073808e01ca1d6c02f189a0eb243bc877091221fa3adca8b0eb62a52545c17703122a2a7aacf711ea9416e06d8fef01ad40ee201903a9e5b00dc5e646b583861ad2316c3cf1e5917a62f484bf06d618b2814c04f016934d61f88d34a0230fe42b84fad9ec62c925ccc95502fe246226fc3e107c6137a56dd01117312b4e0c5817f15a5276e56d89da9eef0f947bb4ad99cbe0f14206851493b32b647d689d895b305fc0c58ad89877182c3048b7a951b2a3456c818316612a360c7817515fd276e4ed817513d527165468c3b137e060c4e24c3b82f630ea546c1911519406e0c88aa89ff714fc6454a03850a280a7e7c3cd1f9d3b060608ffa9c1702fc75643158d121a043428bd900460c526aec13f1c1533f60408d5d19fa3b027d9d01b20b52f4e1fc8bd29ef7100c776461b88de0fdc0d58ccb088a40a42568f7b09f617c430d412d88060e847d9862702592f6e5ed8de4a0cf005c6815065806e02fc050506383823862763c2ad19c117de2fb86389d7310e475c4bf782de375251dc41517ed05ae6278ad51d8e28ea08fc6d906fa07a40f785f9023e05aa11ec54f04e908de0138064800b08f40028236a0c317fc6bc505f96c2095c4ca505d88920ef2818c8cf066e23aa7dcc5bb0b6e120273cc51f168137060e081b916050f0663183c1003d36ee18282ff04bd36467108dc09897100c3b5859c97a700f46c848ef881632ba462c549082236c245fc555201522be3788e7891530fc47664767839a312a348c0411c0e0ee22f5c1730bd5160601785808bd71764342859e8aff36ec5e9834487bf064c34841df9f7227e2096c1b90806037c0b884ed03be17641ef8fb30e86105c35c85eb06d215fc34b81fb0c563794096869d0ecd05b613c801d02d9229618d830a90a70d641a388be90930ccc2c84847908e229442484c3115d211e45488470976214a454c4bd097e22a219cc33906a60d2c46246438c8623bc81888f2a0b701541e8803b1ae201f46138eb51cbd416644e8e531bc9311e01d8c46a0730fe481c5057807e0a546ea85e70352036282ac2911ce5414e6f28e53153d044602d85db0222036a806c3f12019383e1f78e0e8d5f00ec1e8805500fd192e0dd86ae8c87189432146498c9619226e2c3f51b893b0e761898a9ec707cc7b14b3f89e62cfa2c2c4090b0938460738e109e5f03147974c25824a3092317c0890c5d2f062028bc09c2b0fac70a50518bee0fb26b2c12b1ac905f606f817d0e8530d661a83daa09f07340648764a09b174c227504b8372411a824c0e7033e11ec0db8166a08f100c0238e550785411606781a5007a351a821c407010e2f6436e800d1bc93b066ae8dbe8d5f077c276817102561aba366c4110d9904e609c868d0d0e10cc63287091d81207e15f81e1103d355612e8a8507c235523b5c7090ed61c1a64ec0271939410614a85789f231a1c7c8503f8b4e40f630b8f3b1b892d9e12b8b66845f08bc032503b883a392c6ef4eb380521a043798eb299ef008c67b4bdf804e2f7c3fe40bb882a02ea81cc2950a9e02841f680171ada09da36fc53f0dbe37d281bc5bb0a5130262ca8c3d0bf12ed62dd85b3089d178660485e11a6902ee4158555057e006c1f680bb1ada2ed270cc4091c3130962678c249abb00546ae4c6b863631aa81ac1970efd1e2621c8788a067147c5cd464391de190c818c64b2061190e32188f0a063194448646498c8619244754a9d96922d4c21c8a9c9c37386c056502f87f23762705c0391a6135960c48e0a862b0c546ef4c4784ba0f4402a8e3d1e2905e60158d65188e05e2682c0c11a0930de0c28c3718dd324605f8c909b8b185c6e2502d89ca118c2468bfd0e1a2a8a6ecc19b1bb140ae28c83bca0530ef4270856f0965409e14a8e9280cf0094033502580aa143c1e34557807634841db85d30aad408e06e80d487d315341f480551d9a403421283c4a04311ec770501f807a375280ec03d034a37523b5c6b117b21daa80dc40b00aa0f1c75a807c9c1f111470750198a9e155e2ab8528a02f169464a501580461a1c2164f3588223cd2711c0a1002e35e2695c4ff1a55213e23b847907d6104431885a1109e15d42ca86131c45) (ReplayFast.packedGroup 6 0xbe442f50bd8822324c2aa8d669afb383400b82970a9e35f47114d878252361a85dc5d50779418e8318e86a17329dc6f68994a16f005c03450b584ae2b8a851c6f1214541be14a854f207a41ba3d4c28b0f51157e6508c530abd42ce01e909d9baa069484e50b181ba29ba857c4e514d5294e06e8a5299db0374497448b8c1a122c676447988f20fb27e6c4131f991f0e285839d199a1f0a2afc55f1c363492640c0291e01157e306855f19012dee1fc83f316f542b620a8c92995f10541f78caea157277463c89ca943f13dc2768a1e84b7152412d50a9999a2fdc0fe48ef87ee23ba6fec97d1bfa2d22365c06d0d9534ce2768b96999b0e141c48b5c99130a2c30684f31bce1c246508c531a6501e601b80bf009e3334644829b036e0b3403c81fa97df1554208855917dd41761458f80990318346404d39877a417469c50a78bc627f2852d059174d428e1d590a18a322fce1fc854f17e52fbe2088bef07d935fe2198d7ea13f09f4177860b06c12fae3018beaa13b03647134d519e96354466e4e438112390a84dc4110ab10c86149900685cf0ba41738229064142662788f189f5f10446494b37967e2cda63bcc771f5d3aa600d8d9e874f3aa41d34d7d9a1616c42db8d7c99b3118c66c4f358b4a3cd27bccf791d113a5614f8e948ed313ac83f8769083d123621c848c9ca7394c7434101820200245f6413b850a183409d50638bb21c1a830c60b09e235cc1d95051806a3c12814cf710c1613c46b94d67a0c209da69dcd671a7533a623184e5091d1c6e1fb9065082611bc6748ccc81ff1c6c35180fe80d3153c8374067804e1c24383870b0de21a041d583a900d208b40334ffd807a06ac7004def82f63ff26f4c6a91bd10f7e27283de80af37bc02b4e4b9c963a1a67fc19719fd3e8630685630e7a3e8280bc5b509011f2e7c783870f953fb613e8fec9eb7034c3c24e4981ce010400f4d6b8a9e09e2689c0c520511d764be8ded14bd18de3518f5a896b185c1fa8d1304f61d7425a83eb0c6d356e6ad8d208b2f16942cb840d202d337e13f8664985f174c66f4103835639cc23a81028c7710cc542410381ce00f40b38e1103de346c6b540ff8206000c07f45f99ca6418a08cce21023207ba256ce491975093e21e84ac8497092c127801e864b17e4828863a86270c4c1928c2e9b1b11bc6c65085a10a19c284bc25716c9128629f84a10ac142562798b6a951700a45454e55883a395477448e191c22ae2849cb2b02562ae2848c95b132e25ac6258936a11f061c0ba8a8e88a318542284ec59d8a14127a2c2851c49305e70f8c171e8940fe2768b288d8726943068994823709f408d403180621b0a56cc05515b1214e1a98852990b00ac6424f4b807a3d2a422c42b108914e62068538a07b005c71343e987ca0fa2427c3e3109d1b0e14486c29c2b0f9470a4fa987ea40fa789c3f5207901ee0c4807a997710047df451383e6144a288c5111f5132161478c8488cf101423346cb804e32ea27ac18f09e91ade06e80d88737070c56a436d8d6e1b2a0d0c19f03420e6c636836d1e2542061c383891619413605c820d01793f7e144827d13e13e9627884f71635018e03189829ddf13cc84446a58a323c1203cc251025201e2019c17b00661a92293c5cd0a4d2a561f88a94899718942654d8d80760f8c23b8d21209a0eda411ceef066e0d3c411455787ca155a3bfc1910efd1ab623a8fe289f311bc221843d19b504c627c86ad0261355e0c78f9299c713dc6bb4bdba042117a462c3ff19c51c7e7548d2c877323141f883b88cf70aac840413b900e2f1c2198519027612422f6c2870bda0a7c000871e89532f6c637431798a6328427886070916355a003c0071efd03ae17f830106063632028c05101d504d618b8135095117765ab8fdf14d917065ac8a6f1bda2632295c427089512a62e085dc864b04541b1867a829b04947d24117895214aa037c325022e01bc0a64cfd807233f238ac46f09610c3e187809088af01741e542fd85fa1c5422b405780ae02f2846c0351dd109362ca824d0b35405e80b85149dff00b477f4cdb8ab2336a348c3f10d21422e1f883b6a113100c3b5841e9103181c27888809ac3147c3d4473989e21ce46b044b388e612ca7d1c4031f452206440890491f723ec47e865111cd421e1f78ecd087a110c12e805507a200ec2398e3d0b7942162c5866a920b3a844414903a01e107a006cbd90a7e1b740068bec91db240c482865111d93a4e2d18e929ac716e42d885ff1ac5388618182ff03dd231671088c49a930a2c17780311bea3524080455f87ba157a717c3cf005238ba841c229056e3b3a691c2950a9e105415f8ecf04ea006c05e8d6d20d51a9606f84650872362c37786f517aa1a945fe8d2298330fe401e819f183241ec06c40a587ee0292422c4d310890dbe1b781eea10303245f881cd003202d283fc38704fa0b3a83ec6271a2a161c1ee8533098a115472f4e7b880602ac729859c8dc332843708e7b091d41ee14b8bcc9cab000472a476389ca118c3b1474187e6311a347c2871bea1cdc3a08bd90d1e2fb400088829ef73ac43438f7aa0f3132414d86250b3541de1f78c469b730a4c6dc8bf8a0eb379c3848687005a399a7d9c03b1f6510a6212842915b2007a11bc2571c49088e1118236a0e70afc088507184fe))) (q (ReplayFast.packedGroup 6 0xee635d86b90d622f6475e425b806a1f1c02a825b079a326c22a84c70e4e1c3454f425b89da3c0428c825b199a0e742848854873f00c402a80770f860e7c1dc8b8b080615241fc8d1709e62bdc0dc8c4b0ed605dc1e68d2919362e7c26684d3109e1e5404b87f68773178c6e08a8d07722e9c5b0878915fd0ee67778af6873f1f0c01883f91bc20e7c5d38a9f0f8600c41fc8de1073e2e9c27685491a2e00dc2f1840d0e0e1c445ec87010d7e0ee21cfc03107f237845c987c309e600c42f18b57081a07041cf859d079a223435c8c56873f1c1c38886bf0f8613cc3808bd900620fe42a48d17006e178c20683b882af00c41cf815714bd0e7e2a4803107f2345c2f18077073e1ab43e39087163e2d3c5778b7f1b8205d43c4c4ed0bb21ae47b0439f806201dc0ab839f16f213cc3c484f30bc62d3c1fc840d0a92054c6f08c5b0382063c66186b90d7a223438683cd0b391e268448ae8898f100c0e084ed098d0ee6201846103823b54264829b0c4a38cc2d090a8873f2c7c0abc037077215241fc8d170bc6015476683d1084e427c64d403180ee1e240ab8031073e1ab4525840d00aa28fc2cf86850d0e1c0438489bb1be229f24ddc3ff09da22747a783cd08aa326a1cfc157137500c620687891be20e7c0ab87890d5a0fd403b8031152e28e47e18a608063291456a8ecd04ba37e4016817f086614640188a24873f055c3c4839f1369055e3c487c702ad05ce29c8be282af28340b9878900ee1f0c3568dc1005e100c20689d907b6378c342800917aa27c4581815708c22fe24f8c4ed17dd05ce3c487c702e520960048de282e71e2441289f1152e3bfc3428c4f02e617645b64c4f8d5a2ba254bc39f0f1127c63c487c70f12209435689f1073e05d44e849f18d5a0e7c4e889ff037213b42ec86b91ec213bc4f88321140d20963c4840d1be220943c486ad00ee2b5458c8b27189e37e42348179152d20963c48077073e27823c4ca6d0f861e245c5840310492fbe0178732904b13cc506818d005e3c623c4c78917de20945b54bef8f86100c2798bef031a310e0168f1897df1e2441289fc8f132fbc03b878916d52fbe3e1807718862fba62dcb7f0e3a2c0a621c403005a3a041e6840d031a0234342888d0f122db25f7c0770f1227f2412c03b07730f441dc47c380ee2ca23c4c40d00aa15241f8803b1d9a09741e88db10a4a326c2138e09089e318c5e1845f03621c7e1818dbe8e3b0fc486e825c8d93388463646138a321b2226ec7c3073a333404b882480ef364c03b42e99a5a1c74246415b88721c7a03bca6d081a01dc17486ad141a056c1d2c7c71725056e5cf815b15ed0ba60218bf8849b13ac5ba4127853606dc76a4077941a01dc1748a6d16de049c5c5840d0a922d5c57b8dcf218a065c3428b9f17b217642d08b9309fe193c318829b0b2a093476a8537036e137c26e8bef08ba184c6438d2a824f01545c580d1032e049c1e68cad089a06cc3c48ab682b705fc0ad42e9941a0ba41d28a6c8e8f065c78c43a580aa316c1d28b8b16ae43145cf43a58e8e2e2c0178197011a1a2c3438bfd0e122e7c55b8289074a310a62dcd2f1716100c02a8b93051213942318c5b1d720f3455b85391dcd2d2601c813f1a6230040db84331ca90ba6506807705d23f7c52f8b6b1fa634bc5a490c516e93f4e7e986870e122a8c5b642e985d2297c0168b6b16ea0a247fb4fe38b460a4c76386d919290ba6068839705d11d1e01c813f01d61d1a174c5a3055a0a4c174415b880613ac2ec815a80ef01dc1cfd0871fc501de03b839ea13f14e4617cc2717c31abc130830308bd0e7e1f8825d1d9a0f4402a8c9b0a4630bc212853900760e7c09f86af04c20c0c1dc845e8eff0f446b88d270a722f8231bc5490822213c1f643b587e20be42eb8525076900c6177877f006218dc3444ca9857e1bf44158bcb195141be1fa847514753cfe1fc82951e7e066c0514f3f87f241ba273c195070e182c2738ea79d4e427a277c4ef1e7d42de37086ba9d5f06a41fa8295216e37521cdc1c107351d1e07381991b7d076e0ed8746816310540db80b121a213226bec42d1cce2b525e7ceaf179d34ee0e18d3a997f066c6be442f87e215246a085750af216842174bcf84e615d41138bce87170634742868d0d1631ec35e838b197d122624484870ffe085c43150e19e1e437e7dc84810b6a14b2074c0e901ce12022f7c5ef0cb6187280bc5f1202e187286ece0907d9436e4708b70885f17c430e40f1803e10bc078446b994211aa529ca53169d0c3e143830e9bef09ec28c8df69c570644715425b87ea168412d4f8d88fe365a2a6c4651f1911e62a684789d570afc327436d924237b44de42a3839a3aaa0e4c2a306da072272dc3f10c2e140479d8e5b0aed170605385c0a1b300b483850d78a2a3ed205cc293017143567fb8b9ea1a700441138d9e817303247928fb50556006c05c80b51e12073412150d18c4a38ca867c02f20e143362168ae28c1f183c33450cb89e6432a15dc2bb03ae344a865c18d1e31432681f8b929e373c6c6e750c797262e7c327c5490c9d431613f802d1fef13c47d1474f8e9e3fda861c02d0e7309fc7d1431789e2107c3848739062e18ee28c863aa183403c7685067a0ce380285fc46309ca35cc551494f9a1206a44a78dd312b5273e84d89ce90bf) (q (ReplayFast.packedGroup 6 0xf3c01384d5079e009c1d2825719561f2c543432584c611ec1d3842d064a066c83682950ffe0f5413e8b4a87ab2e145a78aad09ce2dfa1d3c47b02a6009c1e783a70ade13541e780270b2a146478f83a50c06131421c83d50d3d16566bb8f0509ca13c42018a828adf00f40cf8bcc874f0f3c13180270ad60e9c26ad05f09a90e9e1e78027074a095c3d08cab0c162a1a1b3cd2300c90c96283839d085a0e9c4378ccd21022c8a0e4c27d16c10716032854907f2172c0e285cd17d107161b3806507f2369c206854908fa172c0f581c9038a05bc23d80311b36143c61e8595064a184c2b7865d0bde2f340518013007a036404a82f9178608840b281228c270fe48134367806207ac03283f91b4e15242e582630a3207240e2847b013e18742e685d50ba615dc66e827b06ce10b443b86128c3b019401883f91b4e072451b8d9a8c272c6c0c38aa88b972fcc032459996f2065455644d5995629da266c3cf032a131651884cd15890f7e5b0819515410726206854907f243745f941c5881a152403283f91b4e11ec0a981eb08c200c426285751e7614642e686031b36143c2cc829b146e07240e283df1d66134e13e8a54898b0a54032442d84ae2d3a1efce2f04ae0e9482f43a7975a3e9459142338f6e1e7411987d0874b29641518b6482bf025c0af876486cf009c1e78e2f04ae425c7808b1283d701940f5840d0a92168c1fc82971b4e3cec2f885750b9a187431b836721be103435d436787f23cec2ba85cd18a10c862798e3a83d70fe483341c98a9243746cd850f0b320a6c5318403008e02b43498ca116fe33a45bc41c5804e0f3c1d586f517fa180c1d38ce9086610e46a88ac4824b016c2ed8d9d01b5023e02d873e80ef07040c584ee80cb01940f5861280cb01940f5803100ee07240928f5d079a00b43568289011e1a141b38c711e6e24bc2ec8952824b01dc1e6806507ea0c8203bc06503d600c40928077038a1f1c4bb90c1126501de03b806486cf24b43f98950824b0194018812503d61f1c4ce81c587fe07120f5ca0d00ca01dc1b381c90d5a07ac1e683cf14da2bdc2bf83450d261a1c6e78b4f18e22a821b3c06507ea07240f583cd0643163c51d805b108a27920f5c3ff05121f020e4c3a500c901de3e38076824b10342a485a30d5a0fd402d8f5f056a072451d873f0a6e311471984711b6a36641be852503d6049481d41c98b4610340e4406580ca2e2a0e4c2b51476311426a8e32838b43644b9406580ca00c44c54133832e205a058c6871dfd019603284e5141a02c401681c9026629b439c8b56826729b42a4840d03e60b1c2d18133079a3bfc2d1846309ca0ffc206868517b21c047fc829b1c66189426284551d52326a099c46309ca0ffc016857d07be3a1c2e587070e162f6435c86811ff207140e387fd04b2094c09941c980ca283401683211651019650680b10062072406a836709e213cc271802d085a29b4201804716ae095c6e7827f0d1a1a143448c7b17b21a041688cb51b0e0192216cb4516262ce414e864e86cf02c401881c901aa28341b3826314da2e4c5ab8257218a1e7427f8b9e86cf2ca450680b1031a2834016873314d907260e484f1055a431a0e4c0b1141a134c0e4840d0d7600c476141c983e60b1c2be8a6d005a100c02387e507661c24383870b0d0e2f64340842d015602b43fe811506ce094c0e444d3816200c406982ad0b4632cc3e940b1941a00c426986590162055c4b940b188c613941ff805b005a0b1c35980b10e4a1a1c73380c68cb32834269865900620afc27283ff005a176c62280db036e073439383cd0b1e115477a87250d0e373c866472789ca0ffc0168c59083609fc384901515c5196623184e507fe016c39f80b10e4a1a1c7348b2889a7283401680310cb2134c839898889a7016c20685490b460ad439f8e33188a26744b484d509ae13cc733818d1b62163c345868713020f342694659941a00c432c876b20e60afc27880310bb6311406d8205039a098c84b8bbd0e4e2c0a3b5ca0d0cb200c48398a0d0cb20afc01885db188a036c1078205039a098c84b8b030302200232cc05b0e7e196427984f116723ca45a24659881a0ad42d18e33188a016c39f802d1726078426b8d7d0b1e1a1c1e686588e4f16840c088028c5f0604232862e8163016c2d182b50d6602c4622471d89e6278a375c45509891aee1f885490b4632541498ec71b5243745e546b988062f6438090791da919d630590be8c2700c448b44d38d322ff438482930c2513367258b66873f070c272904685470f3c1d08027008e021c2728e87208e1c243858067038a071c378868111220eac3fe843504b2094c116867484b73e44758403180621a84018825b141a0e7c0278ded16ae373c34286870e021c2426687c7171609fc027841505463aac5cf44cd95ee26ec5c9439f873e00c205bd009016d0e7e6e38b2887170f3474342a389e60e2a12dc031103e0a8c01a825b006241bc1cf84cd174e3c6c50b44cd89e628346e7868b0d7a1bac0db8c56873f37b44fb8b6116ca0c860c684f307fe3c62151c031103e096c018906f02a637b420a85490e3a280462d8b79169e09fc1ff8ee284b700c41518b2882af3c746e74077881a0c847f1403194da055c2a4803107f2345c23085e300ee0e7c35687c703d21f0c6e0825b0749) (ReplayFast.packedGroup 6 0xe9452a8463205205bc0ca901f144d0e9630e864f0c921aec38282951e7e032c4ba80a108c60e94814470587fe1c7a35dc3ff09d60fe43208b4b15461c1c5ec8701071e2b746ec8971008e1aec05646498c9e19240188d0907fe2dcc01a8e9f0e091c7e01483cf0e0b428478246498c9e187401884eb0c920ffc32087690d770a6c34fc3f9052a153c5f98577047a17d433c464987f22d445b18a5d0c9240bc8028ae70d6a2a92327c64f141618743278031172e2d54535829f0ca3373c346864d98f641fa1b0c64d0c8a0d82327c61d006213ac1ff864f0d3e1ab432846b391fe050c47346ad853e0ffc3b4469f8c3a19744f9467591fe30e477d465d87fe13ac058464f87fe13ac32784eb16b6430c508465989e2240a328c903136d193e52e8903137919265b1817d12f5187630e80cf1e7d187630e8a0c8c8f0f3c48b462589d618da30ec61d00621894323828917761004316899c8c8f00bc2758fe5126a18de1448fa28c4b2dfc275802d05123e8c53141338c1604ca30ec0d105120a4c3d5461989e21d1a309c3450e560e3a2dcc64109d6189c28188fe8163107c058870888ff0fc4018847f0c86035431e85f70c720c1417f85710b72302c13083d10d5e2f0c72f433f91ba0cfc46645d789e2175c2f7c81707ae42622ebc023005e3ccc814898285931e7c3e282c90f610d3e3ee87c5069e1ee2174c48305d1173e1e78c808b97095c4d341a1833206822d1c5b9109116861f58d668b330fdc5bd40ed88ee03b22cac40520f90c560118314825b13b4096400d810e003227cc3ef09f1164e2008f568aeb00c46d7456b87623eca2a4c0870e09139e73c8b1e88b7147c5b743e987a20fa2076c0ed08b5134e10a821b096103a626980e889bb13745308b1d03722bb226ec39b148a06ec51c44d580aa14e45eb807e89a713dc59f84eb165d13363d287a30f5913163c3878f06a61e1223fc7dd0fb619443e2436586ca0d0e46c88c9068623c202ec53900b910be4138821066e206a0fac341085e1fac421889703ea227a217c34f111e21043f481f5110910b6090801e87bf208c409881d067a20521eac8ed0c92240432388e8874f0e1c473439f973e13c45c5424d849a2dfa1b3c3672062237a1b3c367069e0d0c46b436791820cf446343659186234c19b88e286731ed43dd833d069e1eca054c3390152214c465833f11b50d6651189a91fca2e121a0c3410692233c1a588ea86930d641a988c68683221c456834f11310ce61bf833901510176786805d193503a65d68b3680cb350442f40318a920194074834106ce00c41fc8da71e0611cc1fc82951ace388c00b80d9035237521a0c3f91b4e10343e385490b460a5c74990070c3214dc60442e989e63caa151cabd02562cba0f5c19505d10726013836482fb0e7c15140e980ca0fe46d3817d08ee1034074803f052a2a5421740e9806207ac03283f902fa37841b380e9052a02844ca8ec313022564019894882fb01940f58367039205f401f80e907f2369c20680310a920a547138dd51ace02846a080d9042e0854102801b05f225cc13e8341085612042f885ff20250d0620683cb08fe211c4c442f38f3e2194436809710060d0419d834910d221c4179887e82fb07240be806483930d9c0f580650062072414a8232874b25d40ca894083930d9c07481eb00620f4c761826300ca07240cd897904fa0a548368861101a24240ca905e8393036428281c50f9105f61fc8da721c20fe46d3840d052a2fcc78f85a1202d057e0c78195127d03a60f5806507f2369c23080310a9203a41b3815f213611dc0e48295217a098c00b822b0c6e16f46a0817d089a3b0c1e9887310c209f454e432596ba13c45a941c980ca07ac1b380312165028601e83f9179a400c050417d84ae417c85a842d16ba060c52c83cf20c1057e03283f91b4e03a41b381eb081a00c4192803f04c605f42d0901703920f7c0af82951c4e375410a821715b621ec431835310dd057e1d3815e83930194192803f06ce07ac018909c82fb07ac032832507f2369c0748367081a15241d282951e76359c2f8801b090210ac1e5847f0b360a6c0e4825702f907261fc8da70a920a546b3840d00363cec2f8848108560f2c23f859b0536326c1e683d50a320fe46d38549052a359c113803f1baa05bc0be8af7098a29dc0e48bde898b131406f8a6d0e862e4a0beca5915c62d84550817d16c911fe2c98bcb04790f7e06c8cd487ab0ef42e79010874b00c40f58065007e0d9c84e432581d201941fc8da7081a0c942d0901721c20a5478f432581d201941fc8da721c22fca0e2cc8309ca3eb20afc25720be425c33a8b5c82a715d433c8f3a81d300c40f581c504c6168403283f91b4e11f423d815301d241b4119856b0ad2057c1de83a715b6140c227887b0bae0d6c43342338bce13840cd80d882bf15a41de8adb0a06113c2eb8233012e20043b9883081d301940a9803f006207ac0e282630b420fe46d3847f08f610342a4805b013e437428383bd085e35d40af8adb064a03a41d383a510f50e9e12b83de874b0e741aa886e81d300fc23e847f08f634e4074809517861c7c5ed432589ba200412b8b1282a707142d0806507f2369c23d81eb00620d9c192815320da16620a9c153004e0f3c1d2827b0ade0e9c82f8cab09a50e9e26683de874b))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c48589f8828707644fc40b981021904018865d0172050c0eb815306ba082c10383f507fe13ac3208031085d082e10383f50c8200c41f58627073a3334479863d0bf617dc61c82ff0ae238c415c420786be00c458b8a43052a189c1fa86411f120d0c45c41538c8200c44fd86270416081c4ef89b301ae054a0ebc1d713820c8a05bcded081e176c3b280b7055e1d5c181826505d50c8e040865d0172050c0eb832307861904018835d8c4e142410543238062081c4f641d7828602e41fa84eb0102190401881d7052e3e247418322868713ac1ff841f0c4e1c3c38387290e020d441c7883f03462b52191c2971ce6178c1ff84eb0646107c383871117b21afc1c4834312720e9451a434383823b6c277818712990c8e5278a9b06ba25b20ebc0b90cba02040eb42b987120d0a105c4eb0c8215ea0ebc2930c8213ac018820b0c4e0fd40eb420b87fe13ac4f689bd083e414c0e08711008e1afc490838909de07fc0b7818702ea04a44e590ab13ba00e471080e71b7d050e05c865d09d6020432080310646189c0a182b90a12082a15ccb0d006229440e0839d199a0d8442b82b9092d050e018808109d6197405c8323040e00c404084eb0cba02e4191862707ea19040a1829703ad050e31384eb0c8226d44f081c107121acc24b81430572215a24bc85d0d9223ca217cccd052a39cc8328aa512f604ac0c38cc687d72c5c1ff84eb14ba0704823897b052a00dc0e08f2d1cea05bc57384ef08d20ee21e1c0a707ea00c41b68f6f0b9d0e960958f5086bb0f3c1d08087008e019c1d9432387ea28145908b510bc60a5c4c18e73155e04ac3258af10346028c0618a65008e061c19140b98cba13ac04086410062141c05c835d06be0d861ce8ccd11cd0d7e0188207162d0d76275864106be0d72105c4eb0c82082c5868b510c4e3334359420b89d619041af821b140902e62758641041602e41afc6270af502e61ff84eb01722d8c52e8b170382107c38886bf09e902e61af84eb0efa02e21afc9ed166a293c2f1817d12d9082e27586410416189c47f863d0bf618e41bd837d0b6216dc42c84dd180a00742d1435d89d6284410dc0c30fa502e61ae821b0bc628644de81c1031e02e427a435d87fe13ac1e187090e0e32845ec8edb1aae29ea10dc3ff09d624844cc89390712063c1fc829708c6021c0e090b703f9082e1ff8a65140a2df45908b510382178c4c18cb50d2e1af427a41d9881e016c31383ff09d60762103c62707fe13ac02d840f083e0766383835d17821c0414d8533188a3afc1e541d79f123eea0a9c1c11dbd01de03b818b186902e638c8f9281030e940a9808108ea1c4a040c153043602047578a0a8103086c1d28641006202e41c3828303ae00bc332868d18f60b4416782510536076428e83cd1a96031468987c5041602020eccb0702fe016c207904d0e6a209a0ebc283070e19045448aed02fe016c20781d701221a3448186510dce19141b0829b06be0bb48268735065610ba05cc613040e076405c8ded16a902e605c897683b30f3c74487090bae1a1c0bf8cee82a70e9424b809f0436190401885b90c32285450e84f1017227d41c381d914ae271c6cb8f8d07ce0f8c1f581530ece09ec416891a83b3073404f83cf03b2246a30cc031074a086c24b85b9039a186479880b916be0a0c31681d91325186601784f10c16065c2f745b9813e27fc5bb904f169a399462a85b8892f086c1d28031092e1864321861d1429190e24b864d0c3a33c432189d68c9b0e1c50e8bab160e3fd4278860b030611945648ea7091d190e23290288c3300c41d2821b092e187405c89f48c2702e45a644978c82022c6788497070e0a0c048868d0d0e31ec38482cf053616e40178b970a3a27e41e789a3018a176a2dcca891a522dda24bc497040e16e405c8b5e8baf02e457045b9880200bc30c4497811633c45a68b771bda182c2eb420781722da20ebc1d7107e23cc10382150ec9101614d812486bb103c02d84eb080a189c387870717821d2438085331a2a0f2c1ee86ea84370e94320803103ae0d7430983a509d6189c47f87df0436085c41f85b9092e1c4a2dcc6270c8224343218c3106b623521aec3a50c8200c40eb85b90c25075e31e837b03ae31121a8c35d06a219522bdc6b311fe0dfc61c857b11f5184e30983a5006218741ff84eb1206284230ec0c11e7d184e1d2803101722d6a1d2c61d0062193c1d286131a12193433a83870e0a2984499827d079e095c76e82d08e0b0a7c382907f18f61c3c6a58e888e0b25fc356c27d046d19d62008b4d0e3e25da326cb8116d22a0476489a08c270e9453586130062187432783a5172e19341c38d9308021ab414f870f0cea31ec7c280a08d5b34a474483cf132519d638487070de22f646a18993128e4284696464d853e10045bb8d290c93193438746138c3a2d541d2c64f09d60ffc32483a51a12184c3568387083e1c3c63d827d05a2095c49746138c9e0e94684861d0c2629444958035079e231485187088c27193c1d286490062184c0d4862707fe13ac1fc86410ab6107c3838701071e1c1433a894e8c271874320864f074a34240d486490c4e13ac1fc803112e2184c56e8675852a3cfc33a8c730d77083c04143a58c92193c1d2862707fe13ac1fc841f0e1e1ca41c38beb0ca90e96324864f0c3a) (q (ReplayFast.packedGroup 6 0x1394131898104ae141443c400d801a02fc103400d87fe00347be8a44801b2a8c383815108c613941ff800d1706155420686b90382141427388f8815b0d7c0878269015a0f0413181511302095c3cf887d01820862056c35f021e09a41e08b93021e2a8c383846307fe00345ec84e504c62e0c0a88555081a260412b804710fa21e43ba80ad0bd20a6c2ae859b170a196c43f43c18196054422d87d486bf0f041af87bf130d0d7e1e080dd172609a408783c30502147c1af43eb87ba150c2a085c3098e2884211435f966229dc2768a9f03822254250870707ba14f41af8bb08787032c13243c197262a8c3848c530a3e3e6a1d6c61f0fb90e9e060809f19510e96142860d116222dc310852684d328341d28b9307fe00bc1348904874b043c5008b93021e0ffc48184e516d50e7630687dc86f70dec006438f89da2caa087c10f17350d8627284ed16650c8e75a8c96844319bc6c2837d04410ae6219902c821f0c8c3a0810f06c20c8c5c9839d050200fc81f83ff083e1c243878c5318f60e3c15c80d9126a385c16ec39b03d21e6215cc3ff083e1c24629840f00b60b7428c83bd057222ac3e9809707490b761ff841f0e0e1c043848c5303be158416e85ca874b0fcc41a83a5088a10f42218ccf05f20fb4466849b06b623f21d2c3bd1a1a12ba1c7c2630f3e21e406c840f05720e3a1cecb9306460d84087903f04c60ffc12b841f0f3e21e4384870f01b2314c63d840f05720a041c7c79f10ca0b4404b838f10050ae61f9843d0886125415c438f877a14641aa8564821f0c8c087836086f716142608e18821f043c4c5436b8942263a087c26304ae0dac08783cd1d95043e0d484e104f62f1c4038c710a32110c17c810e86d73414536436186462e4c1348b8b15461c246508c5306c109a62728b8a81e3016c207803f07e6030404f8ec10bce176c3b2826d03a609a407883ec86c33e6c70d848a8647092c191435f881a1ae2191c32314190d762c78fa718890c8e4c58263050e095c191435780aa10a21a1c3e11d990cfe1a68f4c821f21a4401834d06b63d32083cc63020e043a191c29910c90c360cb830c85eb032c17a424b87a2015401d8c4707c20f1464b8c6304960c8c212830315090c8e5e18be0861b2ffc67f43038b6a40da17ec8ab109a12fc45c42f587e63b3412e877f0ad50bae718810e85bb0f744054107984e041a16ac6031df50ae666783ec855f04146c4807e8547016c01f8bc7100e38f46ac42658a3e3e7a120c0d502d108fe7cd8e4d0009086e140851f0941082e14f86fa840f14140e287d283ff035c0b441a19a962db20bbc0db02d30a046754153850e14fc14f84090d1e17b45f685851c320c442c182410a6a012c1b586da828f33e41e04043881a010c64941439c321a6c2a440e9890e0eb2061c3f104ba15ac45440b98b7e1434223402b82a600ac320808109ee081a05bc18b034100ae01580e9052e39cc1fa80b9010219040188153028602dc23a81a3014631cc31180c31c423d1c35581690712209c44d8357119102de27b82971ce6178c3208389211e02dc27b8cbb0e221afc10081fd036e051c4ab81b91f8a24ca0a3c12b151e412c7e28a2e816f0a5c2f181770186383400980b6828702e45b6402b81d202e404080310286054c0158b97028e05bc0c58187138e039c7a38c79036e1464200838909ee32ec38886bf03fe04a408a891b1bda00e47108dbe822b00a408a41478172054c01880e9028600ac1058b9680570e2427b89ff1702062c65d84ad0e2200ac35f8aab18ba3d020a1c0b9010200c459384f70712050c0a3820b031605d44eb420b8342282a0dac4f703723a9465d41a1805e12b20a3ca1d160e167c34586bd1e8206dc0dc8ef31501050e1c484f713fe2e0456984ad1976008c388897f0d7e37b426e8f40822b0f3c78240e981720204320803101d2141c08a8153052e178c1fc8641028615bc1c488e7028e1fc40d088fd0c160a8c4c941a191560bd419f85f50cf236a20a1c641028600f4706838911ce0b5434f4177960e26848258a8082870a5c2f183f9034206d43bd820b028605dc0c48a8e84172bf44c9904b043629d20a1c4010742050c79984650d4e2a3a0dacbab13421a9c56441a195122e045bb8aed0eb60224232877d02871b843848cba822b054c0a180810c82141c07480b900622e5c20083890d66082c50a818f0c1620d447e81b5187e063c41a86290712239c3208cbb0fa640a438882dd05aa118435f8879117a068427a8201047e0c0c186811508be0bf447b420b8316310a0a9c08101722c9a0a1c0810c82141c07480b919e206c441a40b3834611d41fa8f2d014631cc06c8623016641aa05cc0b902860b1c275808102a5081e284836083af190428383608287050c3138081017213ac32080310a12075a0ecc70f0e0e1d24380859483af19041c386b2828702040a180b9058e0ffc32080311642075c1ce83870f8a02fc38f896c83af0fe416384eb0c82075c1ce838711ce1f1406c80370a9e0a546ea84a50aed075e16386410a0e0e741d34143817202040188143058e13ac0a9c6410a1219041b0414387fe13ac0a981d703b2050c4f641d99d42337a0ebc4eb02862c820a9c2c707fe13ac32080d702a6107c384868719be27b44d88627053e1f7c1bd87b082a727845228b2104fe) (ReplayFast.packedGroup 6 0x35346878245048e0f2c26b8f7304863a6c33385b118210826336867117960c7c1b241db89fe0f441048539027e2f5c6c681da841b0fbc27c83b6841318c402a84ff07a21abc64d85390b8a1174643420387de13e476640718aaa01c4651416981de05a40ffc0cb1e7d05a60b480ef03fe00c406181f1173d07fe0778169034e03bc0b4803102f704fc0bd41f1a10e0fc428086171b8a134c108875f0d5d069e1f8803b07a23b3412e852506ae113a0bdc3f107a23b3412e86af00aa11042918bc50792084c0bcc309185d05de50489c309ca1db20b4ca0d01de05ec0d3803102ee2e7c5b683f5018a05a428086171df62ba4553876508d206dc0bc417781de00c463f80ef0062069c0bd83f502ee00bc7828df71c89069e0bd8b6f034e2e4a0f7c40305bd069e07783ff034e05bc0ce83db0d0a0b2453641a7973e14046e28e5d096a27241f38cfb079a40920bdcb571726055c5c54177818a0f347ff858f081e176c3b28731108a33420b4c501018a04fc5e481a7177e371472e821f07220e5420788451d6a115a080cbd90d4604020a1c197203504de0cb817f15d5024e0498c03059502be20384e908c6234405787170a7e410a057c1c108c623440c787170e422f6438090430d7e37946a980af0992150c0fe804d0c560da41c140a583520292087c0cb034a04fc67e40f59b221992077c00716ad018e23184e50619010e0738039027e3bac6004007821e07c40038b70801b04ac55340078086001c08781f11726003458c84ed153e1c4435f80630e1e31ec145813680c73dac4a8400d8086018c00381f1001a043c5c980ef01ea0a2c58c8a9f0e1e31ec09bc257120d03d623a83f712c213b454f840f0e1e1c441f68c7b0d7e339414d8c45036e330c0c389431ce609c46f540ef81b2097c07a4043801a018c0f8810f172606a402180c1013e30540778af3156205ec3c640ef8a02030415e83f7074e1f4c20787650bb609b41f684731cfe1f7c25d88450f9d010e08781f1170a043c00381f1001a018c1fb828b12fa010c5b9823714bd01e612b887480c7001c0bb810f03e227f409b810f03e203bc5c9800714060ffc03c814302de0c3c04883cd0d1a31ec3a481690eca176c7ff8203053614cc3c082cd0df6018a0b4c3cd040a3ffc622853305361bec5b9414394060a6416e880e826f03bc5c983ff000e07c4006810f033a1cbc23a81cd1e7204dc4c28a0715621b640118191107e241425f87fa826f2fc400c8475033a3ce40e68a030a020ccc19889e50c7e0bf41358c4481df001c1204079857e3e2c37e4051850e3902003c1f1001a043c5c9800700a202fc1fb8d091922341c832816f04f602ec05f876f0ee203bc2768a9f0e1e1c4463d86bf081e01e2077c3ff15aa2c8423484e70dbd014600381f1021e2e4c02883ff0206240c5004051818a05a2003c00d000e34241fb81f1021e2e4c145805103d2137407a884d012e1fec0778137148a05d451c41379a120ffc09b841f0e0e1c445ec86bf1c322c847b08af0826f3424081c4ed163103be2aa840d1a2e0544230885b0432139c2768a9f0d721c1a028c007001a34240f8810f172604dc0288b2314ce02b45c34051806e39d423a81a31a3601446848103073207bc1be837506f2398413c80ef199e18547bb85c90cd1040e68481a3026e040c1ff862301de050c271841f0e1e1c1c3a48a6317b20ffc1bd8b828287068c23a83f70fea114425841378aaa3c0a003c1f1001a043c5c9800703fd03d60f484dd0f31001e030828b053205a43bc8269000e03d44e889b5140a11a40e1814281eb0ffc09b40078516067407a880f109a083c106820911360d34445831f0442299c5c38355000d09a614582690f7a081a134c16905320ffc0308269026f240c14587790eee0ffc16e8091101e1a343428205042a0844632884d11361fbc25c84bf06c60e0409b86dd11721aa42a18bcb0dca224c19e832f0aca070c10c42dd82fe2ba2134c16905320a2c07a884d041a08245ba828b0532226c0ce880f08ea0d341aa836f111622dc01c8c01087e1744253855283e307c45cd40ad89da02b211dc9290376249a0f8c0dd047607c43df892e83e300340f88b93047609a41ff833b0a3e04544d4426981ba1adc13482dc867700340f8823b07ee010c14287bf0a3e0daa11dc33b1726043c00680dd03e2342420481c120a6002c0008a9f0e121b0462984ed02a2147c47c885b050208ec762856506b620ea204cd09165107c60f8905b021e09920f8c1f10677037453642c98fe62bda0f8cb9301ba003408781f1204605a20f8c2c905322e7c14087ab0a0222ac19d884d040a0824106880f11360dbc62f80391b7e007463181f1114e0df425d88b88677070c57b42c9833a11d40e582990502203c3d580f5109a083c106889b05920d5419d834d116e224c630888a86df0d541a688b71116185417c42c985020a6474b851f079a22c44e4852f0a1e16ec22f8e5e81eb06dc04180f506de1b6445c84c305910dbe0db80830a0222ac25e82c998c6229a134c0dd0d6e097e1fb8e17034600540518e610c463884164830904be0e6413442c983de0dbc6dd82c88783101c234817507723d821afc53f182d0b261bc82c884d309ac164420782a20a6445840ad8bf227e2006cb9b021e0d7c5b58b9306be043c13480ad001a))) (q (ReplayFast.packedGroup 6 0x314027882b1b9200e402885db081e0adc0988bf91b02140430b84731b4a0e5431f866b063e0ce2074c043018a013c41580cb8b520142021c039008601c66848a0c808700e40218efd07ea014409885010c2e3bec6e7868514da0b245c9404380a216a45b78031173600e401880431a1209f4084404380a200e4684813100622e6c506851f04fa1404017888301ea1a14536819d040a0b243768b92807300e406580371c4e0144021804f0072032c41585a8808700e406580371c4e29b40218b6b00a216a40218b71080600e4065803702e60f3420e870918a6116c7cd40438072014409885a90aaa00dc065840302e60f3420e870f18f6010c74b90db2119010e01b80cb02e60f34206840300aa04fc0d28ad716920274128827b059a0b4414d837f043a089427f866118be05a201ccb6f0086372406280dd006200e479880e9219e282201cc04301ba00c46e480c500a201c47d880e9020203143b281d3009e103c3b385db1b9200e409f8f2f048a31ac086851b079504362a785150a7616dc7dc83ed0ada35e2080c177141501c60218dc9008b055c5c9404396de2e2c5068043008a00c45368b9d005e38ac55b8e6508720bbc34281010d1101165368403005e2e6c1438070808728340218031027e00e45ce804514d9010e13e8b9b0086042614c81511ac103ce306851f1169010e13e8151053201442d48555026219041fd813f007203cc0f980431a2e168400e8109040a085c10a8117021a0c7c5cd851f116622843f681ed1095045e6098427022e120422586310b9219aa084cdcb0a560422038c0711209010e02885a90aaa0fec0cc8d1708fa010a0b9c05502e505a670e8260826316b401885aa81d3037401883cd0bb6163c7ff8765056e36b2038c51f01d22f42028cb5700e2075477e80510c8204c403881d502d222a421e90870062030c75682f50326184480641d5826201c41f8825d0062069c09f817b0d5e102c191419387e21904269847e826301c40288081081637c403881ff00a201c40408031026237240c989b714120a7c3248f70832710046e481930cb229a20c9d0c5171504c66e48a71142243145c7404584fe0114800407182622d64038907700a204c40c9807082d30f440b4419385ea283c7568a6f218613c45c641698652024435741539f421cf41ee8d73083104c603882f500e241dc09889f302620144320832500e23ab4146802d1f462954303802d051a3a343298ea0826301c483b8130828b14cc6604131826201440388ead050228241e88317080626da098c05100e241dc01688811715049e20183ff1371024601d832680e32e6c038805107863424065864118760eb2038cb5700e22e6a03fc29f03b101c60388a0308b6081a038c2850441014602882f500a201c40658f3f1a12032c5c8861f073a2e8a038c05101963cfc5b7816900a234240ea80cb089a1f3413288e080a305a40288071142600c46e48a7308162d7425b807f16ba2e94768829f04fe242a03fc3cd198214cc5d2829f080609fc6e78ee50d1a1a1412a8c7b0e922f6416785870b0638645f683630a8e3d9a038cb5702d20144018807107e2097420580c3192e07c475a81a7027e1aba038ca0d00fe05a4028803100e2024203fca0d00a200c40b4807100fd02466e4809114be3b44384868716e60a7c74a890b000209ec046816f1e26050a048cdc9005e0244538811b85061472048c02f0506339a03fc40b1b920f346608a6d173a0a7c5b784ff156e37c42268b8b032610e441788bb0f9a085475b873105fe18d42d985e50cdd01c60b48051006201c46e490c114e2403c744407182d2015420583cd078a11740288cc1007204fc03f8247190e11640188c2109fe372467c8bc50b8a16cc31a8c111d6e19c47148590808b0f3414f8dcf180e1a141288bd900fe01145f6405196ae2e6c038816900a2284c0489077141102466e489b703b6102c64b85331422082c3a28c531f0501460b4811b00e201446e482370816080c53440518076024420583d1192e363429982370262049c028868d0e92082c1068bb6824f049c56841318eaa2e42048c03b08160f4464b8533046e0244028868d0e92076c105840b041a2e3a048c40b07a200ec0ed8091024f1a3c28c8761157d02461068ac280e32e6c5cf8a0d02d201c45b78b8b01223724536409188160a1c332868517b21a343a48c7b02a62e7431886ed0aaa049c2cd4071823601c424190db089a283c1418299114501c608d807114262dd455b845b1ba101c60b4848302360fec50684ff09060a1c038821f16dd01c62088d2f138a02444e7868d00e20dfc36a411b82362d5a001c181028a000c412411b82362e8c104811b050a05a409f80f3096e07cc5c884fd0261082608d8ba30906187c142860d19e9046e08d81691c1e13fc610813f00aa102c1e88c970d5e0f14123845d03b6321c5e28621041108de3068e65032e322c346868b07b20f746328bfd061e12447cd83cd0c75088628f82068237046c0b48237141e0a0c110423782d20a1408d822189fe04fc07984b703e604c60308299115604c43f7421f805e296c5ce411b8532054410f811b116240cc5b8421f8906116c1d24213878a33e4216420f88ca056e28f815a83ab13fc0658037183604fc61081a507c20f8c1f28225043e3a641ca81d50616) (q (ReplayFast.packedGroup 6 0x39147d18e47191a1a241e684e30a32180c3518c71156a0cb477d8191086632dc57a42298452011c8298b288453010c5ce822901620f346388b9f190a2ada114c53f00460fbc28083971a7e0f346388ab70afe0a3c57b82d5191902c60118fdc8083010c11480b1141a008c02089db04963c62020c02300860a4c120804121923c62020c16f032201040c58a988083153c1f88445008102c61148a0d17360a4c0588241046e169c72d42419dfe1a1457f8ba70fe629da020c041003a35e468584b2845308a450680b10482092e1c78b94848b0d845d44241838a11d46dc82368163010c058423b943e279c27589ee845308a45cd8293171606747d48237972613ac5cf4229846e08a41448a0e846f153c5c584751d3a0ff40588a0c8453283c53780231f4508960c7818315a9088601f8dd5052a153c8358d4118a1087e7e48fb909021cc42ff8d6a843b31147e48d6d108a01646b5421198c6117c23e81668413394c1a2401f803e2d5a103c29503b507360e680b483df063c057c1ef015d018e5ec8062803f007c4c541dd806226320e1cad50a26256a0b9c91f0a26245202bc40f00ae3bca0b1c1970007100c4cf800312b504c648f891b0262244a0aec031131d04c63068183217d041e190841f0e1232840828195205a124c306899e820b251c49f88d11295018e0e0806302610396279896281570e6c11d408d8a9e3e52001c7f303861a1438b8003011a33a400083471a75018e6208ed48083010469a831d05d5007e5b78063015627045b780630156007c2898d1f01c903d622a80fe81cb3fec4f1401f9a3e007c77981b7156e283459484f3017304ac61b40579e4a35b47e4401f9de60aac2418d1f01ea27340d884010afa007c02b8fb51735015e0f28041081e016c00e82290a2a33e402b83cb108a116418e8449075e336a00fc041081e016c05c801f18c603940b18c33079502e62418505038a0104207805b149214541e683cb1066106c13381070e1210cc1d88105063e1a1c3b188310fc620dc67789e7025e02e207ac05b1c923bcc114822b03ba03d40ae8f25173503d607380411b5639c418e40ab81ea02ac1038d4f080205cc52342079a9e081c148820903b629ba104c03f07e638040b78209041b10cc8168a6a8413120c28290af007e0fcc70081af02de35141488401100e0f3420d870919421ac45238a6b19d2180c537854f0aee169c17182d70bc208f41958bcb1e4e0f5452042079a9e00fc1f98e01033e29bc2a79021007e0fcc700816f148e120c857850514d60ae401f83f31c0205bc6a282910802201c1de83cd040e393c301846b0e11081e292854f0aee0be41718340840b27e466b8d24815703d40558d4f08022ca40b9c4f302e6379a101cdc11ca102ae6a780ab173507fe2008b411c9e1c2c3408f99159507c65a08c4b161102ae01f83f31c0205bc148854f015640842b78b29008e2adc6b28b92815702ac0edc03f0a9e35041f9840b1b62156423b8bf50b4102ae0238483038a02ac1e68807165235fc5c940ab808e100420d870717b205ac05540f594da28340118a5b01ea28340698b9b03b6065c67741db85261004342868717b21c246338f7105362e7c6cf85a705cd03d60ed80f51419076e5068a6d1736153c14983f108020a2477f86850d0e2f643848c671ee20a6c5cf83970b4e2f3a031c0631739069678e8e6880c7018c68f817b00b631d450682b5004607c4734818d03b2076c0d241f1856a31140f881ff15aa2c9c011818103b63cd45a241ff83c22c9a027c28f009d07c615a81d91d1907be30390be83b313941ff86850d0e1c04384838b06b902d61558fb5003602d207fc3ff09ca3bd2031cb6f14da2e740bd80ff03b2011c20181f11d1a0a343428bd918ce02ac14d81b703de018c5c941f1851a008c86a40ff81fe28320f7c5a50e9d07b6147830c83b713c430385ee83b303fc5368a0d1652008c0eac403219506965c98f35173d03fe6a780ff14da3fa459441939e6a2a1a07fc0ff032506660188af8832705ec5ce418980622caa0bdc031173505de5268031149d03fe57b80ff007e0fcc0bb8e01033e2b320bbc3f302ed03fe1f980ff02ee2cb20b0c2911d8e419c0b08c9282ef0a442aa8ec720ce058468b40ff825613cc0128a6d0fca0f34403843305de062407f8d2482e7157c3844169852e0fe470680a3007a06ba0abc47b20d504c6231904282470fe465f8dd2822f066c6af410da1ae1a72080c293047903d60118a5a8197147c0a880cb0ff2025c3cb40cb82a2147c42540c58aca158c28c83dd194e0eea054c4e519b10146054803907a2015402880c5019502461e88055192e397c7e7834280a300e40288031081a04c464b858b01ea103464b853700aa0f4464d853905ea00ec12582991e2a13fc6978d8d08ba137c0d98e99190e135445280910246090c84240f587a2015409f8c99012214e47738cad081a325c29b82f504960a6478a8cd304c213fc26f908506360814121812281d3102c2ac40a980720f4402a805107de421c6fc87611d9a110c21e80e90ad604c42d485010c2e37142b48523076a134c10880a9193230b4048866a81d300e41f78ecd087a110c8438552818b0fc40d3825d027e05ec2918c9908162f1464b404f99160f74186403980722d5a021c3ff03dd00e607480430576) (ReplayFast.packedGroup 6 0x8247438ad50e121c2c37886811b1605f454d410d808e0f3c03d8c4b0b3a416458387090e1622bc5644011808e00341e7810d002201ec82c8ac51832080a086c10d008e0f3c0b98c4b0b3a416458287090e161bc4340817d00f62b1a0bec03d197105ce086817d167505c600680e101c605841e7817102e606140ce8191165906761e78c19165a312c57d419180f62aea0c2c3cf168e01ec6258e51159e4124585417b879e2cac03d8ab882e7003407080e302c205c41e7817303fe0fe414b817b1a32295c21c8d8b168a1bd4205854f0b4e2ff48108a8d1b7905ee54c8c4b0a9e4084548417380520f3c77b83a9075610cc28c817307f20a5c60c801109e61f94094854f1f8203a42bc8d790e9a1e9a008c403002105ce0f88b411cde06dc7284171821a0f3c5fd86f30e1616745964161825e033c1d18123173504be1e78f0717f50436201808700520f3c1d08e891b863ba408a8709090a314c1188f7e81c729dc07180e1001a043402383cf214a2cc2071c00d01c204340718baf14ee102c14b83f9079e0e8c598854f20d6408457f904b1c0a06e427b8abf0c662ecc0948fc10a221682089c46120d5043606783a301c6048c5d740e3879e3edc5fd8f0714f5038600683cf01c228347f08bdd01c6347c0868031165606945ca410d801a038450680e3079e00c45ee8d1f056a3f841d18c4503c23d5434c825b09cd038e7f080fa81c303840b0800d0746044c08680e317420f3c2008e6b16560f3c76b904f025e1c24343880515f104be7438b9481c7038c5c6411381c205840068a0f01c70e8c08640e1801a3f940708a108023011c0438029079e0e8420e8f0503922a2c384870704b2094c11686f117b2004465a85c7022605ca070c00d079e2f740b0800d141203842008029079e0e844db89e3141e021c02384f300f6393c72887e50e121c1c0de812f0de22f641d485c7086a0a6c15080e321a5038620089b7005205f45058047010e07cc1e783a1083a3c140e48a8b0e121c1c033825904a608b43788bd90ce605c465a85c701c205ce6268de882e3270c61089d282c300347f08fd91421053e01f854f052a08845fc8d410cbe16820a6c8e50d0e1c243468c6518e2332c1e685191d1503f62058221040d00360068b56811f30a41e2400d801a262a02ec963095a2642020c3ff1341007e48781731241003600f8041001a01745bc840d011e0fdc14882ad1a0615540b0906719263b1c7478499093e36948158bcb05fe165c178824d0681023e1fb80fc80bb023c07d840d029a00c460e83f3052215548338c931d8e402c02e8499093e40ac1258340829b0fcc07ec1ab20cd03ee0188b8c811f35ec0478c1d07e635ec20682910aaa05848338c931d8e39cc805849d0932127c8158d6d179601740a4816b051607d4428408f9a9e0fcc20680310522340c0b08c931d8e08ac2ff808f15662bfc53480fd1661023e7388d39066a14a40a785d50f4d003602089c10019017617c8443217500966388ccb1ce60f3428c827b1fa10036020801f00ba023c2cc8b6b14be3ff46888b7116322a9c0068025052e100c07d81a318e6188c0db8ec30cf903ee2018ae91c061b2c349408f96d6415452f8d110292344458c800d004e2dcc5538291011e2ba40d1828b030e1f82047c047080605c470180df0d261a54629806d0d0208bc07d4083807a033c7d5405d811e01740418a6d008e414c5c9405d811e01745c78a691ec627e43838bd91db62e22047c40b1716186c2378e9d01062e7404783cd178e201c2219018811f3a24385868114da3e6455b4083807e28f45944019900e0fcc0d18f490e2a1bfc7308c250032134202ecd4f164901060bd804100622dc40208a0d010605ec02e8ec3011e2c7c5b683ff09da061202ec01f00822834041817b16d60ad4622808f0586078c1e9869d0a72163c02e845916323b0c0c8814d08de0a9427b8e8f0aa62dd42c485df0565053615a8c450b1e11640a6803102a2116c47a4191830a13dc79a8b74830b008c114417b8082020c00f8a0d1a3e05ec5c583ef03222ca457b8fd5172505ee6578b8a81072dbc5068041003e29b40418b8b00622e6c023840302f60f346388b29156e12a4637818517261a1c6b48709036e3efc3768b9e82f70a3467b8b28810705ec5c588bf14da3a343428bd9051a10342018cb5036e06b41e68c7117262adc3a88af708ea06740e58083042238d20d6c28d2001064623a90ac8163103c7798f251ada2fe202bc6170b4e0232020cb6f0082007c0588057173502e620082c0816302c40c881ad1de6347c0db8237168609041e68c7117762b3427680b88483008c5dd83ff09da08a211bc5131a3e2ca20d6c40f08de3a7476b855b07de3bcc27c8cd103c206b42c783cd1fae2e720d6c46f07de11642678e15095637cc66581ac8323347c508851313c502c605881911412347c02b8f31004609147cb8f1883232e34207805b1de63ed47e485151e7902c65c785131a3e2c92020c01f008202c45c58efd173502c65368a0d171602c40c88b9c84530a3462c4191881614fc7eb83cd18e22adc594828d030a1d4c28c84f9065902c6237840b09fa0fbc2ad80b1079a13e466884ab1be60cb2058c4030161010600f804114da28345c5804304522e5c0c88023051e43247d141918a7e008c1f7828f11ca)))) (q (q (ReplayFast.packedGroup 6 0xce14883f902d201a400b907b02de153c01889c1006602f2034cd9f05ae01a205ec09f00ba02d481480bb92722574625896c816b1184770409f92ca25544cc893113360e240da405d92de24ec625895e80670fe414883a30b4e3f0404680690b9a08ac296401d800603b4007800d0362273400e8033013e034c02e8f350c3e1b0c3c7405d87460e8474f805d12a5027e007891d001a0e8c1fd80ed001e0f6c04f868b1d3e2ff479a90ad08c2258c28b898710122e7a04fc3a30742070c02ec9630a2e164c4c34033803a191c14989cd036200cc1448f5a80670a4c018801d139a104c1558f251f6a420c5e5801b017a07940f189d504860c2c019802f00ba3a7a019c5a70726183c2b98c2305c9007600e8033002b005448f4033805e19dc4cb895b12d611942798e81026610044d68f35135500764e681b1003a254c5ee8919121e312c48a401d85260e8c20982ab1e4a3ed4841801d0036005c05e81e503c6275418580331226045c609831c806700c43ac83db08661a1c18e87091d121cb2001c00301da3444006800f01da000c0198f5d0cf604aa019c00301da3444019408f82fe254a019c0ed001e0034019808e813b0a2c65e408f801a003c0768171123a0e8c5ee80c9016a2632041c40b011d00ce2298916802b0a2c7b28bfb12421bdc79a8c651ade248a001c003024603b4007800d006602ec0cd8015132e0a2c28f80cf0522357c04e80a31332004c00b83e107ca3d946fa8273079a1cdc14d83c70e0632c200ac09f033600541488d5f010603d42728463024e253428f81ea824f118c30683a1024e06540ad41278a7e118c492905d0bd21cda07ac9a1128e14fc14587d6802b267c148846309ca066c0678083013a028c4a5801500260f841f181951d4612340b383cd0e2e06dc1e2870101e902ee4ca80bb133e256c27289c1052224dc04186b5129500ce0768003019e00cc0cd81d114f200546a3410d9e6a266c304817c8067003c091800d01da000c4c380330177183414880830176251410789588177060c0ca893c80670e8c28b895b006641144a54003824603b4007800d02f6000c0b9810d0176246c09384e50c8e3dd448f410da09e03b205dc3a308a6145c5ee4003801a003c076812302f605cc05d891d08a62c0400189368177003400780ed024605ec0b9813107460fec1d080a702c6247c489891b0112043418c80bb06d9058e091800f001a03b422985c0826305ec09880c908a6058c49b417b9232114c4cb417382f634dc0b9417d8516363a0bdc0c902e70e8c095851708a6191a0b0c4e50d69048e0768161019e00341d1812282c3003c00680ed02c23d7409581cd02f605cc1d180b585263c947da80b50036090c4ea8be51e1e3c420bdc91705f62f720b9c953021a2f7448c890f20c6246a0b0c00f001a03b40b081719eba00320b0c0c902572f7448b4117923200cc488410d83062e62076c00f12e5038e205846f08b210c407684d903ce136a039cc73002e342c036c6bb1ced0046060840f20721d92007cb57001e270400840678a3e1592008c00f002202c4006800f00ce01b40398a0f079e2e5444e87090d0e062c1ed407381c63f8450d406d80da347c595406d9fc2347406489e880cf00340398067001e0f3c77981e1021a045c549806c822f04345074073801e004421d806703e600341e78073021b00a41e78fe10a26284479a858d19c6288a039c9db141e01b6819869880cf003c0068ed716563f844f4400f80220034086811700ce003c03982971ce60f3c535889d0e121c2c036868114623774004812b1f7901ce7318a46801f0434148800d0022043408b80671ce601cc0b0807302560f3c007889d0e121c2c03686811bba00247de400f879e003c53f41619466038c5174073852205845234067822e0434008800d079e011c03982971ce6019c82c8ab502562a2a033c2971ce6398c54c80470806021c1e783a100ce1072039c117021a00440068171052239cc02383cf20b200a40b9812b1f3238143f2867f09c61bc41d484330fea01cc5824173808e0f3c82c8073158d05c6008810d05222ca40b0c3f703523a4208bc0111dfa0034008810d022e058423783f70816324c538412f9f6e29ba08bc0111dfa0434148800d0022043408b8d11002239cc23783f7001a3ebc01483cf025e0ea42198b2d157604ac70287e506e22bea097c4030dde1be43798bd90d061c2c65a8ddf1df22cb208bcfd9052239cc6889093151504360068fe5141903860188a10802303844e0801081c7147c2e7401181c604340088031001a0e8c08b821900520f3c7858a7c822f00341e78029074600c410c83ab0de61c2c7c7819281c70434008803101c2003409780e302f6045c01883cf033200cc55c40e3a08a05c40718031079e06646258b2a825f04bc0064171808e0f3c0e283b3208e1c2438588af02d50436008800d14d200c40978b8c81c7100c01483cf1cde06dc3198cb502521a4c5888f4a80e7100c1e7851f17f601cc37786f317b21c2c78b401181c60384006801114e204340b883cf148e01ec515417182c20a5c1fc810d007a306483d816f080200a41e783a1149613cc72787090de20eac28c8a3f194211947098e4282c33f64537410d879e4114014840119e63ba2008c0e301c200341e7804702c205c4008810d167a) (q (ReplayFast.packedGroup 6 0x2e3c13f83cf1b2a07cc014803111ca1a1400a8bd518422bec0c0846504ae11b46d18521012618bc02483128057003c00fc029079e046a00ec6870e122e5c7438b8e802b2e3c6ca8aba8027265449a899d12b205844a44003803a007c1fb80ed002a068c833800d001e03b4001801d002a007c1fb81a3052238040518021002e258c0158013131a0a2c28f803d1d3e352c27681de807b3edc28f8f011341004e1fb81a31c020a444b180131ce60e8c4c6803d09f61bfc3fa861507a6020a01ec991128a147c374402b88ea0e8c77e8db91b3e0b5c0158990803f007c00a801d000603b4007800d081a11d41568555192600f40698969123a00c41d1815103160f6c343892f134a1c24201851f1f7e1e2c4d484a30d9a1f44276899c807b0ab402d8fcd12d224740c583db0d0e1c247e5401f801a003c02e80ed0006007400a8963007a11d405882931b72034c034807b1242246c491823b0382189c65d804f0e1e05bc00f8729183e047c1a887ae80f701a403d89a100ee26ba03dc3a3016e0d62034c90f127202dc49d405d803a003c0068efd007b26346158916803f062c0c38910802b007400180ed001e005400f803d12a627041fb896902ea24d40dc840d055a15541488c9304ea11841958159082e1c347e5403d803e00744778014803f003400780ed0006007400a801f007a254a027ccbb198a13ba01ec9c1052239cc4b1892f131e25140968988803f003400780ed0006007400a89530816007c4b1898f13820a44739817507ee251406f898d081611bc145851f03be1ba46a484e3132210cc07180338956185466d401f88de41aa00ac003001e003400f8015123a023c1ed86850066256449a85eb1339005601e801f01da003c006804f0c8e00c400a404f87463b0c5ee403d801a003c0768003003a007c01e804f1242247c3238fb6809f0e8c5ee8c2b0a2d00f677e8293008607a4069803d1226245448d890f02ea11a40dd84ed009e0ee43ca879303fa12941a9879a807b023c1ed8685006601744ae803d12ad01761d1858103422f72019c92915aa17644b3401f800603b4007800d003e00cc02d891d011e0f6c34286870e021c244b4899d13762562019c3a31d8600c400a86771349007e006800f01da000c00e8033014e0e84058801f00d201744ae89ab1342167c33b83ff09da1a141e687011f0e163a034c08512da2b544b58967080214fc2348db71da500f62768401005e023c78c4033803a03b41558fc701da003c0538003003e00342ed898d0cee3a7c28980c6803b003c4c38033003a000c076800f001a01a403d89c1007a25a4018892f080602aa03dc00d001e03b4001801d006601a44b4847b082200c479a8c930c3e02240af807b0062183404c409f8806322204cc3a30a3e05443ec8099107901ee01883a312963b0c03d408980623cd430f89691382067c79a84f3031e0224306850b107102260c78e6f036e00c41d189370806027a034c033003a000c076800f001a27044b180690112010c01e80ab9bce041c38484391942041201ec03d01ce067c70083e31cda384408c408980d2003400780ed000600740198963138202ac044894d1d3e01ea044c9390806063c73781b71d3e0222055c069001a003c0768003003a00cc4b180ab015e0e8c4a284390a2e13cc10240af80f63edc4a540ab92c627040c78e6f036e10041d1809f9d8602262798e4f0e121c4465086f10d7e07ec0948f4b086634941d48937000239ea034c00d001e03b4001801d0066258c4e082970ade057c14b856f07f2153c81080690e5a40b44d04069808626740348934808341b41fc854f02be24fc8108439205a259a019c00f130e007400180ed001e003401983a3008200c42aa83fb17ce25a4044891b123e07bc4874089805e075449a406980c63f9a020c963006601044908f7b1271010648b84011de100ce1d1803309e60104018841507f6324c230891d03da2692020c03300820aac053801f1d623bcc0ec81e11342144c4cf404185563ed400d8fcd00d2100402040698066063c7da8033081e01a41e68cf880d313cc20d87090d0e0f6c48b4033855624540cb8ef303c201a200ec00f000603b4006801d0112265401989c1017625a449a8eef12ae02bc4ad408980660a444e080bb0742261c4ac8031134e0fe419089691e6640a404485a71dde2a1a044c0890062010c3708eec806702ec0d88033009f034c0f487830156259c4ab81b9126500ce05d8033014e269485c8321009e247202ec1c30a2616044cf403380623c94195805d0066259404f895480670f3419580330e4a0aac1908069017a26841ff835c817b0c841e682ab0802027c1ae8956813f352c2c0864680d324544b381d907b50176019870900ba259444e899280bb0c847438f9d083500ce34386b107b6244c48d8f2712290076007800301da003400e803307463b0c4e0909105220e8c034861f00ba0544086828b01e5017605d809f05d201743038f8f0e121c3c383871119421bc43948bd90d7e124c680854d1b162b5449383891aa6080409a865680d33cd403440bb844a25940ba895480d327044c380bb07423de44a9403381da007414889c10006003c00680310a9e0fe40b48069002e08ac83d816f006602f404f80b5001a003c74f9029132102f61fc83a30b4e3f0404685cd0a59) (ReplayFast.packedGroup 6 0x11d46e285ab010200145c34017800200341638e231af2036400b80a4802700040068257058e0a54050854f0062004c2f384e1007e08cc06c816f042a085c0ed801b1d960f348458433003e40b457f8def157d007e3568bba8037000400682c701b2098c12b801b079a29dc106908a803700c40218d4105f2006c00f8a2d05de09f4032401f8152139485f83490911006e7f68a2e802700040068257004e0004761801a800b095c0098a2914c2299c177827d070e189c27582d10da21b4c3608723000a38b432a401b9956297a008c003052a00c4000800d058e103c841801100b2053c024401180060044207906b052a420c02d83f90062000400682c704ae098c00d822101fa3ee428281c50a76218c1e5842b090217c42ff887b068e21aa00dc01b1d8600040188a89001a095c00882c7003e0a6c13e8f6c80370fe414a854f00621a7407490210a2a35e2007c2c704ae098c3cf40039736000c000800d001e283200ac1e902d61e42007c0311b9e1a145ec8d431739000e00a8a0d14da153c0188001001a0b1c207805b1b62095c001847308e2381c2ba827b11ca1a3463d82cd05360872001c031000631fc2a7840f1b6200c4000800d058e003c1e68cf91ffe163c2158ff1080a087a007c001001e003200ac015000227f200ac03100022e0c0118001001a3b0c08d401384fa3892007c02320e1000e000800d058e0a7408840019eba0004201841d0e121bc45fd8003001e0772001c00f0026263a000c001001e0054001400f801e3b2400d401d87ee324a00dc00f0f7e000400d800e8027000c009821b0039004e0008003058e0374009892e803b00044c68013801e0004009401b858e42c200ac2c719d9004e1e78ff3058e037409740018052000400e801300060b1c00a80d90746153c14a8083207a02cc7878d78802b103c0098003058e0004200801d00620a5402c8bf9016614642d08cf9079a4142009c05d003a00040d48003058e10041fc80310746153c14a801b1baa407c15e8c730042005c13b906906e60b1475b8309002601b42198ee9079a3f3c1e4401384ee35e46858d62800300544c3803d0006007400a806900020c8402f89f90e1e31ec16380d9002a0fe414a903d014641a40d7829b1cfa0102000c01d000600f4034901d00020f3416380150062153c14a801b0026066c6ea8c73002e09dc83483311d6e0f1c1e483e708aa059c0db804b0e0e2f643808e1901fe24ca025c01515462672009d01d002a004a000c401002a0e8420e87090e1e1c1c3788c7b17b2362c4a3892508c6021c14f8e950bd238642338001009a012c2a281c71dd210dc21a85af04fa0c443714069800600f400a805d064227e43878c7b058e005400f829b1cfa258a02ec01100390126605869c807b102c001801d007a012400a805d00bf0b1c06c8bd2809300f4205801d002a012402ec987002a03940af89f90e1232844a281130919012600a89871eba005401e80e513f21c24650801d1db202ec200801d07f2153c05a848f0c0601ec01a86a480370a5400d403d803a3d7400a901d130e100420e87090de2362c4a2401d803a00a600a815c8037153c00d805f04ee376c767401d9eba00540018e890e121a1c6e78916802b0054024803d003a003c1638029079e017403480d900e60eac28c808387ea153c14a903d00f602cc685407b8a9e4102039c3cf0062156c3798bb90e1605dc44e8a8080d300c4024805d0086005400e8029079e1074774870908661bc40d483f50a9e0a546ea82bd00e6159a02ecefd0039012600a840f003a003c16383a300220a545fc8e730166168400b805b081e00c41e98212802b0054070803d807a003c02e801c807b00f40078015009100f6007801d007a01761638401022a146402cc54f052a15d201ec00f0802045428c801d058e00f413d854f0ae900f61e78e890e161a043878c7b0e121b04358802908023ba400a800f058e095c7b6829b0bb600f406d401d801e09f400e8059006201742018a7080bb003c1e78031083a1c2c3408b6714e1016600e800f1fe629a40078401079e00a47748e890e1e31ec7f9801d002a0b1c21c805900ba0a540508a2a80bb3c8c4d84059879e003c01484011dd210e47f9801d002a012480e8a2a80933fcc4db401d803a01240188b8e8093003c024801d079e00c45968c6909e61c3c3888c7b0d7e013e1c28d3c8093007400a801101c1007e20785db188a036c14a906b1ada08f200ec3cf001e3a243878c7b0802045428c801f0092103c018854f009e0fe414a906b0af2016400e8c4502ca08f202cc5f300b6103c2d0848108560162027c2c701b60922024c3cf0052003c00a84011dd23a2438486b10d821c3c63d870b0d0200f6219805b081e095c64e806b05a23db4005800902520a6c11a87350bb631146ce82ed01f20d3419b80c1036e042c0aa89be803f0f3c0078029003e00ae744870b0d021c3c63d87090d821ac4200805b04ae38dc64e82d11eda002c004829b046a3f34622834d066e37ec56a401f879e3a243878c7b00b6360a00ec29b191d0056007827f0056005431683ff00623bf45cb4015801e005400f803104fe2e3c1e78d95062a29c200ac02b002a003c13f83cf006200744724015801e00c400a801f171e007c1e7825b16590056015808b001e0b1c088829b0062))) (q (q (ReplayFast.packedGroup 6 0x6cc4e2812107be20a440e806f04de0d2c408400f8a62187c79a80148013000c01890770001000e007800100060fbc01d83d100aa37e48438ecd04ba030c008854b087a148c8068611002e014406b801300121abc75a8e5f02f2024200bc25d0a46030c76680d100121abc17082d90aed00261e8803b0012005c17b811d060214ec04840179cbe00a4605401387de102c2f8821307da17f400c4011881e00f4524400f800241dc001400999f238e456c4007850e0022001c00100760f440018a49004a001c59880071762000c003800f171202b453b400f802e2d4c003c003002e009400083d10076001c045800f0186292406b400f801e001c01280170006004459d80b9162a0d844814007800600041e8803b1492000400780070186009400b80d700762fdc0078007000200944548003086640b459c4007804a005c001801100020f4459d89eb162a2d1c1b08e0b0b5227e4003807f1499003e001800107a200ec0098a4900020f441f88d210a4a148c0128055007622a4061801701ae0d5c2de8003001e0f9c021802108660fa4279841f0e1232847ac8dd5052a05bc81684930046180c2d580270ade2bd2013cdd5055e06bc19983670cc61802011c493106a180c04b8f088043000c01285048027000c01284f3002e16a40eb80ee801f0f444038bc700aa325c1e28eb5001d000e012801100422e34010802500222cac010802500222e840098003004300041e8805508160f1422c80268007009400080030022283a00bc001004600840008023002d00861e883f11a42149429180c3115201541f4803b05260d5c01085bd1cbe309c64c82d305c204042fa808c804700041e8805508160f1422c8027004a00445d0802300020f4402a840b078a11640128011004e2e32011c02300020f4402a840b078a11640128011004e2caa011c0130045009e1f881a708f21a42011c025002200041e8805508160f1422c8023004e2a5450740298602052a013c00107a2008c69083f1141d009600083d100aa00ec02880d100a632b46938307060a02446058bc5176a2a12011c3d1019a2f1c2b58806802300442ad80170001008628a82a71815005e02a83d10076311c1f08c97028e0f1200ac05507a23552008c011171e00445968015051a0054004ce850d0e1c24279841f07ae0f640044015802200040018a1080232e2c7fd80108027100483a401185160004001800d13f21c246298f80801f309c64c400d8e3a2822004c00100763a140c6813880070f4402a840b078a116464b83f3178e201c28785d30ab216f2000c98b00022dbc0018001001a00540a086890d021a145ec868d18f60a1c00982c700120354007801714d900260078001001a000c008802107de005414380230282053472286870ca61c24301842109c63bec0018001001a050434486810d0a2f5434686c5050e008c72283ff07ae004c1638257180e3684035829b001600246228111046a06dc5818dd71589008600880150006000400681410d121a043428bd5050e008c72283ff081e004c1638257180e181414d8009188a044409281b7174e3aec581401180b6004400a83cd0b1e103c0078013000200341638257180e0a6c62281110e6a2b940e983ef08be211412740118002003412b8015180e0a6c0098001001a0b1c0888011171500560098a0c801f004c000800d058e036c001855b04c6095c00785a9081a1554624802107de3a747478475002900860098001001a0b1c06d80030ab6003c2d48c49050229b45c58b290026100c7718a0c802700a400980210002003412b8025004e32ac1e6855518e215447818ab7172637bc57b4013802629b2010c021002600040068257004e32ac5364021879a201c5e385d3004a0fcc000800d0006156c12b83030aa611845c58003000200341408bc70a32183409d833f0041004e009802980022dba00fc285003d004e02d83f3004a1034000800d00060b1c2ad826304ae0a8c1e68281004e00a415f882b192627944228d6d012a36cc67082f319f6089c04b85ad088618541de84af0a32138c11c8013084100a60018001001a0a042ad82a3079a095c0788b29000200341c28cc917150096001855b0002003416385a9004a00a45ce800300020034163855b04c6095c0a8887d1e8a0862014c029004a000c2ad8001001a0b1c2d48257001e03640d484e104f62e747128a6c804b0094001855b0002003416385a9005500f67ff8213181a3f32012c0291a0a000c2ad8001001a0b1c2d48263001e0a8c1e68b9d004a3a240a487090e1e1c2c3608c7b0d02095c3f38281004e327443282d10016025c0fc8235100603dc54c4029805200040068003173a095c7a28a6c8053000c2ad8001001a0b1c2d4802900570f4c76182c704c601e2014c0030ab6000400682c70b5203c41318257005214140e288788053000c2ad82a3079a000400680f100522e3c1408027005500a6001855b05460f34000800d058e16a4007825704c603c41408865012e200c0148401173900a60018001001a0a0402d8f6d05363f341124021850208fa00fcf7d0037063c39e401784ae38fc1bf80270806011c65a82231f45000e001898a80271b1c3884011808a2832002c10316d9000e5cd80030022004c77e8001001a0b1c82b82950a9e15d478780a107f200c400b81a30166) (ReplayFast.packedGroup 6 0x107c38886bf172e07041e08f6915f641b455d4017801200c46994015801200c45ad4011801a003c20180150022007c01790cb002e2d4a00fc011002a00340078403000600b400b90cb1695004600a800d001e07cc201801f038a107c3878c7b0022100c0f981c5083e1c1c5a9806316a9007e007800d002a008c14f84031716007c6f3402393e600241fc854f20422d4c7778ade803f1c3c63d8e7c802f430c6e7827f0d1a1a1463d8bd9002d0056007800d003a07cc20190c9083e1c3c63d8b5700230a7c73e400583e600240018004801b00340078403002a00d4008801ba1962e2a00ac00d002200241fa800f00ae3bf45c98077173d0046004801f00010036006800f0806000c01690cb16d6003c0f9800900060044002cefd000900460168636801b000c0068000801f2ca401180a7002200540078003000200e40688bdd079a2e2c5c9805508c613946568eb9156d003e00a8003000200e40688403001e009428187d3005a3c640b78027027e06fc00d40278006050a012c00f005a0092007c003001e2daa012c003000200e400485a701a2100c7d18f1904f6396409b8143039e357200ac025005e00545cf86251725009601680150c6e000c126401580120fd4001800100ae00e2008c003000200e406880230806029c00e802500222f741cf83cd1716303c02a8cad156d0046012802d0806004400a8746804b000c00080390012169c0048003000200e414980d10551008e59480010012000c01c801f8bc6283200ecefd0011004e0708008801b429c004cb9b002600047f78a6d0012003400980a701160b1c000805101ae0a1c0018108802f0a7c70c81f7059d00365ab8009002619dc20184530a3e395c74686850d0e1c043848b291f7e00341e6800100aa100c8648b9f17262e742d281c1081a326c2658c94801b2e7c79a8b9c8017000c52f40098012004c506801700023fbc0018023003a002c529800d14ed002e00b801f00462a7c38387091942314c36087010de2387c28f88d100150076000801700a23fbc00f8023153e1c243788e1f0866314c28f83f7051615943018f5303d229b454f87090a3e314c2b286c1006a414c652801c80470004010c0511651007e00b800100a23fbc0018b65167229f4140821b1776007c0068ba6803f155453e8b391e0607a45818dc102ea032a00ec0030382032a00bc00302a2005a00dcf210001002e829800b051602741f5806680330b1c00e401380062dba007c4e516d90036279801e8013003400780dd000201440048b57171629b400c8b28801f0034004800700220004028800f017e2d5c009800314be00662018f7c801f000401b800f079a0154205807d078e091c5f1400f80220064145800100a2003c00d401d80a2004a00dc60d031e054a00cc0030002014458c400d800605440068a0d002f147c00080cd05221ea200ac00318f9003650680090022003400780030002018400a8709002e107a006c0110006054400080cd058e00543848019079a043c006401980060004030841d002f100c3ae40158c1a000c629845b05161592008c00316d5003600083cd18ee0032007c003193d0036001800100c2116c553828b032a0bbc40c8889013637f2004c46f0012104400e8a0c80130024006800f173a0fdc237801101ba102c00b8019002a0a2c28f835f03be10cc27184f701d2334407184ab1e8629ca00ac00105163edc00a83cd0289006610d8a46802f2c3c000828b00aa102c29f83f708de147c7db809d03be0f3439d84e309ee0f143798b5d08b2387c2198032802b100414f820b0e961d2436b869b0e1e0b3c03a8e188027000c58c40118002102c008871b00060a2c0098a5f00020a7c00a83cd1982339429986cf0e06082a00ace890e1e31ec67240138006139c2508a448023000c5a7400f801a284400380dd136e086c4f9400d80023fac506400980e20002003c9fd0007004c0068011000613cc0078dcf04fe1a343458c7b0d7a013a001c00300620004004800700a22caa006c003000e0004018800f1c16283a003c00d0002002402880110026001c594401380122d5a008c001000600c483b8b8a801b0054000800f0012014470589e3002200040078e0b001201444f1800300260054140803120ee003400d40158002000c018800f20ee382c5044013800200240078e0b13e500467be89f2801f000c000840d192e14dc1e8800900a200c401d877f1ab60fcc06b4009800237b40088003006229bc0048403002641d4001800f00220622007c0090026120c008808b0002000c018803b01a20f4402a840d1a4e35c402980eb195a0e341788ac1001e0ce419883770366325416d84c48027000c018800120ee004407d80028023004400083d1001200ec1459035032e1834346868b18ca2ff40624011802200040018ded006241dc53440118002000c018907700120a342018011164a3f6c34387091f7e107c5c88001000600c483b8f350389004683b83d100aa00ec0688053195a35c4693838d18ee003c1a782db099900260008dff000600c45078009002200045048ded13c6027c4db4011800600c40008741141e00040688d27000600c41e8855700aa35c429c8bd7007603ac09e82b1081a325c29b8f1507c6004c004800f071a1d046568dcd1936282430680108027073c198816c8023)) (q (ReplayFast.packedGroup 3 0x1c00d8401001e001400082c700a200748648902800f00041638020800b001400080090d422832002c00d14d9000e003800b001e1004002800312050016005800f000e100400289028017000400c800e800f000400480070d42002a007c00d000201842ee400b801a002a001c0032129003600980170022003400781f30806002401881c5002a107c38886bf171e2e5c0e08c568027004c00b8011001a003c201800900622d6c00f89028027005c008800f001200c4009840b171e3bbc0ab8afa803f002401883be802f007c00e8011001a003c20180171206005200fc01d002200340078403001200c400a8013002e) (ReplayFast.packedGroup 0 0x240188b9d0802003c0018005005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24111 : (runProg 6 (evenMask 217) (s24111,get4 s24111 0) p24111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h30 h38 h44 h52 h56 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6637 u44 44) u52 52) u108 108) u116 116)
  have u89 := (R (R (R (R Z6638 u44 44) u52 52) u108 108) u116 116)
  have u59 := (R (R (R (R Z6639 u44 44) u52 52) u108 108) u116 116)
  have u123 := (R (R (R (R Z6640 u44 44) u52 52) u108 108) u116 116)
  have u40 := (R (R (R (R (R Z7799 u44 44) u52 52) u104 104) u108 108) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s24111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5081,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z803 u8 8),(R (R Z6997 u52 52) u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u40 (R u37 Z1961 37) 40),Z3155⟩,⟨⟨Z192,Z5431,Z192,Z192⟩,⟨(R u18 Z1108 18),Z7165,(R u18 Z1108 18),(R u18 Z1108 18)⟩,Z2325,Z3353⟩,⟨⟨Z484,Z5850,Z484,Z484⟩,⟨(R u91 Z1380 91),Z7385,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2477,Z3666⟩,⟨⟨Z680,(R (R Z6844 u52 52) u116 116),Z680,Z680⟩,⟨(R u30 Z1617 30),Z7761,(R u30 Z1617 30),(R u30 Z1617 30)⟩,(R Z2827 u56 56),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨Z35,(R Z5134 u56 56),Z35,Z35⟩,⟨Z826,(R (R Z7031 u52 52) u116 116),Z826,Z826⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R Z3209 u94 94)⟩,⟨⟨(R Z296 u69 69),Z5475,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1167,(R (R Z7234 u52 52) u116 116),Z1167,Z1167⟩,Z2368,Z3413⟩,⟨⟨(R u91 Z554 91),Z6729,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z7451,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2562 u52 52),Z3749⟩,⟨⟨Z704,Z6876,Z704,Z704⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7830 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2887,(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5209,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),Z7067,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2152,Z3264⟩,⟨⟨Z381,Z5591,Z381,Z381⟩,⟨Z1193,Z7280,Z1193,Z1193⟩,Z2398,Z3489⟩,⟨⟨Z603,Z6752,Z603,Z603⟩,⟨(R u30 Z1506 30),(R (R Z7483 u52 52) u116 116),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u37 Z2706 37),Z3817⟩,⟨⟨Z733,Z6905,Z733,Z733⟩,(R u99 Z1811 99),(R u57 Z2949 57),(R Z4847 u8 8)⟩⟩,⟨⟨⟨Z141,Z5317,Z141,Z141⟩,⟨(R (R Z1037 u82 82) u116 116),Z7132,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,Z2276,Z3298⟩,⟨⟨(R u1 Z417 1),(R Z5694 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1246,Z7338,Z1246,Z1246⟩,Z2433,Z3578⟩,⟨⟨Z654,Z6783,Z654,Z654⟩,⟨(R u30 Z1526 30),(R (R Z7674 u52 52) u116 116),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R (R Z2776 u38 38) u56 56),Z3875⟩,⟨⟨Z765,Z6936,Z765,Z765⟩,(R u101 Z1889 101),(R (R (R Z3099 u108 108) u116 116) u123 123),Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5090,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z808,(R (R Z7016 u44 44) u108 108),Z808,Z808⟩,(R u37 Z1974 37),(R u30 Z3173 30)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5437,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u30 (R u18 Z1112 18) 30),Z7176,(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,Z2348,Z3375⟩,⟨⟨Z507,(R Z5869 u56 56),Z507,Z507⟩,⟨(R u91 Z1390 91),(R (R Z7392 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2486 u104 104) u108 108),Z3690⟩,⟨⟨Z684,(R (R Z6864 u44 44) u108 108),Z684,Z684⟩,⟨(R u30 Z1622 30),(R (R Z7818 u44 44) u108 108),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2833,(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z7043,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u121 Z2100 121),Z3220⟩,⟨⟨Z317,Z5487,Z317,Z317⟩,⟨(R u85 Z1176 85),Z7251,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2374,Z3432⟩,⟨⟨Z565,Z6733,Z565,Z565⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7470 u44 44) u52 52) u108 108) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2589 u82 82) u116 116),Z3756⟩,⟨⟨Z712,(R (R Z6880 u52 52) u116 116),Z712,Z712⟩,⟨(R Z1734 u38 38),Z7834,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2908 u104 104) u116 116),(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5215,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z973 91),Z7076,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2163,Z3270⟩,⟨⟨Z387,(R Z5604 u56 56),Z387,Z387⟩,⟨Z1206,Z7285,Z1206,Z1206⟩,Z2406,Z3536⟩,⟨⟨(R Z613 u108 108),(R (R Z6760 u52 52) u116 116),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u30 Z1510 30),(R (R Z7645 u44 44) u108 108),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u101 Z2729 101),Z3824⟩,⟨⟨Z747,(R (R Z6913 u52 52) u116 116),Z747,Z747⟩,(R u99 (R Z1815 u97 97) 99),(R u121 Z2975 121),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5348 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1069 85),(R (R Z7152 u44 44) u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z2291 37),Z3312⟩,⟨⟨(R u65 Z441 65),Z5735,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1251,(R (R Z7355 u44 44) u108 108),Z1251,Z1251⟩,Z2439,Z3604⟩,⟨⟨(R Z668 u69 69),(R (R Z6789 u52 52) u116 116),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1571 27),Z7680,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2792,Z3886⟩,⟨⟨Z772,(R (R Z6942 u52 52) u116 116),Z772,Z772⟩,(R u101 Z1896 101),(R u57 Z3106 57),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z814,(R (R Z7020 u44 44) u108 108),Z814,Z814⟩,(R u101 Z1998 101),Z3192⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5443,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1124 85),(R (R Z7184 u52 52) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2354 u38 38),Z3382⟩,⟨⟨Z511,Z6714,Z511,Z511⟩,⟨(R u27 Z1399 27),Z7428,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2523 121),Z3696⟩,⟨⟨(R u30 Z688 30),(R (R Z6868 u44 44) u108 108),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1642,(R (R Z7822 u44 44) u108 108),Z1642,Z1642⟩,Z2845,(R Z4768 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5172,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z896 18),(R (R Z7049 u52 52) u116 116),(R u18 Z896 18),(R u18 Z896 18)⟩,(R Z2112 u97 97),Z3245⟩,⟨⟨Z334,(R Z5495 u56 56),Z334,Z334⟩,⟨Z1181,Z7256,Z1181,Z1181⟩,Z2379,Z3443⟩,⟨⟨(R Z587 u44 44),Z6742,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1487 85),(R (R Z7475 u52 52) u116 116),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2593 u82 82) u116 116),Z3764⟩,⟨⟨(R Z721 u94 94),Z6886,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1752,(R (R Z7838 u52 52) u116 116),Z1752,Z1752⟩,(R u121 Z2931 121),(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5220,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z7108,Z989,Z989⟩,(R Z2167 u108 108),Z3277⟩,⟨⟨Z396,(R Z5639 u56 56),Z396,Z396⟩,⟨(R (R Z1227 u8 8) u56 56),Z7292,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2418,Z3546⟩,⟨⟨(R Z617 u108 108),Z6769,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u30 Z1514 30),Z7650,(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R u101 Z2738 101),Z3840⟩,⟨⟨Z754,Z6922,Z754,Z754⟩,(R u99 Z1848 99),(R u121 Z2979 121),(R Z4883 u8 8)⟩⟩,⟨⟨⟨Z176,(R Z5369 u56 56),Z176,Z176⟩,⟨(R u85 Z1077 85),(R (R Z7156 u44 44) u108 108),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u101 Z2307 101),Z3316⟩,⟨⟨(R Z455 u89 89),(R Z5748 u56 56),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u94 94),Z7360,(R (R (R Z1354 u82 82) u89 89) u94 94),(R (R (R Z1354 u82 82) u89 89) u94 94)⟩,(R u40 Z2449 40),Z3633⟩,⟨⟨Z672,Z6819,Z672,Z672⟩,⟨(R u91 Z1586 91),(R (R Z7751 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2800,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z776,Z6972,Z776,Z776⟩,(R u101 Z1937 101),(R u121 Z3136 121),(R Z5038 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5121,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z820,Z7025,Z820,Z820⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),Z3201⟩,⟨⟨Z288,Z5457,Z288,Z288⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R Z7198 u52 52) u116 116),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,Z2359,Z3388⟩,⟨⟨(R u91 Z544 91),Z6725,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R (R Z7446 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2541,Z3743⟩,⟨⟨Z698,Z6872,Z698,Z698⟩,⟨(R Z1653 u94 94),(R (R Z7826 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2855,(R (R Z4780 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5176,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z906 18),Z7058,(R u18 Z906 18),(R u18 Z906 18)⟩,Z2135,(R Z3258 u123 123)⟩,⟨⟨(R Z349 u69 69),(R Z5505 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1187 85),(R (R Z7275 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2386,Z3469⟩,⟨⟨(R Z591 u44 44),Z6746,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u30 Z1502 30),(R (R Z7479 u52 52) u116 116),(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R u99 Z2639 99),Z3811⟩,⟨⟨Z726,Z6896,Z726,Z726⟩,⟨(R Z1761 u97 97),(R (R Z7843 u52 52) u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u121 Z2940 121),(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5294 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1003 18),(R (R Z7114 u52 52) u116 116),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u99 Z2207 99),Z3292⟩,⟨⟨(R Z404 u104 104),(R Z5659 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1239,(R (R Z7303 u52 52) u116 116),Z1239,Z1239⟩,Z2429,Z3572⟩,⟨⟨Z642,(R (R Z6775 u52 52) u116 116),Z642,Z642⟩,⟨(R u30 Z1518 30),(R (R Z7670 u44 44) u108 108),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u101 (R u85 Z2746 85) 101),Z3861⟩,⟨⟨Z759,(R (R Z6928 u52 52) u116 116),Z759,Z759⟩,(R u37 Z1880 37),Z2998,(R Z4892 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z5399 u56 56),Z188,Z188⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7160,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2316 101),Z3337⟩,⟨⟨Z475,(R Z5839 u56 56),Z475,Z475⟩,⟨(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R Z7380 u44 44) u108 108),(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R (R Z1358 u82 82) u89 89) u94 94)⟩,(R Z2458 u44 44),Z3641⟩,⟨⟨Z676,(R (R Z6825 u52 52) u116 116),Z676,Z676⟩,⟨(R u91 Z1596 91),(R (R Z7755 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2804,(R Z4355 u56 56)⟩,⟨⟨Z789,Z6979,Z789,Z789⟩,(R u101 Z1941 101),(R u121 Z3143 121),Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5084 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z6998,Z804,Z804⟩,(R u40 (R u37 Z1962 37) 40),Z3158⟩,⟨⟨Z193,Z5432,Z193,Z193⟩,⟨(R u30 Z1109 30),Z7166,(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2329,Z3359⟩,⟨⟨Z485,Z5851,Z485,Z485⟩,⟨(R u91 Z1381 91),(R (R Z7388 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2482 u104 104) u108 108),Z3668⟩,⟨⟨(R u30 Z681 30),Z6846,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1618 30),(R (R Z7764 u52 52) u116 116),(R u30 Z1618 30),(R u30 Z1618 30)⟩,(R Z2829 u56 56),(R Z4751 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z828,(R (R Z7033 u52 52) u116 116),Z828,Z828⟩,(R u57 Z2067 57),(R Z3210 u94 94)⟩,⟨⟨(R Z297 u69 69),(R Z5477 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1170 u21 21),Z7235,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2370,Z3415⟩,⟨⟨(R u91 Z555 91),Z6730,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z7452,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2573,Z3750⟩,⟨⟨Z706,Z6877,Z706,Z706⟩,⟨Z1712,(R (R Z7831 u44 44) u108 108),Z1712,Z1712⟩,Z2889,(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5211,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u91 Z964 91),Z7070,(R u91 Z964 91),(R u91 Z964 91)⟩,Z2160,Z3265⟩,⟨⟨Z382,(R Z5594 u56 56),Z382,Z382⟩,⟨Z1194,Z7281,Z1194,Z1194⟩,Z2401,Z3491⟩,⟨⟨Z605,Z6754,Z605,Z605⟩,⟨(R u30 Z1507 30),(R (R Z7484 u52 52) u116 116),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u37 Z2708 37),Z3818⟩,⟨⟨Z739,(R (R Z6910 u44 44) u108 108),Z739,Z739⟩,(R u99 (R Z1812 u97 97) 99),(R u57 Z2952 57),(R Z4852 u8 8)⟩⟩,⟨⟨⟨Z161,Z5320,Z161,Z161⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z7133 u52 52) u116 116),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u37 Z2278 37),Z3299⟩,⟨⟨(R Z429 u25 25),(R Z5703 u56 56),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1247,(R (R Z7339 u52 52) u116 116),Z1247,Z1247⟩,Z2435,Z3579⟩,⟨⟨Z656,(R (R Z6786 u44 44) u108 108),Z656,Z656⟩,⟨(R u27 Z1559 27),Z7676,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2777 u38 38) u56 56),Z3880⟩,⟨⟨Z768,(R (R Z6939 u44 44) u108 108),Z768,Z768⟩,(R u101 Z1891 101),(R (R Z3100 u116 116) u123 123),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5091,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z809,(R (R Z7017 u44 44) u108 108),Z809,Z809⟩,(R u101 (R u99 Z1995 99) 101),(R u30 Z3174 30)⟩,⟨⟨Z247,(R Z5439 u56 56),Z247,Z247⟩,⟨(R u30 (R u18 Z1113 18) 30),Z7178,(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,(R Z2350 u38 38),Z3376⟩,⟨⟨Z508,(R Z5870 u56 56),Z508,Z508⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7395,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R Z2487 u104 104) u108 108),Z3691⟩,⟨⟨(R u30 Z685 30),(R (R (R (R Z6865 u44 44) u52 52) u108 108) u116 116),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1626,(R (R (R (R Z7819 u44 44) u52 52) u108 108) u116 116),Z1626,Z1626⟩,Z2837,(R Z4762 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5153 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z7046 u44 44) u108 108),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u121 Z2102 121),(R Z3233 u59 59)⟩,⟨⟨(R Z322 u8 8),(R Z5490 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1177 85),Z7252,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2376,Z3437⟩,⟨⟨Z576,Z6736,Z576,Z576⟩,⟨Z1447,(R (R Z7471 u44 44) u108 108),Z1447,Z1447⟩,(R (R Z2590 u82 82) u116 116),Z3757⟩,⟨⟨Z715,Z6881,Z715,Z715⟩,⟨(R Z1735 u38 38),Z7835,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2910 u104 104) u116 116),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5216,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),(R (R Z7078 u52 52) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2164 u108 108),Z3271⟩,⟨⟨Z390,Z5606,Z390,Z390⟩,⟨(R Z1222 u8 8),(R (R Z7287 u52 52) u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2407,Z3542⟩,⟨⟨(R Z614 u108 108),Z6761,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u30 Z1511 30),Z7646,(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R u101 Z2732 101),Z3825⟩,⟨⟨Z751,Z6915,Z751,Z751⟩,(R u99 (R Z1817 u97 97) 99),(R u121 Z2976 121),(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5356,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1070 85),(R (R Z7153 u44 44) u108 108),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u37 Z2294 37),Z3313⟩,⟨⟨(R u65 Z443 65),Z5736,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1253,Z7356,Z1253,Z1253⟩,(R u40 Z2443 40),Z3613⟩,⟨⟨(R Z669 u69 69),Z6790,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1572 27),(R (R Z7748 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2794,Z3890⟩,⟨⟨Z773,Z6943,Z773,Z773⟩,(R u101 Z1901 101),(R u57 Z3116 57),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5115,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,(R (R Z7021 u44 44) u108 108),Z815,Z815⟩,(R u101 Z1999 101),Z3195⟩,⟨⟨(R Z272 u38 38),(R Z5450 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1125 85),Z7185,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2355 u38 38),Z3384⟩,⟨⟨(R u27 Z515 27),Z6715,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1400 27),(R (R Z7430 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2525 121),Z3713⟩,⟨⟨Z689,Z6869,Z689,Z689⟩,⟨Z1650,(R (R (R (R Z7823 u44 44) u52 52) u108 108) u116 116),Z1650,Z1650⟩,Z2850,(R Z4769 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5173,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z898 18),Z7050,(R u18 Z898 18),(R u18 Z898 18)⟩,Z2117,Z3246⟩,⟨⟨Z335,Z5496,Z335,Z335⟩,⟨Z1183,(R (R Z7272 u44 44) u108 108),Z1183,Z1183⟩,Z2380,Z3446⟩,⟨⟨(R Z588 u44 44),Z6743,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u85 Z1493 85),Z7476,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2594,Z3776⟩,⟨⟨(R Z722 u94 94),Z6889,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1758,(R (R Z7839 u52 52) u116 116),Z1758,Z1758⟩,(R u121 Z2932 121),(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5221,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z992 18),(R (R Z7111 u44 44) u108 108),(R u18 Z992 18),(R u18 Z992 18)⟩,(R Z2169 u108 108),Z3280⟩,⟨⟨(R Z401 u104 104),(R Z5648 u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1233,Z7297,Z1233,Z1233⟩,Z2421,Z3548⟩,⟨⟨Z618,(R (R Z6772 u44 44) u108 108),Z618,Z618⟩,⟨(R u30 Z1515 30),(R (R Z7667 u44 44) u108 108),(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R u101 Z2740 101),Z3841⟩,⟨⟨Z755,(R (R Z6925 u44 44) u108 108),Z755,Z755⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),(R u121 Z2980 121),(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨Z180,Z5373,Z180,Z180⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7157 u44 44) u108 108),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z2310 101),Z3317⟩,⟨⟨Z459,(R Z5749 u56 56),Z459,Z459⟩,⟨(R (R (R Z1355 u82 82) u89 89) u94 94),Z7361,(R (R (R Z1355 u82 82) u89 89) u94 94),(R (R (R Z1355 u82 82) u89 89) u94 94)⟩,(R u40 Z2450 40),Z3635⟩,⟨⟨Z673,(R (R Z6822 u44 44) u108 108),Z673,Z673⟩,⟨(R u91 Z1590 91),(R (R Z7752 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2801,Z4195⟩,⟨⟨Z777,(R (R Z6975 u44 44) u108 108),Z777,Z777⟩,(R u101 Z1938 101),(R u121 Z3137 121),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5123 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z823,(R (R Z7027 u52 52) u116 116),Z823,Z823⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R Z3206 u94 94)⟩,⟨⟨Z293,(R Z5460 u56 56),Z293,Z293⟩,⟨Z1148,Z7200,Z1148,Z1148⟩,Z2361,Z3390⟩,⟨⟨(R u91 Z546 91),Z6726,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z7447,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2547,Z3745⟩,⟨⟨Z699,Z6873,Z699,Z699⟩,⟨(R Z1655 u94 94),(R (R (R (R Z7827 u44 44) u52 52) u108 108) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2856,(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5179 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z908 18),(R (R Z7061 u44 44) u108 108),(R u18 Z908 18),(R u18 Z908 18)⟩,(R Z2140 u44 44),(R Z3260 u123 123)⟩,⟨⟨(R Z350 u69 69),(R Z5555 u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1188 85),(R (R Z7276 u44 44) u108 108),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2388,Z3470⟩,⟨⟨Z592,Z6747,Z592,Z592⟩,⟨(R u30 Z1503 30),Z7480,(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R (R Z2642 u116 116) u123 123),Z3813⟩,⟨⟨Z728,(R (R Z6897 u52 52) u116 116),Z728,Z728⟩,⟨(R Z1762 u97 97),(R (R Z7844 u52 52) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2942 121),(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5299 u56 56),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1021,Z7115,Z1021,Z1021⟩,Z2209,Z3293⟩,⟨⟨(R Z405 u104 104),Z5661,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1240,Z7304,Z1240,Z1240⟩,Z2430,Z3574⟩,⟨⟨Z643,Z6776,Z643,Z643⟩,⟨(R u30 Z1519 30),(R (R Z7671 u44 44) u108 108),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2753,Z3863⟩,⟨⟨Z760,Z6929,Z760,Z760⟩,(R u37 Z1881 37),(R (R Z3075 u44 44) u59 59),(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨Z189,Z5401,Z189,Z189⟩,⟨Z1095,Z7161,Z1095,Z1095⟩,(R u101 Z2317 101),Z3341⟩,⟨⟨Z480,(R Z5847 u56 56),Z480,Z480⟩,⟨(R u27 Z1365 27),(R (R Z7381 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2464,Z3661⟩,⟨⟨(R u30 Z677 30),Z6827,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1597 91),Z7756,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2805,(R Z4657 u56 56)⟩,⟨⟨(R Z799 u8 8),Z6980,(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z1957 u104 104),(R u121 Z3144 121),(R Z5069 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5086,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,Z6999,Z805,Z805⟩,(R u37 Z1972 37),(R u30 Z3167 30)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5434,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u30 Z1110 30),(R (R Z7167 u52 52) u116 116),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2335,Z3372⟩,⟨⟨Z501,Z5852,Z501,Z501⟩,⟨(R u91 Z1387 91),Z7389,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2483 u104 104) u108 108),Z3670⟩,⟨⟨Z682,Z6847,Z682,Z682⟩,⟨(R u30 Z1620 30),(R (R Z7765 u52 52) u116 116),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R Z2830 u56 56),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5141,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z829,Z7038,Z829,Z829⟩,(R u121 Z2093 121),Z3211⟩,⟨⟨(R Z298 u69 69),Z5481,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1174 u21 21),Z7236,(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2371,Z3417⟩,⟨⟨(R u91 Z557 91),Z6731,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2584,Z3752⟩,⟨⟨Z708,(R (R Z6878 u52 52) u116 116),Z708,Z708⟩,⟨Z1726,(R (R Z7832 u44 44) u108 108),Z1726,Z1726⟩,Z2894,(R Z4802 u8 8)⟩⟩,⟨⟨⟨Z88,Z5213,Z88,Z88⟩,⟨(R u91 Z967 91),Z7072,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2161,Z3267⟩,⟨⟨Z384,Z5596,Z384,Z384⟩,⟨Z1199,(R (R Z7283 u52 52) u116 116),Z1199,Z1199⟩,Z2403,Z3495⟩,⟨⟨Z608,(R (R Z6757 u44 44) u108 108),Z608,Z608⟩,⟨(R u30 Z1508 30),(R (R Z7485 u52 52) u116 116),(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u37 Z2712 37),Z3820⟩,⟨⟨Z742,Z6911,Z742,Z742⟩,(R u99 (R Z1813 u97 97) 99),(R u121 Z2973 121),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5323 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),Z7135,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u37 Z2285 37),Z3305⟩,⟨⟨(R u65 Z434 65),Z5716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1249,Z7340,Z1249,Z1249⟩,(R u40 Z2437 40),Z3589⟩,⟨⟨Z660,Z6787,Z660,Z660⟩,⟨(R u27 Z1560 27),(R (R Z7678 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2779 u38 38) u56 56),Z3881⟩,⟨⟨Z770,Z6940,Z770,Z770⟩,(R u101 Z1892 101),(R (R (R Z3102 u108 108) u116 116) u123 123),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5092,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R (R (R (R Z7018 u44 44) u52 52) u108 108) u116 116),Z811,Z811⟩,(R u101 (R u99 Z1996 99) 101),(R u30 Z3178 30)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5441,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u18 Z1114 18),Z7182,(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R Z2351 u38 38),Z3378⟩,⟨⟨Z509,(R Z5871 u56 56),Z509,Z509⟩,⟨Z1394,Z7424,Z1394,Z1394⟩,(R u57 Z2490 57),Z3692⟩,⟨⟨Z686,(R (R Z6866 u44 44) u108 108),Z686,Z686⟩,⟨Z1640,(R (R Z7820 u44 44) u108 108),Z1640,Z1640⟩,Z2839,(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5156,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z887 18),Z7047,(R u18 Z887 18),(R u18 Z887 18)⟩,(R u121 Z2106 121),(R Z3234 u59 59)⟩,⟨⟨(R Z323 u8 8),Z5492,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1178 85),(R (R Z7253 u52 52) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2377,Z3439⟩,⟨⟨Z577,Z6738,Z577,Z577⟩,⟨(R u30 Z1450 30),(R (R Z7472 u44 44) u108 108),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R (R Z2591 u82 82) u116 116),Z3758⟩,⟨⟨(R Z718 u94 94),Z6882,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1737 u38 38),Z7836,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2911 u104 104) u116 116),(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5218 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),Z7079,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2165 u108 108),Z3274⟩,⟨⟨Z391,(R Z5634 u56 56),Z391,Z391⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7288 u52 52) u116 116),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2409,Z3543⟩,⟨⟨(R Z615 u108 108),Z6762,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u30 Z1512 30),Z7647,(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u101 Z2734 101),Z3830⟩,⟨⟨Z752,Z6917,Z752,Z752⟩,Z1818,(R u121 Z2977 121),(R (R Z4872 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5359 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1072 85),(R (R (R (R Z7154 u44 44) u52 52) u108 108) u116 116),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u37 Z2296 37),Z3314⟩,⟨⟨(R u65 Z447 65),Z5737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z7357,Z1307,Z1307⟩,(R u40 Z2444 40),Z3620⟩,⟨⟨(R Z670 u69 69),Z6791,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1580 91),(R (R Z7749 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2795,Z3891⟩,⟨⟨Z774,Z6944,Z774,Z774⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3117 57),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z817,Z7022,Z817,Z817⟩,(R u101 Z2000 101),Z3196⟩,⟨⟨Z285,Z5452,Z285,Z285⟩,⟨(R u85 Z1131 85),Z7192,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2356,Z3385⟩,⟨⟨(R u27 Z518 27),Z6716,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z7431,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2529 121),Z3722⟩,⟨⟨(R u30 Z690 30),(R (R Z6870 u52 52) u116 116),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1651,(R (R Z7824 u44 44) u108 108),Z1651,Z1651⟩,Z2853,(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5174 u56 56),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z904 18),Z7051,(R u18 Z904 18),(R u18 Z904 18)⟩,Z2122,Z3247⟩,⟨⟨(R Z347 u69 69),Z5497,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1184,(R (R Z7273 u44 44) u108 108),Z1184,Z1184⟩,Z2381,Z3449⟩,⟨⟨(R Z589 u44 44),(R (R Z6744 u52 52) u116 116),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1496 u89 89) u94 94),Z7477,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R (R (R Z2618 u35 35) u52 52) u59 59),Z3789⟩,⟨⟨(R Z723 u94 94),Z6891,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1759 u97 97),Z7840,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u121 Z2933 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5261,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u18 Z1000 18),Z7112,(R u18 Z1000 18),(R u18 Z1000 18)⟩,Z2170,(R Z3288 u56 56)⟩,⟨⟨(R Z402 u104 104),(R Z5649 u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1235,(R (R Z7300 u44 44) u108 108),Z1235,Z1235⟩,Z2424,Z3550⟩,⟨⟨Z639,Z6773,Z639,Z639⟩,⟨(R u30 Z1516 30),(R (R Z7668 u44 44) u108 108),(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨⟨Z757,Z6926,Z757,Z757⟩,(R u37 Z1878 37),(R u121 Z2981 121),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨Z181,(R Z5378 u56 56),Z181,Z181⟩,⟨(R u85 (R Z1092 u69 69) 85),Z7158,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z2311 101),Z3319⟩,⟨⟨Z463,Z5768,Z463,Z463⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z7378 u44 44) u108 108),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,Z2451,Z3637⟩,⟨⟨(R u30 Z674 30),Z6823,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1591 91),(R (R Z7753 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2802,(R Z4299 u56 56)⟩,⟨⟨Z784,Z6977,Z784,Z784⟩,(R u101 Z1939 101),(R u121 Z3138 121),Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5125,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z824,Z7029,Z824,Z824⟩,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R Z3207 u94 94)⟩,⟨⟨(R Z294 u69 69),Z5462,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1157,(R (R Z7231 u44 44) u108 108),Z1157,Z1157⟩,Z2362,Z3403⟩,⟨⟨(R u91 Z548 91),(R (R Z6727 u52 52) u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z7448,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2558,Z3746⟩,⟨⟨Z701,(R (R Z6874 u52 52) u116 116),Z701,Z701⟩,⟨(R Z1656 u94 94),(R (R (R (R Z7828 u44 44) u52 52) u108 108) u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2857,(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5181,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z909 18),Z7062,(R u18 Z909 18),(R u18 Z909 18)⟩,Z2148,(R Z3262 u123 123)⟩,⟨⟨(R Z352 u69 69),(R Z5568 u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1189 85),Z7278,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2389,Z3472⟩,⟨⟨Z596,Z6748,Z596,Z596⟩,⟨(R u30 Z1504 30),Z7481,(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2700,Z3814⟩,⟨⟨Z729,Z6899,Z729,Z729⟩,⟨(R Z1763 u97 97),(R (R Z7845 u52 52) u116 116),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z5309 u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1032,Z7116,Z1032,Z1032⟩,(R u99 Z2214 99),Z3294⟩,⟨⟨Z406,(R Z5689 u56 56),Z406,Z406⟩,⟨Z1244,Z7333,Z1244,Z1244⟩,Z2431,Z3575⟩,⟨⟨Z647,Z6777,Z647,Z647⟩,⟨(R u30 Z1520 30),(R (R Z7672 u44 44) u108 108),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2758,Z3866⟩,⟨⟨Z761,Z6930,Z761,Z761⟩,(R u37 Z1885 37),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨Z190,(R Z5404 u56 56),Z190,Z190⟩,⟨(R u30 (R u18 Z1106 18) 30),(R (R Z7163 u52 52) u116 116),(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,(R u101 Z2320 101),Z3351⟩,⟨⟨Z481,(R Z5848 u56 56),Z481,Z481⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7383,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2465,Z3663⟩,⟨⟨Z678,(R (R Z6841 u44 44) u108 108),Z678,Z678⟩,⟨(R u91 Z1598 91),Z7757,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2806,(R Z4659 u56 56)⟩,⟨⟨(R Z801 u8 8),(R (R Z6994 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1958,(R u121 Z3149 121),Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5089,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z806,Z7000,Z806,Z806⟩,(R u37 Z1973 37),Z3172⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5436,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,(R (R Z7169 u52 52) u116 116),Z1111,Z1111⟩,Z2341,Z3373⟩,⟨⟨Z506,(R Z5858 u56 56),Z506,Z506⟩,⟨(R u91 Z1388 91),Z7390,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2485 u104 104),Z3689⟩,⟨⟨(R u30 Z683 30),(R (R Z6863 u44 44) u108 108),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1621 30),Z7768,(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R Z2831 u56 56),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5144 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z830,Z7041,Z830,Z830⟩,(R u121 Z2096 121),Z3219⟩,⟨⟨Z300,(R Z5484 u56 56),Z300,Z300⟩,⟨(R u85 Z1175 85),(R (R Z7250 u44 44) u108 108),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2372,Z3420⟩,⟨⟨(R u91 Z558 91),Z6732,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2588 u116 116),Z3754⟩,⟨⟨Z710,(R (R Z6879 u52 52) u116 116),Z710,Z710⟩,⟨(R Z1733 u38 38),(R (R Z7833 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2900,(R Z4804 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5214,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),(R (R Z7075 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2162,Z3268⟩,⟨⟨Z385,Z5601,Z385,Z385⟩,⟨Z1201,Z7284,Z1201,Z1201⟩,Z2404,Z3496⟩,⟨⟨Z612,Z6759,Z612,Z612⟩,⟨(R u30 Z1509 30),Z7486,(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u37 Z2714 37),Z3823⟩,⟨⟨Z744,Z6912,Z744,Z744⟩,(R u99 (R Z1814 u97 97) 99),(R u121 Z2974 121),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5345,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),Z7136,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u37 Z2290 37),Z3311⟩,⟨⟨(R u65 Z437 65),(R Z5734 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1250,Z7341,Z1250,Z1250⟩,Z2438,Z3603⟩,⟨⟨(R Z666 u69 69),Z6788,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1570 27),Z7679,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2781,Z3883⟩,⟨⟨Z771,Z6941,Z771,Z771⟩,(R u101 Z1895 101),(R (R (R Z3103 u108 108) u116 116) u123 123),(R Z4948 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5098 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z812,(R (R Z7019 u44 44) u108 108),Z812,Z812⟩,(R u101 (R u99 Z1997 99) 101),Z3186⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5442,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u30 Z1115 30),Z7183,(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R Z2353 u38 38),Z3380⟩,⟨⟨Z510,Z6713,Z510,Z510⟩,⟨(R u27 Z1397 27),(R (R Z7427 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2516 121),Z3694⟩,⟨⟨(R u30 Z687 30),(R (R Z6867 u44 44) u108 108),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1641,(R (R Z7821 u44 44) u108 108),Z1641,Z1641⟩,Z2841,(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5161 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z894 18),Z7048,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u121 Z2109 121),Z3235⟩,⟨⟨(R Z324 u8 8),Z5493,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1180,Z7255,Z1180,Z1180⟩,Z2378,Z3441⟩,⟨⟨Z582,(R (R Z6741 u44 44) u108 108),Z582,Z582⟩,⟨(R (R Z1473 u21 21) u25 25),Z7474,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R Z2592 u82 82),Z3763⟩,⟨⟨(R Z720 u94 94),Z6883,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1749,(R (R Z7837 u52 52) u116 116),Z1749,Z1749⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4812 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5219,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z982 91),Z7080,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2166 u108 108),Z3276⟩,⟨⟨Z393,Z5636,Z393,Z393⟩,⟨(R (R Z1225 u8 8) u56 56),Z7290,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2415,Z3545⟩,⟨⟨(R Z616 u108 108),Z6767,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u30 Z1513 30),(R (R Z7648 u52 52) u116 116),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u101 (R u85 Z2736 85) 101),Z3837⟩,⟨⟨Z753,Z6920,Z753,Z753⟩,(R u40 Z1831 40),(R u121 Z2978 121),(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨Z175,Z5366,Z175,Z175⟩,⟨(R u85 Z1073 85),(R (R Z7155 u44 44) u108 108),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z2304 101),Z3315⟩,⟨⟨(R u65 Z450 65),(R Z5747 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 (R u18 Z1324 18) 30),(R (R Z7358 u52 52) u116 116),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,Z2445,Z3632⟩,⟨⟨Z671,Z6792,Z671,Z671⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7750 u44 44) u52 52) u108 108) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2797,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z775,Z6945,Z775,Z775⟩,(R u101 Z1936 101),(R u121 Z3132 121),(R Z4962 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5120,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z818,(R (R Z7023 u52 52) u116 116),Z818,Z818⟩,(R u40 Z2016 40),Z3198⟩,⟨⟨Z287,Z5455,Z287,Z287⟩,⟨Z1137,(R (R Z7195 u44 44) u108 108),Z1137,Z1137⟩,Z2358,Z3386⟩,⟨⟨(R u91 Z541 91),(R (R Z6724 u44 44) u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z7432,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2537 u97 97),Z3742⟩,⟨⟨(R u30 Z691 30),Z6871,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1652,(R (R Z7825 u44 44) u108 108),Z1652,Z1652⟩,Z2854,(R Z4778 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5175,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z905 18),Z7056,(R u18 Z905 18),(R u18 Z905 18)⟩,Z2134,Z3257⟩,⟨⟨(R Z348 u69 69),(R Z5504 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1186 85),(R (R (R (R Z7274 u44 44) u52 52) u108 108) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2382,Z3465⟩,⟨⟨(R Z590 u44 44),Z6745,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u30 Z1501 30),Z7478,(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u99 Z2632 99),Z3810⟩,⟨⟨Z724,(R (R Z6894 u44 44) u108 108),Z724,Z724⟩,⟨(R Z1760 u97 97),Z7842,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u121 Z2939 121),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5264 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1001 18),Z7113,(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R (R (R Z2195 u35 35) u44 44) u59 59),(R Z3290 u56 56)⟩,⟨⟨(R Z403 u104 104),Z5656,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1237,Z7301,Z1237,Z1237⟩,Z2427,Z3551⟩,⟨⟨Z640,Z6774,Z640,Z640⟩,⟨(R u30 Z1517 30),(R (R (R (R Z7669 u44 44) u52 52) u108 108) u116 116),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u101 (R u85 Z2745 85) 101),Z3859⟩,⟨⟨Z758,Z6927,Z758,Z758⟩,(R u37 Z1879 37),(R u121 Z2982 121),(R Z4891 u8 8)⟩⟩,⟨⟨⟨Z187,(R Z5386 u56 56),Z187,Z187⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7159 u52 52) u116 116),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z2313 101),Z3322⟩,⟨⟨Z471,(R Z5819 u56 56),Z471,Z471⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R (R (R Z7379 u44 44) u52 52) u108 108) u116 116),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u40 Z2455 40),Z3639⟩,⟨⟨Z675,Z6824,Z675,Z675⟩,⟨(R u91 Z1592 91),Z7754,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2803,(R Z4353 u56 56)⟩,⟨⟨Z787,(R (R Z6978 u52 52) u116 116),Z787,Z787⟩,(R u101 Z1940 101),(R u121 Z3142 121),Z5066⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5127,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z825,Z7030,Z825,Z825⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R Z3208 u94 94)⟩,⟨⟨(R Z295 u69 69),Z5463,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1158,Z7233,Z1158,Z1158⟩,Z2365,Z3412⟩,⟨⟨(R u91 Z550 91),Z6728,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z7449 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u18 Z2560 18),Z3747⟩,⟨⟨Z702,Z6875,Z702,Z702⟩,⟨(R Z1658 u94 94),(R (R (R (R Z7829 u44 44) u52 52) u108 108) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2858,(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5189 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z941 27),(R (R Z7064 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2150,(R Z3263 u123 123)⟩,⟨⟨Z380,Z5587,Z380,Z380⟩,⟨(R u85 Z1190 85),(R (R Z7279 u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2392,Z3475⟩,⟨⟨Z602,Z6749,Z602,Z602⟩,⟨(R u30 Z1505 30),Z7482,(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨Z732,Z6901,Z732,Z732⟩,⟨(R u99 Z1799 99),Z7846,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u57 Z2948 57),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5314,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1036 u82 82),(R (R Z7130 u44 44) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R (R Z2219 u108 108) u123 123),Z3297⟩,⟨⟨(R u1 Z411 1),Z5691,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1245,(R (R Z7336 u44 44) u108 108),Z1245,Z1245⟩,Z2432,Z3577⟩,⟨⟨Z648,Z6778,Z648,Z648⟩,⟨(R u30 Z1524 30),Z7673,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R (R Z2774 u38 38) u56 56),Z3868⟩,⟨⟨Z764,Z6934,Z764,Z764⟩,(R (R u37 Z1888 37) u38 38),Z3091,(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨Z191,(R Z5413 u56 56),Z191,Z191⟩,⟨(R u18 Z1107 18),Z7164,(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u101 Z2322 101),Z3352⟩,⟨⟨Z482,(R Z5849 u56 56),Z482,Z482⟩,⟨(R u91 Z1379 91),(R (R Z7384 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2471,Z3665⟩,⟨⟨(R u30 Z679 30),Z6843,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1606,(R (R Z7759 u52 52) u116 116),Z1606,Z1606⟩,Z2821,(R Z4736 u8 8)⟩,⟨⟨(R Z802 u8 8),Z6996,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u40 (R u37 Z1960 37) 40),(R u121 Z3150 121),Z5073⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24111 ok24111)
