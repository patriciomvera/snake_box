import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1157564758855778496) (lf 155653) (lf 155653)) (node (lf 122606352326799) (lf 92369177608216) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 90169349013516) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 122057602613296) (lf 15772459235) (lf 15772459235))) (node (node (lf 1188963496369373188) (lf 3359031) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 125906229436549) (lf 126456320278586) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 120955809267726) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726115) (lf 108864268189756) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123585039) (lf 9297996768450533867548) (lf 61027123585039) (lf 61027123585039)) (node (lf 12544308438262509879316) (lf 8191237155624174780436) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121131109)) (node (node (lf 18143888236565) (lf 15436636262) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 90169080578056) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 8781650062872800903194) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653533))) (node (node (node (lf 1204363) (lf 3195149) (lf 1204363) (lf 1204363)) (node (lf 35736342749209) (lf 13423050780) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356162593) (lf 8781496932788888633356) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681093) (lf 122059079008326) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1269899) (lf 3178821) (lf 1269899) (lf 1269899)) (node (lf 8486285992611741450374) (lf 138552693194836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 108861181181966) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 8707863109667572662340) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 3342709) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622121) (lf 9150611967044938924060) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540282755446358038) (lf 8707863083279293595668) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16980549813)) (node (node (lf 33537050976269) (lf 954870333855924252) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399003) (lf 140746616209416) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025195735) (lf 8117450185926272122912) (lf 123710025195735) (lf 123710025195735)) (lf 141304358985967))) (node (node (node (lf 4630683653) (lf 3277077) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454623) (lf 117658348077086) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 9445795892225754628108) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 129757136912476) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95668115988618) (lf 3211601) (lf 95668115988618) (lf 95668115988618)) (node (lf 11342766217) (lf 7084261376612771282968) (lf 11342766217) (lf 11342766217)) (node (lf 5436465223) (lf 8117261028144852451348) (lf 5436465223) (lf 5436465223)) (node (lf 131407344877742) (lf 9445732873716808532038) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759285257) (lf 3359103) (lf 31337759285257) (lf 31337759285257)) (node (lf 11363716797751741415444) (lf 9371900858127027437632) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6376087579) (lf 8781388854094412939290) (lf 6376087579) (lf 6376087579)) (lf 8523849851)) (node (node (lf 121506840682645) (lf 1026927929504596020) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 8781641045777941495816) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 108862657576996) (lf 70925010329693) (lf 70925010329693)) (lf 8658083965))) (node (node (node (lf 1543626759) (lf 3326241) (lf 1543626759) (lf 1543626759)) (node (lf 15235080355) (lf 116559910174766) (lf 15235080355) (lf 15235080355)) (node (lf 581699) (lf 87970459942926) (lf 581699) (lf 581699)) (node (lf 16711983305) (lf 8117459201921619902512) (lf 16711983305) (lf 16711983305))) (node (node (lf 46730922074131) (lf 3195229) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349233) (lf 8412426952121298173980) (lf 15906349233) (lf 15906349233)) (node (lf 15034097864) (lf 1212436) (lf 15034097864) (lf 15034097864)) (node (lf 1657395038864932912) (lf 140753327095916) (lf 1657395038864932912) (lf 1657395038864932912))) (node (node (lf 32437673631771) (lf 13087703092) (lf 32437673631771) (lf 32437673631771)) (node (lf 516135) (lf 9445372551661757775880) (lf 516135) (lf 516135)) (node (lf 53332555767837) (lf 7305757414586021543962) (lf 53332555767837) (lf 53332555767837)) (lf 70926889492573)) (node (node (lf 52229017165851) (lf 1135023663659057236) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953559221) (lf 8781316788803793485836) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490593) (lf 108862657576996) (lf 141302345490593) (lf 141302345490593)) (lf 8658034753)))) (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 122608365592731) (lf 13423018008) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 107761535320076) (lf 8523341855) (lf 8523341855)) (node (lf 15772442787) (lf 129754989428796) (lf 15772442787) (lf 15772442787))) (node (node (lf 110512261243017) (lf 3522871) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154452519) (lf 13423345728) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 140747018862606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764565946594) (lf 122058407919676) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 99516339626117) (lf 3244397) (lf 99516339626117) (lf 99516339626117)) (node (lf 131403519221927) (lf 1008916278163537948) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206597) (lf 8707754996888236507156) (lf 134705007206597) (lf 134705007206597)) (lf 8389566549)) (node (node (lf 15944730714125) (lf 16913031292) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 8707601867903835865096) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520860) (lf 108862389141536) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104127525053))) (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 125354795368476) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862567457) (lf 8117504218126684389388) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906676933) (lf 1704016) (lf 15906676933) (lf 15906676933))) (node (node (lf 147336437276682) (lf 3293509) (lf 147336437276682) (lf 147336437276682)) (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 120955809267726) (lf 14027399305) (lf 14027399305)) (node (lf 7449927727) (lf 114362497499206) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (node (lf 1369129474381430824) (lf 9372062967922403770396) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 9445804903823055896596) (lf 122609976533143) (lf 122609976533143)) (lf 9298276040562678857908)) (node (node (lf 88521223397525) (lf 1116999920441557020) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559963) (lf 103363220307976) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 114359947362336) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887615))) (node (node (node (lf 11074084997) (lf 3408153) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 139648580960286) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 7231790287708884205582) (lf 141300197728417) (lf 141300197728417)) (node (lf 15504007367) (lf 130856782774366) (lf 15504007367) (lf 15504007367))) (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (node (lf 101716168319113) (lf 9297969744653746339864) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 8117288049742616723476) (lf 6375989319) (lf 6375989319)) (node (lf 7449976913) (lf 129756331606096) (lf 7449976913) (lf 7449976913))) (node (node (lf 84122774184073) (lf 3473791) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702591025317) (lf 9372062987713613070400) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853147) (lf 114359544709146) (lf 14832853147) (lf 14832853147)) (lf 8255135803)) (node (node (lf 103914386137229) (lf 1135014320561684532) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810909) (lf 6493893502061884063756) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329633) (lf 122056797306916) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808609))) (node (node (node (lf 10134560903) (lf 3408169) (lf 10134560903) (lf 10134560903)) (node (lf 55528894308389) (lf 13423247412) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 90169483231246) (lf 1859779) (lf 1859779)) (node (lf 136354878750920) (lf 120958090969136) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 46732801187861) (lf 3342685) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906152589) (lf 7822176177757792567324) (lf 15906152589) (lf 15906152589)) (node (lf 14430150867) (lf 130851816718356) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 9445804944504986124382) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957988797898440714) (lf 13087801408) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515671) (lf 81372987424776) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 8117450182627737239578) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672658419804)) (node (node (lf 17044242358287) (lf 1135030264486920288) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980123837) (lf 6493947545257412608012) (lf 16980123837) (lf 16980123837)) (node (lf 141302345375905) (lf 120957285662756) (lf 141302345375905) (lf 141302345375905)) (lf 141304359002337)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 8191075032088930599054) (lf 138548666662936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 122055186694156) (lf 17114341567) (lf 17114341567)) (node (lf 55531981545509) (lf 120959433146436) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7379454317793297612932) (lf 3309885) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745435815) (lf 125357211287616) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 8707655914397899292686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478821) (lf 8707863105269526151228) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822122132367603810436) (lf 3441009) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 9150539909450900865052) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 120956211920916) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852433461)) (node (node (lf 51129237069837) (lf 878300893584719896) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 107761266884616) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034775) (lf 122056528871456) (lf 53332690034775) (lf 53332690034775)) (lf 9445872513899808129212))) (node (node (node (lf 872488965) (lf 3260687) (lf 872488965) (lf 872488965)) (node (lf 10625756950164884652056) (lf 139648446742556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288176160) (lf 130851279847436) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15369543845) (lf 130855843250256) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879698046982) (lf 3227975) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 10920688686960707141640) (lf 136354743648356) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 876635) (lf 140747018862606) (lf 876635) (lf 876635)) (node (lf 61030076833839) (lf 122059079008326) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429708439) (lf 3539321) (lf 14429708439) (lf 14429708439)) (node (lf 12953460905) (lf 9150539910550412492830) (lf 12953460905) (lf 12953460905)) (node (lf 122060220711062) (lf 87971265249306) (lf 122060220711062) (lf 122060220711062)) (lf 1693423836756607032)) (node (node (lf 86322065875085) (lf 954870333990141982) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004373065261210) (lf 114358336749576) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699579551) (lf 130852622024736) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943))) (node (node (node (lf 13221601413) (lf 3244315) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453079196) (lf 105564391079976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197630113) (lf 8707529813608332689422) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 103365904662576) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 12416589993) (lf 8265096191712208519192) (lf 12416589993) (lf 12416589993)) (node (lf 6375989263) (lf 8117306064141126238228) (lf 6375989263) (lf 6375989263)) (node (lf 7449747505) (lf 122060555403356) (lf 7449747505) (lf 7449747505))) (node (node (lf 101715094446217) (lf 10470121500) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702322458773) (lf 8707493781512778776584) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 129752707727386) (lf 14698569883) (lf 14698569883)) (lf 16980598971)) (node (node (lf 6936696433977169445004) (lf 1035935129564659776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187765) (lf 9445372553860781031436) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 7231916400593078714404) (lf 70925010214945) (lf 70925010214945)) (lf 70927023611969))) (node (node (node (lf 11208351879) (lf 3440943) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927599102173188) (lf 136351522422836) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953940565910645915652) (lf 8781388847497343172622) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136354744303784) (lf 140749300564016) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 83418980840616371454885892) (lf 3440993) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 129754184581260) (lf 9297942725255005323292) (lf 129754184581260) (lf 129754184581260)) (node (lf 14430134419) (lf 8117360107336654782484) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 102814874558611) (lf 14228217940) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954029718) (lf 84671522357256) (lf 104465954029718) (lf 104465954029718)) (node (lf 123709890978005) (lf 120956614574106) (lf 123709890978005) (lf 123709890978005)) (lf 114852675792886373586534460)) (node (node (lf 52228882882575) (lf 1144039662764933220) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091037) (lf 8191048000041778364428) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005126304) (lf 140748495257636) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358772929)))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 95667980976156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 8191147079233580695564) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418382426148) (lf 140750642741316) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 122891) (lf 3408193) (lf 122891) (lf 122891)) (node (lf 15503515811) (lf 139650862661696) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 107761669537806) (lf 13490512069) (lf 13490512069)) (node (lf 15906726117) (lf 122058944790596) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957885309060) (lf 3391859) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1071953480082833550) (lf 8412724189696705167388) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9003002017000365523092) (lf 140747421515796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114389)) (node (node (lf 51129505521685) (lf 878294296783290396) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 120955406614536) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 7231970441589584003104) (lf 69825498701855) (lf 69825498701855)) (lf 70927023726687))) (node (node (node (lf 1409392645) (lf 3522835) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910173) (lf 102265185058846) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 9445723834631716569100) (lf 106115691323553) (lf 106115691323553)) (node (lf 134705543946405) (lf 1933420) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 96217938911367) (lf 3260747) (lf 96217938911367) (lf 96217938911367)) (node (lf 92919941079177) (lf 139654620758136) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 5903651739295679725588) (lf 1925339) (lf 1925339)) (node (lf 131407411994799) (lf 8191345269503022563398) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 3391869) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661720085) (lf 1008916280579457088) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869907) (lf 90170288537626) (lf 6241869907) (lf 6241869907)) (lf 16712114361)) (node (node (lf 121506572230797) (lf 1116999921649516590) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 130851011411976) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621446814) (lf 8781650066171335786528) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1153061708313116862))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2617548835) (lf 98967723868206) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595480224) (lf 84671925010446) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023721) (lf 8191237171017337569328) (lf 15504023721) (lf 15504023721))) (node (node (lf 14161240211) (lf 3473751) (lf 14161240211) (lf 14161240211)) (node (lf 12685025445) (lf 6862900449926877265948) (lf 12685025445) (lf 12685025445)) (node (lf 15034097864) (lf 103364025614356) (lf 15034097864) (lf 15034097864)) (node (lf 8657707057) (lf 129757271130206) (lf 8657707057) (lf 8657707057))) (node (node (lf 828746454143238280) (lf 11275427880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1098979476296204436) (lf 8117206978352254140424) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332555817045) (lf 8117360110635189665818) (lf 53332555817045) (lf 53332555817045)) (lf 16846250171)) (node (node (lf 8117414155484147122316) (lf 138551888470140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021045) (lf 6936642381429482881036) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490653) (lf 103365099356196) (lf 141302345490653) (lf 141302345490653)) (lf 8658067553))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15369314469) (lf 13423296570) (lf 15369314469) (lf 15369314469)) (node (lf 1026930679425286276) (lf 107761669537806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255283307) (lf 8781650074967428808752) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516339626131) (lf 3457381) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 103364025614356) (lf 51132995625029) (lf 51132995625029)) (lf 1859795)) (node (node (lf 8043618172539944263818) (lf 15033524320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 8707556831907562078216) (lf 3825639449) (lf 3825639449)) (node (lf 121510733455517) (lf 140747824168986) (lf 121510733455517) (lf 121510733455517)) (lf 139105067180253)) (node (node (lf 105014166282395) (lf 1135043458626453624) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 8117288045344570212364) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 107763951239216) (lf 7181475939) (lf 7181475939)) (lf 141303956119745))))) (node (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 155655) (lf 155655)) (node (lf 87421577519247) (lf 98966247473176) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 8707601870102859120652) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 130853695766576) (lf 15369789603) (lf 15369789603))) (node (node (lf 1188972292462395396) (lf 3408183) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8412526037914533249156) (lf 136351925076026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512300269574) (lf 122055320911886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 8117459208518689669180) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525703317) (lf 3506535) (lf 117108525703317) (lf 117108525703317)) (node (lf 11142328850567662002214) (lf 9371783744745506291740) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330785989) (lf 8707745989688981749780) (lf 121510330785989) (lf 121510330785989)) (lf 8121131093)) (node (node (lf 18143888236557) (lf 16644137080) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 6493992579054663139336) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 90170691190816) (lf 139103053717661) (lf 139103053717661)) (lf 141304224653501))) (node (node (node (lf 1335435) (lf 3244301) (lf 1335435) (lf 1335435)) (node (lf 53328528793625) (lf 116558702215196) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222010401) (lf 107761535320076) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307497681061) (lf 129755660517446) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 8191246159524894654478) (lf 14027399365) (lf 14027399365)) (node (lf 7449960551) (lf 9445732872617296904260) (lf 7449960551) (lf 7449960551))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 9298185919634883772444) (lf 3288719401) (lf 3288719401)) (node (lf 1540278906820018198) (lf 9445732846229017837588) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16443547861)) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 51129237020685) (lf 51129237020685)) (node (lf 67624059232283) (lf 7231916385199915925512) (lf 67624059232283) (lf 67624059232283)) (node (lf 140202833862875) (lf 9445615759235775758368) (lf 140202833862875) (lf 140202833862875)) (lf 141304358985951))) (node (node (node (lf 4630814725) (lf 3293461) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893785) (lf 123155906297886) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728441) (lf 6051198666989325418510) (lf 141300197728441) (lf 141300197728441)) (node (lf 1612349146651181094) (lf 130856648556636) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 783713206178758790) (lf 3244369) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716705222821) (lf 7822131139562495524888) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376005711) (lf 8707556838504631844884) (lf 6376005711) (lf 6376005711)) (node (lf 139654017663150) (lf 9445795924111591833670) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 31338296188937) (lf 3383707) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916265447573) (lf 9150593972437638709312) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967087323) (lf 96767358402586) (lf 14967087323) (lf 14967087323)) (lf 8389615723)) (node (node (lf 103914654638221) (lf 1035935128759353396) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 9445723832432693313544) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051105) (lf 114360215797796) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841377))) (node (node (node (lf 4764852231) (lf 3195173) (lf 4764852231) (lf 4764852231)) (node (lf 124255955353763) (lf 138550143057966) (lf 124255955353763) (lf 124255955353763)) (node (lf 1614019) (lf 8117288046444081840142) (lf 1614019) (lf 1614019)) (node (lf 16711983273) (lf 8191246178216592326704) (lf 16711983273) (lf 16711983273))) (node (node (lf 29139004497941) (lf 3244381) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250893) (lf 9297870667660967264284) (lf 15906250893) (lf 15906250893)) (node (lf 5839167571) (lf 120956211920916) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 140753461313646) (lf 1007733) (lf 1007733))) (node (node (lf 85231410240267290920763402) (lf 12483387450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1396149973103722518) (lf 6051198663690790535176) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725987057693) (lf 103364428267546) (lf 68725987057693) (lf 68725987057693)) (lf 70926889492541)) (node (node (lf 18144022421519) (lf 1135023667417153620) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138589) (lf 9445399575458545303564) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474257) (lf 8191246171619522560036) (lf 141302345474257) (lf 141302345474257)) (lf 70926620958785)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 122606218043535) (lf 116558433779736) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 108861046964236) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 130854501072956) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 756688309476966532) (lf 3359035) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6912548903) (lf 116561118134336) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 7231916388498450808846) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 129754989428796) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 3309933) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015240155279) (lf 1135017067730141212) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330671253) (lf 9445624759837960749076) (lf 121510330671253) (lf 121510330671253)) (lf 8389566517)) (node (node (lf 33537051025429) (lf 17046790270) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 9445471630853560107016) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703452) (lf 114359947362336) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513900345131228))) (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 53330676293661) (lf 126454307012636) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953509409) (lf 120955675049996) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676901) (lf 120960238452816) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206980094170578948) (lf 3342661) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31338833158153) (lf 136354475212896) (lf 31338833158153) (lf 31338833158153)) (node (lf 936859236700815496) (lf 122055320911886) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735119) (lf 8191291226307494019142) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 9372080982320913285148) (lf 11879702697) (lf 11879702697)) (node (lf 122060220809414) (lf 87971265249306) (lf 122060220809414) (lf 122060220809414)) (lf 2039929)) (node (node (lf 88521223397517) (lf 1134992877333479452) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 8117414143935113560072) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862815) (lf 120957017227296) (lf 140202833862815) (lf 140202833862815)) (lf 141304358756543))) (node (node (node (lf 13221568645) (lf 3490073) (lf 13221568645) (lf 13221568645)) (node (lf 864779649745649816) (lf 95668786282536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 81373390077966) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911047) (lf 140752387571806) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812127763) (lf 3375445) (lf 1812127763) (lf 1812127763)) (node (lf 12416524453) (lf 7822284261949826400280) (lf 12416524453) (lf 12416524453)) (node (lf 7449731143) (lf 90169885884436) (lf 7449731143) (lf 7449731143)) (node (lf 7449976881) (lf 130855843250256) (lf 7449976881) (lf 7449976881))) (node (node (lf 88520954929289) (lf 3539327) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702591025301) (lf 9372081013107238862932) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070931) (lf 1261594) (lf 14967070931) (lf 14967070931)) (lf 17114833147)) (node (node (lf 121506572181645) (lf 1144021519816441908) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900736126696767516) (lf 78074720927756) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010313297) (lf 129753378816036) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808577))) (node (node (node (lf 11208302727) (lf 3424553) (lf 11208302727) (lf 11208302727)) (node (lf 10773132748219717271556) (lf 116560312827956) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 8117306060842591354894) (lf 1613893) (lf 1613893)) (node (lf 136354878750888) (lf 122057602613296) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349197) (lf 8264898035527627112476) (lf 15906349197) (lf 15906349197)) (node (lf 14698586323) (lf 140747421515796) (lf 14698586323) (lf 14698586323)) (lf 811091)) (node (node (lf 87421711769747) (lf 1638411) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564839) (lf 8191020976244990836744) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 8191237158922709663770) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672658419772)) (node (node (lf 34636696870927) (lf 1144037463741677664) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058205) (lf 6936669403027247153164) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 122056797306916) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002305)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 140746884644876) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 122058944790596) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 900812294652502150) (lf 3326269) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11342766215) (lf 126456722931776) (lf 11342766215) (lf 11342766215)) (node (lf 1035937878814244998) (lf 103363622961166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501029) (lf 108864805060676) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230220957885309074) (lf 3457393) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131404458745999) (lf 9371900838335818137628) (lf 131404458745999) (lf 131404458745999)) (node (lf 990909030104334484) (lf 122055723565076) (lf 990909030104334484) (lf 990909030104334484)) (lf 112434676557187076642734132)) (node (node (lf 51131384569883) (lf 954870333587488792) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 108860778528776) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034719) (lf 130852622024736) (lf 53332690034719) (lf 53332690034719)) (lf 9335178535360133824700))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1409359877) (lf 1409359877)) (node (lf 10625756967207516225564) (lf 92369580261406) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268019740704) (lf 140746884644876) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134706081079493) (lf 140751448047696) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9961593097067773902854) (lf 3342663) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 10920724719606218145800) (lf 138553766936676) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12175328519692063621130) (lf 8707854072781503954958) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438324271) (lf 129755660517446) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (node (lf 105564995961000) (lf 7822257249148155150376) (lf 105564995961000) (lf 105564995961000)) (node (lf 999917328870719638) (lf 8117288053041151606810) (lf 999917328870719638) (lf 999917328870719638)) (lf 206716307144760)) (node (node (lf 103914386186389) (lf 1144021518340046878) (lf 103914386186389) (lf 103914386186389)) (node (lf 137451571470490) (lf 120955406614536) (lf 137451571470490) (lf 137451571470490)) (node (lf 1144037465621479638) (lf 140748226822176) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1153061709118554334))) (node (node (node (lf 11074183301) (lf 3277083) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453079192) (lf 136350717116456) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 9445399576558056931342) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1071983720075411622) (lf 7305793455477668479024) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (node (lf 11879653513) (lf 9298113859841822457880) (lf 11879653513) (lf 11879653513)) (node (lf 7449731087) (lf 8191093040436098662420) (lf 7449731087) (lf 7449731087)) (node (lf 8657936465) (lf 129757136912476) (lf 8657936465) (lf 8657936465))) (node (node (lf 101715631349897) (lf 13087506460) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 9445363544462503018504) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16846119067) (lf 130852219371546) (lf 16846119067) (lf 16846119067)) (lf 17114816747)) (node (node (lf 8117288054694580748428) (lf 1116999922857476160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559227) (lf 5682263784414951669772) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450695200) (lf 96768029491236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067577))) (node (node (node (lf 13355835527) (lf 3506479) (lf 13355835527) (lf 13355835527)) (node (lf 12148056227) (lf 138550545711156) (lf 12148056227) (lf 12148056227)) (node (lf 125908377215173) (lf 9445471634152094990350) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 8191345257408394657840) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 3490145) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 129754989985932) (lf 6862999529118679597084) (lf 129754989985932) (lf 129754989985932)) (node (lf 14698569875) (lf 8707655917696434176020) (lf 14698569875) (lf 14698569875)) (lf 2007251)) (node (node (lf 120409073901723) (lf 14228676692) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 84671522357256) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 122056126218266) (lf 139103322218715) (lf 139103322218715)) (lf 141304224768237)) (node (node (lf 52231030431759) (lf 1117019164512288870) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697948) (lf 87970325725196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564843680) (lf 8781641061171104284708) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304224751841)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 98966515908636) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8707655913298387664908) (lf 17114325167) (lf 17114325167)) (node (lf 15906676963) (lf 114362497499206) (lf 15906676963) (lf 15906676963))) (node (node (lf 221195) (lf 3440961) (lf 221195) (lf 221195)) (node (lf 11745419399) (lf 15034024032) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 8191237152325639897102) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 129755526299716) (lf 16980484331) (lf 16980484331))) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (node (lf 1071961176731410574) (lf 9150593952646429409308) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1098999269653250196) (lf 8191345242015231868948) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712114357)) (node (node (lf 33537319477261) (lf 878297595318222876) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 122054918258696) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 103364830920736) (lf 69825364418591) (lf 69825364418591)) (lf 14093889002893577404478))) (node (node (node (lf 2483134469) (lf 3178773) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954589) (lf 105563719991326) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 8707863078881247084556) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 1949806) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 783713206178758790) (lf 3293515) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11342766245) (lf 139654889193596) (lf 11342766245) (lf 11342766245)) (node (lf 1794187) (lf 84672327663636) (lf 1794187) (lf 1794187)) (node (lf 140203773485231) (lf 9445723866517553774662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619768329) (lf 3416479) (lf 18143619768329) (lf 18143619768329)) (node (lf 64324987297813) (lf 1135017070146060352) (lf 64324987297813) (lf 64324987297813)) (node (lf 8255152219) (lf 8117306067439661121562) (lf 8255152219) (lf 8255152219)) (lf 17249018041)) (node (node (lf 121508719730843) (lf 878307492533633076) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 140746616209416) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915530088606) (lf 9445795903220870905888) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1148555359906676926))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 6644080675) (lf 102266258800686) (lf 6644080675) (lf 6644080675)) (node (lf 9445602264933327044768) (lf 8117261024846317568014) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16711999689) (lf 8707746005082144538672) (lf 16711999689) (lf 16711999689))) (node (node (lf 945840594210685075) (lf 3490135) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11879620749) (lf 7822131141761518780444) (lf 11879620749) (lf 11879620749)) (node (lf 15034097864) (lf 107762072190996) (lf 15034097864) (lf 15034097864)) (node (lf 1657395038999380048) (lf 130856782774366) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 828750302635278472) (lf 13087604776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675319459988) (lf 8190993954647226564616) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 68725987057755) (lf 8191147086930162090010) (lf 68725987057755) (lf 68725987057755)) (lf 16846119099)) (node (node (lf 8117414157133615890572) (lf 139651400097918) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 7674512144379207122956) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212065) (lf 8781496945983028166692) (lf 123710025212065) (lf 123710025212065)) (lf 8658067521))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 116560715481146) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 108861181181966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8255299691) (lf 7305793462074738245692) (lf 8255299691) (lf 8255299691))) (node (node (lf 117108525670547) (lf 3359079) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189316623) (lf 8264979100320919928860) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 8117414150532183326740) (lf 64327672045637) (lf 64327672045637)) (lf 137455329886418)) (node (node (lf 8043618171440365453450) (lf 15033983072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 8781343808202534502408) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 8191345245313766752282) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719085)) (node (node (lf 122606352326811) (lf 1144050657881211000) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 6493992581253686394892) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 108863462883376) (lf 6778806307) (lf 6778806307)) (lf 1157564759124410592))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 286727) (lf 286727)) (node (lf 105014032031887) (lf 102264782405656) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 9445471633052583362572) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 108864268189756) (lf 15772475619) (lf 15772475619))) (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 129751902421006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 114361826410556) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190661) (lf 3539303) (lf 99516071190661) (lf 99516071190661)) (node (lf 91277957943850287122137102) (lf 9298023790048298139676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 8781532965983954173972) (lf 121510330785941) (lf 121510330785941)) (lf 8121131061)) (node (node (lf 33537319477275) (lf 16644595832) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 90169080578056) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 8707601881097975398432) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224522429))) (node (node (node (lf 1597579) (lf 3260685) (lf 1597579) (lf 1597579)) (node (lf 53330676293663) (lf 117658213859356) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221944865) (lf 108861046964236) (lf 35738221944865) (lf 35738221944865)) (node (lf 125909316706469) (lf 130855172161606) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1206980094170578948) (lf 3227973) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 9445624756539425865742) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960495) (lf 8781713136357328388164) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (node (lf 4362477615) (lf 9371972895929856196636) (lf 4362477615) (lf 4362477615)) (node (lf 122609976631495) (lf 8781713109969049321492) (lf 122609976631495) (lf 122609976631495)) (lf 16443547829)) (node (node (lf 51131384569877) (lf 1008892087766876188) (lf 51131384569877) (lf 51131384569877)) (node (lf 1414197357364871227) (lf 96766150443016) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123710025195679) (lf 108862389141536) (lf 123710025195679) (lf 123710025195679)) (lf 141304358985919))) (node (node (node (lf 9463472261) (lf 3326229) (lf 9463472261) (lf 9463472261)) (node (lf 123705863938201) (lf 136350046027806) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 81373390077966) (lf 106115557105825) (lf 106115557105825)) (node (lf 1612349146650951718) (lf 140752253354076) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 1204243) (lf 3260753) (lf 1204243) (lf 1204243)) (node (lf 97318121808009) (lf 8412526029114077249560) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 6936696429023057936404) (lf 7449747535) (lf 7449747535)) (node (lf 139654017630382) (lf 120960238452816) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10330428900450345598996) (lf 3408255) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 134702859493557) (lf 9371954901322555981888) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832853203) (lf 107762474844186) (lf 14832853203) (lf 14832853203)) (lf 8389615675)) (node (node (lf 121506840682637) (lf 1116999922052169780) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 8707863076682223829000) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 1343524) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841345))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 90169483231246) (lf 1630403) (lf 1630403)) (node (lf 15369576617) (lf 114361021104176) (lf 15369576617) (lf 15369576617))) (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684927117) (lf 9371657643955939688476) (lf 12684927117) (lf 12684927117)) (node (lf 6107603027) (lf 122055723565076) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 9445732885811436437596) (lf 958563) (lf 958563))) (node (node (lf 85232590831888008332066826) (lf 13087752250) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 81372987424776) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 8117414153830718210074) (lf 68725718556701) (lf 68725718556701)) (lf 70926889361469)) (node (node (lf 34636831121423) (lf 1144031966183538774) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472885) (lf 5903651734897633214476) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890896033) (lf 114360215797796) (lf 123709890896033) (lf 123709890896033)) (lf 8657838145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 123155503644696) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 114358605185036) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3522875) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6912598055) (lf 117660629778496) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 7305703364793423233038) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742821) (lf 130854501072956) (lf 7315742821) (lf 7315742821))) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458762415) (lf 8265096193911231774748) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206549) (lf 114359142055956) (lf 134705007206549) (lf 134705007206549)) (lf 7852564565)) (node (node (lf 51129237069845) (lf 17047249022) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622745) (lf 96766150443016) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471708) (lf 1310752) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872513900345131196))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 136349911810076) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862469153) (lf 122055186694156) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443547845) (lf 122059750096976) (lf 16443547845) (lf 16443547845))) (node (node (lf 85771370446980) (lf 3162439) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339370061833) (lf 138553498501216) (lf 31339370061833) (lf 31339370061833)) (node (lf 745551) (lf 129751902421006) (lf 745551) (lf 745551)) (node (lf 8523735087) (lf 8781587036667273412678) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642899) (lf 3473785) (lf 14429642899) (lf 14429642899)) (node (lf 12953460911) (lf 7822176178857304195102) (lf 12953460911) (lf 12953460911)) (node (lf 122060220809366) (lf 6936696432321592819738) (lf 122060220809366) (lf 122060220809366)) (lf 206716776947828)) (node (node (lf 103914654638235) (lf 1135014318951071772) (lf 103914654638235) (lf 103914654638235)) (node (lf 104466222637210) (lf 107761266884616) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202699612375) (lf 122056528871456) (lf 140202699612375) (lf 140202699612375)) (lf 140204578824415))) (node (node (node (lf 10000375941) (lf 3162395) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821505688) (lf 98967321215016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695665) (lf 8117234003248553295886) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911015) (lf 140753327095916) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (node (lf 11342749833) (lf 8265006119719660945432) (lf 11342749833) (lf 11342749833)) (node (lf 5302181903) (lf 7231862348601457147924) (lf 5302181903) (lf 5302181903)) (node (lf 8657952849) (lf 140751448047696) (lf 8657952849) (lf 8657952849))) (node (node (lf 88520954912905) (lf 10201686040) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 9372063005305799114848) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 120956614574106) (lf 16846151899) (lf 16846151899)) (lf 16980599019)) (node (node (lf 121508719730837) (lf 1144021520219095098) (lf 121508719730837) (lf 121508719730837)) (node (lf 11658900734477227950108) (lf 8117206980551277395980) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332555735073) (lf 130852890460196) (lf 53332555735073) (lf 53332555735073)) (lf 8658083937))) (node (node (node (lf 13355786375) (lf 3457321) (lf 13355786375) (lf 13355786375)) (node (lf 10773348921001831055364) (lf 123157382692916) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1459212463387459588) (lf 8191093037137563779086) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 126459139653800) (lf 129754184122416) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103365905514636) (lf 7822203199355556839452) (lf 103365905514636) (lf 103365905514636)) (node (lf 14295916691) (lf 7231916391796985692180) (lf 14295916691) (lf 14295916691)) (lf 1666398940121808978)) (node (node (lf 102815008792731) (lf 1638539) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 8707529810309797806088) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 108861986488346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792889672658288700)) (node (node (lf 52228882915343) (lf 1117018065000661092) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 84671790792716) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714698912) (lf 129753378816036) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304358969569)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104910) (lf 86871887822876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 96766418878476) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 129755526299716) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 900812294652502148) (lf 3350935) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15503532199) (lf 136352327729216) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 8117414147233648443406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441399517284) (lf 114362363281476) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855780697969049742) (lf 8265105201110486532124) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269653364884) (lf 129752305074196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980582645)) (node (node (lf 18143888187405) (lf 711654512359882780) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 114358336749576) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 140748226822176) (lf 69825498701911) (lf 69825498701911)) (lf 9445872510601273245884))) (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 10625756967207516225560) (lf 95668115193886) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228420168508112928) (lf 8191345237617185357836) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 134706081079461) (lf 1802332) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9961593105863866925062) (lf 3162443) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 10920724719606218129416) (lf 138553901154406) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1794243) (lf 8781650056275731136526) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 130855172161606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 90170288537626) (lf 1794139) (lf 1794139)) (lf 206716776947768)) (node (node (lf 121506572230805) (lf 1135014319756378152) (lf 121506572230805) (lf 121506572230805)) (node (lf 137451705688218) (lf 122054918258696) (lf 137451705688218) (lf 137451705688218)) (node (lf 1008928926708973726) (lf 8191345248612301635616) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 1153061709118554302))) (node (node (node (lf 13221666949) (lf 3326235) (lf 13221666949) (lf 13221666949)) (node (lf 1008911880453062808) (lf 138549740404776) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545776) (lf 84671925010446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16711999717) (lf 107763951239216) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (node (lf 12416524425) (lf 9298275989428408090648) (lf 12416524425) (lf 12416524425)) (node (lf 1712209) (lf 8707601874500905631764) (lf 1712209) (lf 1712209)) (node (lf 8657936433) (lf 130856648556636) (lf 8657936433) (lf 8657936433))) (node (node (lf 720660063086346376) (lf 10604339230) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098981675520925860) (lf 78074452492296) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9224371956933029675162) (lf 7305703371390492999706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816731)) (node (node (lf 8117414157133615939732) (lf 1135014321366990912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 5903624713299868942348) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976316379168) (lf 8117360116132747804708) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70926889590881))) (node (node (node (lf 13355901063) (lf 3522863) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436579) (lf 139650057355316) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276696404162) (lf 96766553096206) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 8707854091473201627184) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (node (lf 129754989887628) (lf 7084360458003596869660) (lf 129754989887628) (lf 129754989887628)) (node (lf 8043744303020015894674) (lf 7231970434992514236436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056419)) (node (node (lf 6862900449933387776138) (lf 14362435670) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 8117261021547782684680) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977949) (lf 129752707727386) (lf 123709890977949) (lf 123709890977949)) (lf 141304224768221)) (node (node (lf 86441664369572614550798358) (lf 1135033563021803622) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 6936696424625011425292) (lf 1564735) (lf 1564735)) (node (lf 1153045214430625952) (lf 8707863092075386617892) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224751809)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 18144022470681) (lf 102265050841116) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 7231970430594467725324) (lf 17114325151) (lf 17114325151)) (node (lf 15369789637) (lf 1622086) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155211) (lf 3522881) (lf 1155211) (lf 1155211)) (node (lf 15503581351) (lf 16913072252) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 8707745986390446866446) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 130855037943876) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080579607) (lf 3506547) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 9298167905236374257692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 8707854076080038838292) (lf 1761367) (lf 1761367)) (lf 16980549861)) (node (node (lf 51129505521677) (lf 878300893853155356) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 129751499767816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 8117414157129253093408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 14093889002893577273406))) (node (node (node (lf 4630618117) (lf 3195157) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910169) (lf 13423067166) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 8781650055176219508748) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 2097280) (lf 1892455) (lf 1892455))) (node (node (lf 86871016292486) (lf 3342667) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318121824393) (lf 6641530511643681980440) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925259) (lf 6936669407425293664276) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 8707863110767084290118) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619751945) (lf 3441021) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363716799950966136868) (lf 1144024269400817728) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241869851) (lf 8191093043734633545754) (lf 6241869851) (lf 6241869851)) (lf 140754200461496)) (node (node (lf 88521223348365) (lf 954870335466537012) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 8191345235418162102280) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 103365099356196) (lf 1843297) (lf 1843297)) (lf 2105473))) (node (node (node (lf 1006706695) (lf 3211553) (lf 1006706695) (lf 1006706695)) (node (lf 11208532131) (lf 105564793733166) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 9445426598155821203470) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16711999657) (lf 8781532981377116962864) (lf 16711999657) (lf 16711999657))) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (node (lf 15906250917) (lf 7895918118056491204636) (lf 15906250917) (lf 15906250917)) (node (lf 1712328) (lf 108861583835156) (lf 1712328) (lf 1712328)) (node (lf 1657395038999380016) (lf 140752387571806) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 828750302635262088) (lf 11678081070) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516153) (lf 8707502788712033533960) (lf 516153) (lf 516153)) (node (lf 68725718605909) (lf 8707655920994969059354) (lf 68725718605909) (lf 68725718605909)) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 81373255860236) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490641) (lf 107763145932836) (lf 141302345490641) (lf 141302345490641)) (lf 70926889394241))) (node (node (node (lf 22541666164743) (lf 3473717) (lf 22541666164743) (lf 22541666164743)) (node (lf 12148056197) (lf 123157785346106) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276495052932) (lf 114358739402766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355992209000642732130) (lf 107764756545596) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 117110136283283) (lf 3408231) (lf 117110136283283) (lf 117110136283283)) (node (lf 61026184060943) (lf 8412553052910864777244) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995510293) (lf 107762072190996) (lf 51132995510293) (lf 51132995510293)) (lf 2007157)) (node (node (lf 8043618172539877081226) (lf 15302418532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 87970057289736) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 8781641055673546145818) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069)) (node (node (lf 88521357582479) (lf 85772107743256) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 7231862344203410636812) (lf 8523358271) (lf 8523358271)) (node (lf 7181492323) (lf 1441840) (lf 7181492323) (lf 7181492323)) (lf 1157564759124410560))))) (node (node (node (node (node (lf 548871) (lf 3195139) (lf 548871) (lf 548871)) (node (lf 122606218076303) (lf 105563317338136) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 103363488743436) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 1540156) (lf 15504007331) (lf 15504007331))) (node (node (lf 110511187370117) (lf 3506487) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751782947) (lf 139650460008506) (lf 2751782947) (lf 2751782947)) (node (lf 12027736550504384708614) (lf 130851414065166) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846282987) (lf 120958896275516) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 3441003) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524477583) (lf 954873082634993692) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112149942421) (lf 108861583835156) (lf 117112149942421) (lf 117112149942421)) (lf 8389566565)) (node (node (lf 51129505521691) (lf 16912572540) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 8191093033839028895752) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197329564) (lf 107762877497376) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104664527069))) (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 35736342732825) (lf 123155772080156) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567473) (lf 114358605185036) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443613413) (lf 140750776959046) (lf 16443613413) (lf 16443613413))) (node (node (lf 147335430619140) (lf 3260741) (lf 147335430619140) (lf 147335430619140)) (node (lf 26940786663433) (lf 138552827412566) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 114358739402766) (lf 13490495625) (lf 13490495625)) (node (lf 8523735143) (lf 9445795923012080205892) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893319) (lf 3408249) (lf 10268893319) (lf 10268893319)) (node (lf 4362477609) (lf 9298275991627431346204) (lf 4362477609) (lf 4362477609)) (node (lf 118211661586583) (lf 9445795896623801139220) (lf 118211661586583) (lf 118211661586583)) (lf 16443416757)) (node (node (lf 51131384569869) (lf 1008913529384468508) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104751533025091610) (lf 8781442887394336833544) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202833862871) (lf 9445624766435030515744) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887647))) (node (node (node (lf 10000343173) (lf 3375385) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454621) (lf 138549069316126) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 6936642382528994508814) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911075) (lf 129757271130206) (lf 16040911075) (lf 16040911075))) (node (node (lf 1543675923) (lf 3293521) (lf 1543675923) (lf 1543675923)) (node (lf 11879653541) (lf 9150395792063801491480) (lf 11879653541) (lf 11879653541)) (node (lf 5436465167) (lf 87970862596116) (lf 5436465167) (lf 5436465167)) (node (lf 8657952877) (lf 122059750096976) (lf 8657952877) (lf 8657952877))) (node (node (lf 88520954929301) (lf 3441023) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 9298276011418640646208) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 108861986488346) (lf 16846135515) (lf 16846135515)) (lf 8523833403)) (node (node (lf 121508719763613) (lf 1135006070465912884) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 9445804897225986129928) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332689952801) (lf 120957285662756) (lf 53332689952801) (lf 53332689952801)) (lf 8658083961))) (node (node (node (lf 9597689991) (lf 3375401) (lf 9597689991) (lf 9597689991)) (node (lf 55528088969251) (lf 105565196386356) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 7231862345302922264590) (lf 1728707) (lf 1728707)) (node (lf 16711753897) (lf 8781587024572645507120) (lf 16711753897) (lf 16711753897))) (node (node (lf 46732801155093) (lf 3293533) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349221) (lf 6862945485923151052828) (lf 15906349221) (lf 15906349221)) (node (lf 6107619411) (lf 129752305074196) (lf 6107619411) (lf 6107619411)) (node (lf 1007715) (lf 8781713149551467921500) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 12886040640) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515687) (lf 6936642379230459625480) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 107762474844186) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68726792364093)) (node (node (lf 52229017165839) (lf 1117015865977405536) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559197) (lf 84671790792716) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474209) (lf 8707800041680603316260) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002361)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 7010483411371519295630) (lf 136349643374616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575583) (lf 1146892) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520133) (lf 1605700) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 900812293645844612) (lf 3195197) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11342766243) (lf 123158187999296) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789314) (lf 96766553096206) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389501035) (lf 140750105870396) (lf 8389501035) (lf 8389501035))) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403519221903) (lf 8412670146501176623132) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704470204565) (lf 8117504222524730900500) (lf 134704470204565) (lf 134704470204565)) (lf 7852564533)) (node (node (lf 33537051025421) (lf 878287699444989976) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 103363220307976) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 120957017227296) (lf 1826911) (lf 1826911)) (lf 9445872513900345000124))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 10625612834976808796184) (lf 138548935098396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268288241712) (lf 129751768203276) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547813) (lf 129756331606096) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 10920724719606218145828) (lf 139653010145376) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647179) (lf 130851414065166) (lf 647179) (lf 647179)) (node (lf 69826438324327) (lf 120959567364166) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671546503) (lf 3506553) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 8265006123018195828766) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211594469526) (lf 7231844337501482516506) (lf 118211594469526) (lf 118211594469526)) (lf 1693423836756607032)) (node (node (lf 121506840682651) (lf 878300893987373086) (lf 121506840682651) (lf 121506840682651)) (node (lf 137451705696443) (lf 108860778528776) (lf 137451705696443) (lf 137451705696443)) (node (lf 122610245099679) (lf 129753110380576) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824383))) (node (node (node (lf 11074117765) (lf 3195163) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773784) (lf 102265856147496) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 8191020979543525720078) (lf 141300197695649) (lf 141300197695649)) (node (lf 15503777959) (lf 140753461313646) (lf 15503777959) (lf 15503777959))) (node (node (lf 10109185061857406386195) (lf 3490133) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 101716705222793) (lf 9298023787849274884120) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449862223) (lf 90169885884436) (lf 7449862223) (lf 7449862223)) (node (lf 8657952817) (lf 8781650092559614853200) (lf 8657952817) (lf 8657952817))) (node (node (lf 101715631349909) (lf 13087473688) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460757) (lf 76974940848136) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070875) (lf 122056126218266) (lf 14967070875) (lf 14967070875)) (lf 16980599003)) (node (node (lf 121508719730829) (lf 1026927930309902400) (lf 121508719730829) (lf 121508719730829)) (node (lf 11658900736126696718364) (lf 8707502790911056789516) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010313249) (lf 140748495257636) (lf 70925010313249) (lf 70925010313249)) (lf 8658083905))) (node (node (node (lf 10134610055) (lf 3506473) (lf 10134610055) (lf 10134610055)) (node (lf 10773348927598900822020) (lf 126455917625396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1459221259480481796) (lf 8707601871202370748430) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136354878521512) (lf 130853695766576) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 83418980840616371656237074) (lf 3342687) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 129754989985956) (lf 8264925057125391384604) (lf 129754989985956) (lf 129754989985956)) (node (lf 14698602707) (lf 96766955749396) (lf 14698602707) (lf 14698602707)) (lf 2056437)) (node (node (lf 120407194837147) (lf 1638595) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 6051225685288554807304) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 8707755000186771390490) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672121417788)) (node (node (lf 52231030431771) (lf 1135032463510175844) (lf 52231030431771) (lf 52231030431771)) (node (lf 139100905971869) (lf 8117261023746805940236) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564941984) (lf 130852890460196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969537)))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843072142) (lf 92369446043676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 8117360102938608271372) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 130855037943876) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 106507) (lf 3375425) (lf 106507) (lf 106507)) (node (lf 11745419427) (lf 138551351017536) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614661) (lf 7305793436785970806798) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639781) (lf 120959433146436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071961176731410598) (lf 9371909845535072895004) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1098995421161226388) (lf 130851816718356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712114405)) (node (node (lf 33537319477269) (lf 878288799225069596) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416524441) (lf 1114120) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 96767761055776) (lf 53332690001951) (lf 53332690001951)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3391763) (lf 4630585349) (lf 4630585349)) (node (lf 10625756967207516209176) (lf 98966650126366) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691421857) (lf 8707854071681992327180) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497435301) (lf 1818718) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961593105864873598986) (lf 3195211) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318121824421) (lf 138555109113976) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 9445732842930482954254) (lf 1925315) (lf 1925315)) (node (lf 140203773485287) (lf 140750776959046) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 64325255864341) (lf 9150539925943575281722) (lf 64325255864341) (lf 64325255864341)) (node (lf 6376104027) (lf 6493992588950267789338) (lf 6376104027) (lf 6376104027)) (lf 17249018101)) (node (node (lf 103914386186381) (lf 1144021519011135528) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 129751499767816) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479582) (lf 8707863089876363362336) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1153061709118423230))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 139649252048936) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 6936669404126758780942) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023753) (lf 8117450194722365145136) (lf 15504023753) (lf 15504023753))) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (node (lf 6789194545579406164104) (lf 9372080980121890029592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184724396580942) (lf 96766955749396) (lf 184724396580942) (lf 184724396580942)) (node (lf 7315529777) (lf 140752253354076) (lf 7315529777) (lf 7315529777))) (node (node (lf 828750302635278484) (lf 13087522846) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1098981675520925844) (lf 78074452492296) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810525) (lf 96767358402586) (lf 1810525) (lf 1810525)) (lf 17114816699)) (node (node (lf 8117414157133615939724) (lf 123158725681248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 6493920523659648335884) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 8707655926492527198244) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590849))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 12148088997) (lf 105565599039546) (lf 12148088997) (lf 12148088997)) (node (lf 954873085387358340) (lf 103363622961166) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742819) (lf 8781641067768174051376) (lf 7315742819) (lf 7315742819))) (node (node (lf 99516071190675) (lf 3391845) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062952877964951692) (lf 9297969746852769595420) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1744981) (lf 7305757411287486660628) (lf 1744981) (lf 1744981)) (lf 2056403)) (node (node (lf 8043492070650799079562) (lf 14362894422) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639465) (lf 8191047997842755108872) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766869) (lf 130852219371546) (lf 139103053766869) (lf 139103053766869)) (lf 141304224768189)) (node (node (lf 88521357615247) (lf 1144040762276560998) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 87970325725196) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8781713118765142343716) (lf 6913040483) (lf 6913040483)) (lf 141304224555201)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 35736342749213) (lf 105563585773596) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 8117414146134136815628) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 120959567364166) (lf 15369789605) (lf 15369789605))) (node (node (lf 1171595) (lf 3547567) (lf 1171595) (lf 1171595)) (node (lf 15503515783) (lf 123159530176596) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 9445615749340171108366) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554371817700) (lf 140750642741316) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838675991) (lf 3539315) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 9371954881531346681884) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 8781641052375011262484) (lf 52232641470535) (lf 52232641470535)) (lf 16980549845)) (node (node (lf 51131384602653) (lf 954848892238331932) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 130851011411976) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 107762877497376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14093889002892771967038))) (node (node (node (lf 2483200005) (lf 3227925) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954585) (lf 116558836432926) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171377) (lf 9445732841830971326476) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808365639) (lf 122060555403356) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95667109314694) (lf 3178833) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879653543) (lf 7822122132363240767512) (lf 11879653543) (lf 11879653543)) (node (lf 128657491771530) (lf 84672327663636) (lf 128657491771530) (lf 128657491771530)) (node (lf 139654017663206) (lf 8781650087062056714310) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 31338296188949) (lf 3539325) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363716799950966136852) (lf 9298113881832055013440) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8255168603) (lf 8707601877799440515098) (lf 8255168603) (lf 8255168603)) (lf 2056315)) (node (node (lf 103914654638229) (lf 1008913530995081268) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860085) (lf 8707854069482969071624) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 107763145932836) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841401))) (node (node (node (lf 4764803079) (lf 3277089) (lf 4764803079) (lf 4764803079)) (node (lf 15235063971) (lf 13423198254) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 6936696425724523053070) (lf 565315) (lf 565315)) (node (lf 15503794345) (lf 108863462883376) (lf 15503794345) (lf 15503794345))) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025421) (lf 8264852999531353325596) (lf 12685025421) (lf 12685025421)) (node (lf 1835217) (lf 114359142055956) (lf 1835217) (lf 1835217)) (node (lf 1657395038999150640) (lf 130857722298476) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 466983) (lf 8781289765007005958152) (lf 466983) (lf 466983)) (node (lf 68725987057749) (lf 7231970438291049119770) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 18144022454287) (lf 1117009268907638868) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 8117234002149041668108) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025113761) (lf 8707745998485074772004) (lf 123710025113761) (lf 123710025113761)) (lf 8658034785))) (node (node (node (lf 9740061028098481635332) (lf 3522869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15369412773) (lf 125356808634426) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1163278) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8117450201319434911804) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 3424615) (lf 86321931657349) (lf 86321931657349)) (node (lf 61026049777679) (lf 9150422815860589019164) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 8117450179329202356244) (lf 64327672045589) (lf 64327672045589)) (lf 8389599349)) (node (node (lf 1286173) (lf 15436177510) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 8707583853505326350344) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 8707863086577828479002) (lf 123709890928797) (lf 123709890928797)) (lf 141304224719037)) (node (node (lf 105014166282383) (lf 86871619387416) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 7674584201973245181964) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 120958090969136) (lf 15504023779) (lf 15504023779)) (lf 1157564759124213952))))))
set_option maxRecDepth 524288 in
private def p31094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffa83bc1251ff541d681888c0a0e7205441ec935107941c625184d8a0df0db4229505f88c6417c2c2506d8a12140c82e4f4f824a3d3a835c82510be08da82fc5090a06417a834c5b3026214ba41fc923107d419e49488f0909b213449988a091af24ac46b506585220c5a831c22f109a24cc42d4fe38a863f8a830c2371192218644a8860a0bf12fc82ec6870d0a1bea82dc201201d030604f80c0a0b310941194ebf85060d1c1b84eab919a3ab42678eaa919b13142618ebe909321244665057819203aa82ac1c10b0d414e2f284daa0a304dc088500f8bc2403a827c7b10b6d4136024815305920252825c7a70d85412620a90478ea20eba822c4690df5410e02280ac911f24d444750418726114a7e0c5c10ad512be25784ad1f8140fe2f484dea07b053c1b8503b80ce3d1a81cc759075d40de2ee84de9053225441450358f421b0a42fc90d10bd40ce2e88e26a06324d44704885910a0d8a80fc09f203e003c05e502f8a8616da816c5430f4e17642db502b898e3282814c71f0f19408604e9020a04f118c028863108f1409605080d30f29408e04f902180ce02f280fc09f203b0714056501b8062029a052c0a5103e20844998935109a20540b28003010540662e88ed6a02f071c12a50158e721bea809c03101053eee0c18ffd01923eea429c90d10a540462e68e34a01f1e9c2db47778eee1dfc37d500d9216239a805c43d089e0dc2804ced10b9a36b2803c64b0932124a43bc8ed10ed401610085b4a007232447484d7095a15a27dac03d1f69400616a815101213ffe02a850b08ed3ff604b8039032a02927fdc08f011a0e5c0ab4ff983fa07fc1b84ff785163baa485c8ed12153fd602b847a9fe70e5c0ad4ff1897216d27f7c12d0a593de620b8f789fdb0f5c1ab8355075a014c13980d300593fae3a087c10d5a1e6a7f4c1011fcf0e341ab4fe5810220ae4158933102508661b4836504313e667cc89829fc7176c2c448bd917a12ca7f0c8a311813f7e01e8fdd814e3f6e26b8fd9905222544644fd7882a0eb27eac41108a93f4e05388230106205e49188169fa31bbc39e4fcb862a0a7435f4f9b897616dc7e585b292833e6c4a04fcf91320cfa7e6c39b1e4126560e989949f97028404f840f0262083a7e4c161074d3f1e1b48365041d250e4a189409f8b15040f681649f870db422d4fc1819205927dfcfb3014d3ef641688a3926a228a7ddc1651e0e207a7dacfb501493ee60988fb789d214ba7dac46d1f6720a444a88aa9f630044010825507ca043a7d7c8b1124620ba44ec89d113e24fa445c94311153eb620c83149f57259c4c187cb13153e962068fa49f53186c37d4fa7842a0cfa7d2c291065e0c527d1c6f70f1d3e8620d86c091a71c0c78087331f36234a78ac2af06c63c54433462f8c5e0a0a28dc1f506c6146c42b4f95834a2fba43fc4171f29203e407887e9f3f24ec4664f9d87ca0e24390835691030d8c39988811f37250c4924f91870a3e427ccc9870fae259a436c91510d93e5e050809f0b5608427cac0a11f271d5c1da489b913624a649589289efb02847be4f9185663e3e3998f8d90da24544964f8b87120d5a65ec183197932e665c818f1989085643d8926842308441b682149f1306345f24f87846220847c2c93510b93dbe20e8f6e9f0732f40c88cfa9f031c843c74f7f901e22727bec40b07593dbe050809f02623dba480c8d9122a2402424c93b1091245e42381449023204448b86ec9ef721ec4244899913221ee49d887a9ef31d5c3db4f77902222041b1486b925621aa47dc94311f53dd60a283631e2a211a489c91512253dce0ce8cb89ee30c241b8484b8322060c664480d901a212a7b7c5b104313db63ab86fa9ed723ec4a188669ed3250c469431b8e961ed218cc31906d60c6a7b2cf6501d93d9e12e82a09ecb229c420c90d10813d8e27485168f2b15240bb47918f2a1bbc3c84f618ea20eca22ec71f0f25057637786f70a2905560ae836902a9116622e836508b13d7e5a287e116993d760e2805101593d6e3f88f5988221eda7abc15b02b23d560de8f509ea7040c7a8c09d009a02b27a7c393047a056a7a6c44d08760dc2484c909114b248c4524f4b809a072c0564305860a0d8c438851b92562212249c4650925144e28986f30a353d2637786f70a213d1e04f80be9e8b04c42d8841d1e8714b437b87b69e83117c40f88a108da13dc055817f0b15202e0538823101622942374f3f827a346279ec8251e7724344724f3988be18542374f3788be1854021846e9e6b0a6414b86c09e6719fc25f4f3186aa0e34088426f8086117c237826f1e5f22a4432c8ed10c93cb62a586fa9e570bf478f4f298a9e12fa793c7670d29029e04b80a69e4b010c791c2a900be020a790c7150e793c7e04c80b49e3b007400a8f1b85a6023a78cc5210dda235449d8918915b24cc4564f1786c621e478ac94311013c4e162808e9e23018c05a4f0f859a023a77fc41d0e963bfa786c81f1e1724cc4154f0982960dc2783c93310993c16427893510593c0e48588ed104d23ce47a88f29e03138c2904eff8b561fa43db40f581ea03fc0164efd8726090c0ab4efb87f608942194ef98d7a3bde14e86529deb1aa414683029de717dc30c4ef1825214b2777c2d1057e0dc2776c375077210ba775c5f70c852b1e1ba837f158d) (ReplayFast.packedGroup 6 0x19243055165871e1cf28b1c0d509e945861549149a29242c208cc4851f5e3c42089c1190026044a8afc61f22a54576154915ba036429480946978c4218cc23980d70b161a5c25f51598aa21bea8abcf15061e02fc0ff81fd1ff23bbc2258332a2ab23f445d8618a2a71a7c84fc7870ef2035c84f86faa2a307dc879514f8826411a8a6d0a50155452e7929149a14a406a8a3c1a309fa246a8a2c1ed0165450e27e80eca2833c34788513f8ef61bea89ec7810d3d44ee27e846ca27313bc2d6852ca26f077420f8252a26b1d7c34f513380ae18dc23e4757900620043a587ba882f105c3ab87ba9f53189c7d448b58c3223dc45a51319ff202f4060806f06160dc2897c0bd00de0dc287dc4d321f544b62a088bd10aa0592895c5370ad13c260a98f08a25314a409a5127905202aa892c81f0155448e4579121904202aa884d1092229447e166808aa23b13b406d511b80da023288cd00f0f4e43e288bc7a70b654456064818d02c9444e3ad908ca2230dc4095812f0059443e78580b290a7214c41880b283f307e40bd910d875e411c37b86ef0a2e162a885c75f0d29442642690e0a20f192c2475105914214f441c4271807e09c4078860d09ee11f2881c4b9201d440686a846ea1ff237c2b450fd80a202b287dc05d1e5543e625c86bea1ef1eec3fe461f84be187a87ac8ed11f943ce0d490dca1e30b4c19944898a3a1222877c30b075d43b629b88bca1d7141c37d50e988a20cca873c1a3007202aa872c05508f924ee258856a8c7306a449d46258c4a18e437d50e38a9e403a870c4fd08e105a629e80c902d1437e02482c5011543760698176a19310e486450c7806202aa81ec0550a1611f281ac30f1e8d400677783329f8b12647ff4fbb8c961b027dac05d0165051e0a3903c9f631934335461f8c3e191c3054f15861e0302776c05d1e3d3aae03980c29277034c08849398b6e24d63ab8417075d24ce17e8f10925707b44668923800602ca167c64b09250af615e82cf06e1248603980bc923f017440f8f0b1e3d24760188f149237025c7da491981363eea48ac1bf1f61202e01e880a920f117c86348f98d0e40d247ac0472001233604d8fc490970624425446d88be11b2238c45f08e111be22f846e8913118424441638136058a0b4c09b02d1059e04d816689031184240448788c2121a242c4610909059604d8164816f026405b40b1813202c2059c0990165120e2308482913f0fdc77640a9812e02a2055c0970155225675584c11199033e44f80ce911b227c4464875913e21d2442c92b1109224e44a889290ab225442a4845912a211241ac8951069221e49a8886801b24d40064863926a218a46dc8f511b5233e47a88ce91ef245447c48ed92762462403c93b100d23ae49d8938917724ec47b489191da2242404c923101122c649188b0907324cc41c48059266201245cc93311d51c4e49087128ddb247c37648b7923a1bb245ac91b0dd919f6483867c896722e42594887916e12ca441c8bb096520e645a84b286c7221c1b1483791060d8a067c839019d201e41b80ce801b201c006480990120032402c8050019436e0d580ac9e23133404c8f10a1b3012c23c4feb880e3faa7f7c4f11fdd3fd62318ff48f2b02843ca4179814205e20bac0a102e905ee050817a82fb02840be449588ca1252247c465091d030e04f80c2958f0e045634177814205da27ac46709e9124623284908c1711a4305447588c611d223ec46308f911ee231847a88f3118c23c40bd813e02f2056c09d01593b3e2318ece9fff118c7ff4f4b813a3d2a86bc4f70b0d43564518814a1a7192437d4ecf80ae142431c847c81af151c76740bb813e07dc3ca82510036035c21c844b017643461838370a19f187431686faa19b150c2ed9004a1970c3c36050bd829a42f2864c44b217d02d6031809908c2205441688af0102020c05980b50906047c20282891e29431e01e86151015431604c8815105a0204059813703ba093285fc069217d430e21c830d0665430631e866ca17f01ac1b850bda172044280ec09d20393c56809808107063c5285dc5430bb616d285cc01b01153dae7b582aea08702740e29042903b225440e4f5d813a3d7204ac2d30127024c0078094a16f178c26f50b5895a42ce3b3856aa163017c80950af85960dc205fc09f00e20c4405f50ad8e3a1e4a855c20306e13b3e2a286fa9d573aac26484cb1d9d403680686949f0b0b541b8488986c6227c444484f926a213a470cf8511c117fe338866f0bfe194a854c4ab0cd911de2318476a0fb027c2a7820720f9429e8538bf517d6061c60f50a7a14e060c0ce8d64a14f36740c88d2ca14b2054410c9351041428e1cb8370a14310b43b08a96a13f119c25f509d88c6015c23c490d885a3a3a472c8e5121a229a84dc5430b0d41f683e817697e3426c61a819317e1426e0c781a71af542663aa87b6a12f179426f40a58062029284ac5df09bd424e0338047011542463d483130d85423e8238588a11b10541d84be597ca066c0c2819f17dd2f9684681a703262f92846cbf9031e34ca845c767152d42262e7856aa10f143437d905d08d212fa842c5d709bd23fe49588fea1071ffc3c987151001420639d837092332464376507f809a06c40698116a0fb006c05e485991ea216283dc2f903ba030283cc463094e)) (q (ReplayFast.packedGroup 6 0x20a986c18f01514c2e03a8492a613014c0875307a31e233678288cc90cb014c4328110a60b42fc0485303903e029a887c05d221e207a980c3cd07960dd41a052ff83ba16d297ec92302c94bee0c8853d02c94be60d190e725ef3cf42b452f5a4a62304451913aa16b173485a52f38a6e130c44352f19046208445288c108da135c27b85bd0b194bbe0318484a5db106418b51f3830247ca975c12f024a0232974c03d24ed4b9e79d856ea5cb004c05652e3835e1e52970c063090505a60b480f1077e15b296fc7670ad9445629e9114a5bb23942b652db893e136a449c89311d14b6642a88e8a5af11b496ac8e50ad14b4e0fb80bca5a30c1c78441f983f205da967c1510686043a966c05f09054b2e0c891b1807a02aa41dc13d03020324076883b1e163c1c8d852c98e021cb27adc74b0b4e3d6a963c54f02f14b16016829706e14b0e3a6874f097d4b061cd815aa57f101c3cd52bd86264aee0ff80c0a573128403682cea56f07142c3480b88be202a95ac747074d4ace12383e308ad4ac60398f46a55f1d043cd43ef87de3fa2956c0e7028948c63a587b69f8314dc7e051c3813207b42a0923101653ce64118821114a3ce48e1846ea557150c25f52a98076029a953c7a70d894a9620e87baa5471b7448888d791fe235c950c6430dd6148294fcff10b6610743da529d9dde19aa8e1c05f102a22bc0408083090a0e0c8e1529b8cfe1a7a94cc81720a1487e02f8537243d4a5e436887ca403480486e52958bee050c434c2af10d21862949c05f229a00dc22f8815115e2304040848309ae04ec2e382290156246c4118f9f114a1c3423752918402094a05dc1af01754a3e2a185b4a51b06bc945c5490b0d4a267798869917621a2943c4b90b0d4a160378f4ca5071cbc44d842ea503176488b519d80664672875c50f21d549fe2a7927d8362437293dd2791fb2494a93cc03124ef06740555275a4a2135a939c54902f549c68878812a4df064429e8568a4db06a40fd90dca4d718a481e5269840202f2933c20104a149963c085e70b12498e25c869ea4c31be4344525f8d061a04284925d8a061bea92dc4c724ae135a92cc8351191495e45f8f0b1f6949560ef80b2a4a7173426b5251903a232241bc00d100e20da927c05f229b00c48a6524d8f021612925c8b11185492683a856ea48f14f4443512d819244b2922c2011e29490e0198817233949062ec8588a47f13440f380b6a47b0e340ab523b9e16488291cc54f042d48de451846ca46b19fc36152338b161d343445231906a22f2917c037099a3ed47de846ea43b1c9490e486581a20dc2136c46f115222ac432881d04da00160028082a44f00dc913522d875e1d6425f43b18ea20ec2797cf2f04d948ae40e8082a4534344105c20b0179489e792861522014896001807e8c4315342a586209107242c441522380861854238522180c613340595051806e11b48288080a43f14ec29c80370906020408f921ea0a313dc828521f88da11bc241848509f617dc78c521d84fe0d528c8c4a72321486e3d386bea433408420c903aa42f083481052158b3a1474248521382f641240bb4f2b89a63caa908c1b90159483e27e913b11ca44aa906c37b0e5d482e1b78316a3af475c3ca5207914e22ac420881d240e03b2904c5890b0e1c7c3a686faa40f000c040520581924732901c05d0082467486ad0d52275480620a817aa277010489d51ff91d61daa35cc33307361ae433751fd89d214528fdc15d0d1146de0f385c3236d188631086330df547e679d84b2a3ef44ac8d691f5906a23a28d8c05d236147ce019805d233a2054409884f1e1646c283bd077011947be0ef8fb48c0f0a643038262857b019c86882bd23dd47c61b891ef82a2424a8f6c1310a613e161608f84a3d715048f4c4cf1071434605e90d11e8d211642288e8a3cf104c1d751e586220c4c1b851e38a0a45fa86fc06721bd4786105820d06e1477e28e8480a1a3106486851dd89e214ba895c5c32255476e0da91d981a605ea8ebc205207312fc81c817aa3ab150c2c251d3902a2084863427584ea00b28e8c3650425473e12e8370a39b07848e5c54102c945360ca914d23394726242848709921482312c0570aa61544312847ca38f081485551c58a0222de46788b6a3870a2c7b58ff69f3f138c29085011f3e23528e0c88911ba148478085390ad1214e29e81df10a605928dfc151217d46f600e8282a377050c44488dca373119479951b7a35a08c48dac85f106146ce03b8370a35b13448d651b183be12be25780b2a35f032407651ad83ce02ca8d5c063099a077c0c191a981663c3405551a78cfe3ca60508f28a34b04f44fe51a38c6e40f28d0c05d0101467e8c180aaa33b04f4040519b808a02b28cccfb321c1465e055919590822092428c83f10a1464e3c08f20a2cb1c6c8b251918c52436288fc049223d463e26881ed016d46360878727022142363a8908ca31708048115189817e3fe481151878bce16228c2c0a723073ecc23751819042029a8bfc6830d021bea8bec10f02221c9c1aa517b8ebe14d42b651798e4a0d6a8bbc0c9031223328bac48505f218f43605173905222f28b8c0d70df61a0c25f515f813e19fc315915ea2df1834237516d88c612fa8b5c2a301053eee33f8fbaa2d343ec415807ea28b13448a251678df6) (ReplayFast.packedGroup 6 0x22aa8f4c53723d14fde0339034a7b308f49a7514f87ba453a10ad3d9042a48329fac0d302e94fce35d84bea7e31d143b653ef8e0e1d14349876aa14f1c3c19f4be597ca429a7f3c59726e1041e39381071fcd4fb614686a91dd53e6e25d8f9b047a16da9f5c70127d30e1439753e7870a1cd24a6c40312994f9625e809f1f960c629f1c6951e0602a243cc88b10f14f861be87050fc24a0a9efc41306294f7637f872ea7b71c2c19f53d98e0a0cf29ebc38927ab1c841aa53d38fea0e5479053d18202055a9e7c10103a14f26390878ca3a7106c3dc519787e6104c1da517588261b0a887d10f218d44864a1879a8e631cc43b688eb124d032e04e80cb181d27860c781a1197d26ae3c2858892eb1d1c3ce497183ce35ca4b6c9ab0865259e018805d12bb474c041494d8e8e16643ce4915893a0b3a438c40f08ad177e1c7835687a30e3c38d8354874313348ba40cb813e31fc48a895107d624544a889e1129a465c19a84bd013a004400c8e070bbe107c1e88f8b12c625c41d09121011625645cb8383006201740558827103e22447858f07115a24ac1e780cb0ebe21c417682f304fe1a7a438c96d063e0cb44ae8289110a222443888dd1dea3c044bf848712ea122c70e45df92ce177c17c912112b20c841998dfca78f221443883028197047406584ad0165448625e809d071609dc17a83550e4a1c8434f45dfa32e24544f0809d002200644ae85df172e022c13b832b05d9177e8908e37006202ac40f8f0b01623bb40ee81df098e363471485df04a54f1617c83329f171c9c0868f8a922b02846a58915032238d29dfd3bf1a6206446d553bf830606746b84915a78e24546c64fab9ac6060c6cd4983833634c248acfab0e4e05fc4f080a1013e245412a824b0afa176c2f382190e7a4efa48acfab278a05fc9e4801113c200841c484bb0b1224548be824d081e1c9c04e898308aa1e041794983897a008c00880190042114416e832d0e7a1e343a5898b0d86260c4bc895d0d5a1f2477153c987a209049e4919687a30f447be4fab82fe278425d80a100220084088858b0e423e747d593cda79a060c0c48cc6a79b32fc0ca8d309f5705fc25d858b0b0e008400881110142027c12585db0bce3bfc10c873d279a06247d58d78a79b3eac68c53c5814233849e1c1891a95278625d80a1013a27840838101278a352c6c68c0f12a2064471a8587047e176c9e18954a79721ac15753c992c605844aa53c5a78a4f1e050809d1a96060c60753c593c204044a853c3813e31fc0f68e36874b222c1d253c1a78231840f08caaa78307b40ef8daca77f3e6471e49e1813a303c05089e11a95465e0508d4a93c30cd409b8ce1007203240c4919701d526ae44d8730933f267c2b0856313c1267e4cf855f13554ef62328467269925e64bd897900594bae1ca87ef1fa923be20c808d011e4bac83b815105220dc22cec8ef0b394eee1f38458a7730d3498453b7833a02a29dac33914d94ece3278f66a75f150c9d740cb819604740b253b1817200b29d7c5d70b6d4eb60d88f50a673134499c5061827a418226dc5df09b5407e100901ea7570e341a953a984c600b29d3c06d011d4e9683a856aa7470c3c958406180c2078c0595271a4e20202127c1dd026e093a9d0c1dd083e08ca9cfc4cb270123be477883501654e7609b85bd04a5405e2229016a73706e48cd539987160d4a9cbc19f20b118d631a86230df54a4e260929288f7012c23d539586f60d029c9c40111114e461f48790a71f07947da52e1899a4b829c6c49d09b2169c883538b8cfe4aac84c84bea2eb018c78588ad22ea3c7a9c4c53d030e0592859c19f0b8614dc8595387806e11b29c2c03d08d94e0e25390d8a1eb17dc33c90f51dd5485629b88b91e16170c8d681e700b64852970c8ad1e16018c97080b30a3a4bfa9c0c05f09094dfe2eb84daa1af05fc86b537d88da23942b3537b811a12440948ffaa24f15ac89388e8a6f3036427a52f7a5ee02aa9bbc71f0a294dd61008920a49b150c2ec924ca6e74bdc05452ad86f24ab29b8c1211e0146ce03a91b2a51706e4945536f92621cca9b6c05d22994dae8278652a6d30174263881f10463c2c40b8f1f0166020c993811d080a0a241c18f74a6cf063c495536580a211f29b1c05d098e4d8693a8080a6bf077c6ba535d8996120a9adc4e30a014a5e157929706813f6e7ed80aaa6b3119425f4abd86722af2440c2a711014d5e02e84c71f6a20ac9935355830646c29a9c07309214d460908f9ea69f0e4c22b534d825214ba9a5c36d06ca056a45dc8bb124d46f600791bca69308541a0534780a604549a2c02705054d0e2e384d6a683012c23e533f899a4b8299ec9fd1436039c511533b898e135a99cc1ed1f694cde0d080aaa66b1c0c39853338afa1c7c3c553318b5610743dc532f80ae11f2996c05d24e2020a995c5971f3d440601b9101264d21d643a8904a6530a341824123824e048c0165327806e0202992c03d014d4c1e2638f1e9fcb131c02e8fe51e3d24ae7838f0b09a224aa8c7c61b01ad44868c79307105a00048905323807a467a990c12d00594c7e25c86470d814c76095802ca6371df4391858c8163017405849458e824abc3b688eb12894836382920ca633203c49f53179252244298ac88b126d4c4e01e8fbf08d94c4601a930f80ba))) (q (q (ReplayFast.packedGroup 6 0x8caa85c4c928ad08de2168236aa1311a412f802c846b17242168234aa0f19ec29f8838aa0b25043cd40658d9200f404b845f1016029c9898fdf0c26183c346881f107222b4272853f0b2223b4241848111fa0194321550389823ce2221c443100154061c48370a9ff183440551098a7a4422a7bd4f721b553f62679456a9f7035428846bd8d7a19aa96cd4f325b24452a7cd13b11ca53caa7bc00f25a553d605e801b021e0e2412554f38a7a13f40c68568a9c71b5ca7154f180ce02fc95e8f09011953be05f92bd07123fe2a3ecf8528f93fde02f8ff6a99f18f488c4ff7806e533c04148cfa6b6233c7fb54cfa59a1214a13811f299d53b61ca866aa3d31fac18d51c5820e0d5c390858c859301240a982c884df00dc09e8339032e53b41375057830a04f419c9056921311bc1d1c9090d29059e33a91e8819b06148e68167074603348e254ed801203aa831c1e120c64812a75c45f115a487c41c4f2f8cea132c41c4005806e3cdc30a82a911563cbc40e8004a9d3236c9b84f1989f613e478c54e791b61482903c037027a44ec27e8199240d53960408083026e0a8c9a354e38d9239ba7b5cff70516050c7b554e185f21b12a6fc5cd1cd1537689d84fd03324b9e97388a6a9b71d641d954d983c215042cf52958c824a52a6bc64b0929535627e8daaa9a736ac3b38d9aa9a3034c10954cf9e0224047fb54cd84be182aa65c4f7268d49062a19240a993138c45b935a804f009c14154c78396162a013c027022d1ce639c866aa98b038440251d9836247628aac5f722aa190aa61c347268d51a604d9468919f233c48154c191864d0aa5fd49d1c51482e1b6920aa25b026c89654bd881e0f9c2294f5f8b8a3d7aa5dc7a70bb22002a5ccf371ba552de1e28214a96b073c6ec54b38da23b7aa58d19b295f073c1774149808e05240688110a95b0dac10954ab8a1a1beaa54c1b302f5529e46d8f00a94b04941b854a383c2524aa50c1cd0b0d527e36b8dfca93b37f4a4dc6d71c715266902919b037235d2a4bc5c7201152562098316a927061482c5143830e00dc09e80c92285516e103945b02f9524629e81870ad143fe29b85c3033213f487f548f86720f3a857c2bb215d52362a4858aa91719347b3548992161a52a43c0d303620442a42c0d303664c22a41c1b928cf15240bc54578136519a976c54f28ad4ac649092ed256152062078452a8a706c49fa51eb833e170c85988e120b1476e33f94529ee715248ed4d338b9e212e21482328503212c1408195034634ca140c84b1ee6330213ac28104e9364624e8ef69a5736446c991eb1a5532f60cd81951979082e037820aa26344c4a3fc36f1b3b01c486841fd80e624840fe90d0998b36740d381a3198936766ce81a119914b5627e92d522753ece0558fb308d907fe18581ff0185213689d884d222951f67848092a8f711142288e8ea12705348495479998e44ec6d554778616514415e547597721b345dd512b833a44aaa39c69f09721612a38c4cb259951be187946d8cfe412aa35d447268551a626194678a8220e2914c0672451059e2a081e102cd3c6e03380471e355026a04856aa8cb173480c54638b9a171c71f5461817a080c868545f840e02f2a2ec1af03ee1e54a2dc01b01790b26164808aa8b3034c0d98053069a045a8acc55322b1515e069817ca25f1c941aa4ff99ff244baa2ac8c328253d7e3cc8f5ea8a7192c86554518292424a7f0c46f1fc2504a797c0431e5d470e26891c290a7061c4295109808244229f0c32727c150c62609252a7bb12a478d421586f6085299bc7d327b94b3e0209336907700cc41d52b3808e4b3a894c389256501d603a9128a28f117c8a350e1808243829ecc4a91e394f5e3049430a72b103c9ec52ef899a4bba4bac40312e94b063829394a56b04a496050e388064ad27c5c1fb21c50f8e1f18f8a87cb0f949eb544f8fe63f32a26c05108ed0fbe39083ee9f6f04a47db461f8d0a187aa25cab915321f5c55d4f0f80923c3aa24c8051026020a789c06d093e3c4aa23cfe108dd511624e84dca88712843299441a2ca19aaa1fc4a909b950f60928216a87715240d78588a8733f3433854378f12508aa1ac2cd012550ce24f84dca8631d6434446b38d66167a352c6a51e3d18e627b8047029a18e27d0cfa10d7d50be2ed8586a33300f48cc90e69feb18c47fa50d7a70a435c8d8542d88be246aa15c13d01d540960da90248937126c86c5429a32a03aaa13c05f264d50962609380a84715240dd858aa41f066490754218b8614dc97c508f8bae423aa0fc67f0d813c4e0248f12a83b0e6c39e541b8096129c78d54198d1a20e29bdc04500da127c9bd50c580ba4312a0bc4050512047448e541581ee00b22b9c573097d504e26185bf09ad4d0e2619342a82301748d6540f8a6e15aaa06c4bf208b119c822540ba416084a8ebc1b90a9202740568013002e475a902c1812409414602d9050a81312b426b51af830246baa03c3a110255016251909d8c624272a01c4610a6e132441c50ef8aa6030487793f4a8031b04362841d0d0e16ac3db526d8a9e49b29ffc4a30c5211e290ac4d124294ff6025849b08ed495e263925724a5444e45088ab1e16207478f8323010505ce0b991129e5f3cbc237459d83ce13442e185370b394fee2639252a7f31344059522ba456) (ReplayFast.packedGroup 6 0x406c6f28ead1e723aa2756c81f115a3c2ca98831f0d42134c75693810d523bb26f2c0b100ca405c6538de5007a017480d8823102e020c151880b0c1a241c18f90e92a5e3b2a874c64b06661b1433582d921d210441ca845696ab1efc10a40b1a02e00f423580b1120e2d5440580a70c1a207c4568b85058e0ccca0b880b0c1a241c3648b85058e1b4c5dd90e917712d565aa80b1863e00f404b845f120e31fc263805d0162202ca98901b26261b4c7ef8fd30706207c414868d05120abc78588bd10de02cc2ac88f30b26088c2e9511f898e230445f88c310423c2c40b90c71f6a08748d050e98c961b143f7866aa0471d8c21483cea02f38a45cb82f918fe02c601e84c7123e029a032c06501625504789c45121e108fea9990f081630194058823f00ce408c88f41ad835a092a11fc0a301621a2c03282d32a5a4fdc11f9093060e43a417a806703fe3c4c66f91471e12405c7154f13aa5a02c4032918b27ee08fc1699093060e43a4228806703fe3c4c39d8ff8a4e318546e24f138d921d5c67485e71e2543a6aa38e4e9c934af405f8ff880cb02c48ab80649c4b0e6c7fc406580ca550ca96903f1dc50196aa1952d00ca49c416390e91c9d0196a2b80b124e254b4aa18e4f2a7e2254a9c8e4900ca3892a2bc0b1124207dc9ba9543007a117ca9c8e491aa6130c40580a70d1a515c40f5271aa8649c2aa3c6c91d9955162aa84beaa8754a481f9541aa5a38f2a9fc451058e11ac18583070bc24a447fc84ab2a7b0e6c2ff5539a2ae38c2a96c0b122ae1b1c71d55298d9238a2a8bd1650225529e03381ff1e120c1ca20d0f1047a030a811c1ff25a108fe2549023012a08fc2705271920e37327a1c64b220e4c2c35f8fa11e8545f62688838896712cc79d856ca20b1bdc3c550b9a20a44ea826c91d01553dc68d9852909293c3e02e927096cf14dc2b34865829a011c12a844b066242e48be45e58b7a4cea0a9d4a7120502c663f80b110ca54b45b3831f02a6179484b8f0f088a241c6f784d3170a406c41095169e1f1a2c78745e582a60b4c25484e1012617940a686c719d23c4e8a38e4282a7241c7898153063e3dc40df904d115620a480d8b84a09b1a8401e846f08da183427b8b85203654c479c81371bc2044c24e864b22ca19a27b8c68b01460bd2789d097120e333c8a38de882a70b4c25484e10126052c0a982491ee243c25b3c9071be121960588e3d2a5a0b6463f80b1063e1a2c4328b67212e3c3e3c886c71d1a1d8c5dc901b153a3ce424e8eb496cf0b1c25493d900923c4c787904d00d617fc317d1650c5e1cf2432d539058e0b6434590970f221a8418f803d16ce21945d4901b2a623ce409b94410c963a02432c31f058e0b6435090970d161e44a9c8b67218600f43b1952900ba406ca98880b26262a744138823026e183427b8891102e5104a72864d0cb60cd41a38865156e05fc3f083ceaa5354e45cb4b67aa522d9c80d8f3910161a4c740849d15392d9e5d5914716cd54a63b1953d20363ce454e849d2a5154f65b4953ba28e2ecaa9cc2c7218612a4787809300d63c2279cc03d1e7154de2a192e0a17b070485e4de5920e3792a9ac6d31be154ce22282f49e73133479c552daa5a38a2a98d01b214a4682a97c91d2035510640593130c1a13dca209346aa5b02c43698e3ca30b18348c2552b8c9e19aaa94ce1f228e3372a93c46f115620a480d491d89a6017440f88231e16205c0598f1f123a0202a90d52104a93dc68618f70aa43049412850178bce405a058c0b12833241c6e242cf8c960b3c98595211ddd31f62f484e0816331f42f38c7f0162506425484e0a833506471495258d9238eaa0cc45121e20be41638049274e38a401e809708be131c0538fdf1016207c3468f0b107202dc78881dd0b2640b471040b181622e5aa0bc4ab175e19b431e92ee98fb31fc0588c7d0bd21384807c4a9172d31f6163845118fa012487882f9274e403c71453a789424e9a807c03d012e117c26380a710164c4c7ef881f0d1a3c2c41c8f110ab2387a63ecbb1007a025c22f84c7014e3f7c4059313103e1a3441c8559176502c6058903f18fa505c483805d08be406c4059313103e20844608de50d924ceca0c900f0ab237caa0bcc7d120e31a263ec0b1207e31f4a0b8c7ea833025c2639418a82f017480d882111824c4c405881f08be38a4807cf0b012e131c99d80b30d1a077441c85350ab2164c8078ed098fb31f402e8265207e0c7c01e901b103e208c78588170102020c71484c7282d48de27b923698fb40fc63e95238d92321a167c64b059e19bc98580770e760dc4a90c30d0f521b12058cc7f08a2179c01e80a7103e3c2c411881700ba020409b80830546094c19981dd05f202c2756c05d1046205c40f8f0b1d5a134c0598eed123b047420282ff1239505e05994171dd9540e01e9502aa3f132479c551d8d7a2002a8dc6150d29546641088a321ad545e02e8815105a404c77693c585464f12a8ac5e309b142263b09088aa27451c7574fb3807a16142c484f702fe3ecaa88cd171b62493c75a5485869a5212477c8ef2045532e0da948ca3ab175c8ea540f8c1a532a8c1c0ab0c1a460a828c01b20a146262e1940ea233080488c42c980ce0b248c4550f835e519a96fc4fd0a6e4b7aa68c0d129a10f561ea9046a98b5314040550d833a)) (q (ReplayFast.packedGroup 6 0x2e5a798c7e5291d386e3c085e728e5070638680a71046205c40f8097038136260488ce091eb135c1b1c8c1050f208480d41c1aa6201749878383298a099c14340f59e62045a048c363287e0d8c63f809101ea0704714803d014e208446093511d5e4fec6d241c185a6011c9d340f585a6011c0a6808b00b64e9c01e80a7103e3c2c86490f105f23c4478f84c71d51024601e918520920d8c04881c1283231fc07a867f0d3e1e0447a8d891c3600f40538821118240cc99d40f581ea23d69a888f4a453174476e48f5807a362c8d58d4881eb03d434f87811d523ad43668eb681eb00f4053882111824c4c27b869b28e616f499d8e1a81230b74169804708ca1284036866d0ce2024447a86490c9e4c4c13184f7232651cc34f9229097a03d21b1c363172d4ece2eb9536a453505ca2793b2a17b069c5d448659f9a4f4c12a436390ca31fc06e9445007a54c4989901b103e3c2c4568823102e387401e930f07060174266933f27024884788811f051610147ba8363235a53a2432c8651c513dd61c1805d1dda02cc1448f7490cb31fc06e9229172d07060e082d3217a141428682dd05c245fc432857d0d3d50be2a181c1285d317e0ce81a718bd50262e5876528113fde26094251fee1a8ca7554199ee6409420a9418a8af162c4a8869b097d506617083af208e1a0c34f541785ba044c17083d0a7671a7c9b4c4b90b1532d62628cb4a18318348605351807a029c41188a508de2084460881f115a3c2c989902b26754c062058332a17b011c85e4287850e17ec4345229a03600f484093689eeb04742028f74909305445db45018a0221240a251bf89a23c3a86fc19d1c69426e2eb909aa16b077c9c4504982a238e2815cf39101d3afe0f392209bcb011c04791bf0125054675f806505a6506402481511bca12a49ee809300d23f9ca7f86709fcf0e6c0ab4de59bca38a475f93f72a493796714952518fe202c01e80a7103e208446086a126263c2c456933b101e3afc95c8e1c919718f4a70480fa5de4cfc9108f11051a3bac4808fe682a33afca1f81511c511d261b883090666164e20886c289cb00f48c041519d7e50649d9803d1bca029c364882111824d0c27293f721be05449148eda89cb00f405388211182209479d881f104e2244405860f0c264c4c06e826508be025c2c9819b216a1d2426084e48e930374132880f257240ac3a4480f8d9209943a484c7195d1d2601e880b014e209479d88211182066c85a881f104e224430786132626117c04b84e58d1a1a4c41c84e50a02232c468880f26021d244084593807a029c41088c1103e22b4785880b0c261b24989845f012e412426084d70d1a20e42c98c92a0933a3495c8e808b271564910933f0b264d42184c30920914ece16c9418a30705fc8c152b583664372868c5dd09c141360ee9220a0930c341b84fd99fb24ba279ccf110d524bba75fc0b1172d3ab6029801d00de3afa48ec43f066522de8128f732092532a058d419101618340588065058e247479c94451d5a22dca88830f017e408e81a80c10666003c00e806f081e540414148b7807a029c41188a5102e207c405860f0c264c4c45b8d07204642dca8948b78cea22b401e805f28e202048a688b6a0471b1c75b4ead807a029c41188a500ca0c7ca3c90b709be36cc2eb8da51b5a1b1c7564f3981622474a0c880b0c1a0b1c01e80a71046205c4138891262613dc032831f00a60b6479c904d1bca4ad475a8e8d00be3ab40cd94e51db60cd41a3820b2046434477180711e9a0dc41858332a56b202c989803d014e208c40b80dd114a207c456860f0c2619d470e805f28e2020445bc11f116d413618780bf206a0304199801b00de3d3c207950102293ce6163849d00e624849a9867102624ad4a6190d0923b5064058803d014e241c18f8f3912393d1608f8f9e9e73202c30682d9058e3ce43368de5120e0c7c3258c7f007a38ec703819b20993ce624e803d014e241c18f891d98fe00f448e8e1c916f22b404b845f09963cbca388f4529d613949ad9507116d247648e8f38a16b17343b39408a103029c41088c1103e3c2c263953120a33ed4111933a816302c47144f45915a025c33a84cb28e253ac7cf4ead807a547a058cb9701620c7c01e86c9014e540c7568f4521020c3c82890b50186016c8a68d06a16b02c4405860d063e00f436480a72a063ab47a286d3120e37841639081061e3b2c163846b09564ecc33850518162241c01e86c9063e029ca818ead1e8a37841639081061e0b64405860d00a63b2c01e80a7104223049a186d3104a3cec41188a5102e11ac25586712766030c00e9051050605fc8b28e811d6240b475790b524f54ece01e80a7104223049a18eb71d6243a639d91e0a10300f4053831f0d92540c75a4f459d5a00f4053831f0d92540c0328da49d9701c4a454ead9016183405880731d960b1c75693b31d56549432594d70d8a19ac098841d21023d12765c03d014e20844608ecb268602c403986c9120e43a47558def0c96535c36285b11bd543a61878dee9d9702c4039880b0c1a241c0328d83058e3b2c9d98eab21d2192ca6b86c50cd604c420e85b11e8a084c39d91c6a1d31b240328db0a02f1b4c7134ecb80ca0c3c3648d929d5b0c3ca924de580ca36325d8c6c91b9902c60588bb101620c7c01e8ca7120e) (ReplayFast.packedGroup 6 0x30340588e2e91a3035446840cd819a2ffa74ac0371d294a3e23580cea21b18f48544d8b837248442a4801302ee05ec20a910c903336347148d8b103254a49478ce100be132c8ce88171186494c9d8c2e31c81206640c8d8b2a524a3e15e82e3176d20667148d8b10321b24748c2e319cd34b64518f3719952066714805f1b160b7ca2884cb0d42027c09e919d102a204c40c8817107a22b442f88c328e21b2426b93430a3a16f4696846321fa0144171817f03723a442a1820b251e16cc8b681dd041a1d4c344822f0df2182420f80db1dde4ec41994d2d827a0af46964e91806637d46bf90571d21514616d8d8aa38b0e348e254418a9e081c2da540d8c5642a29fbc8c1118620844518817218e4e1c0729426a6b71d7c2b7521f8d922eda8ebc78128e53c667ec80431d2b46049494e2b8c1a51ca6c5ccdf1b1a303c9278ce09593035c2ec85850ffe140c3d186fa958b2b243498ac499bf0af45cb46ed873e05f233dc62908e9033e48480cd05c638ba066ce9519be03348eb8c0d1b16025c02f80dd0086132c2308e2b24f20674991891b103e208c30b861109f222b445c8817114a4e04a388081010653ac90f86af0276099c33d8f19100a1bb42e180cf03c2167a066ccdf1d2a24248eb80cd05c238ba066cd8b1d0a155c06e80cd184d234627a88ad0a3a51c2066c05f0086118404b819b123646c4991881f10463c1c45688170c2e1844a3880810106138c9ad813b04ce23447cf8805019a033a66fd1d71b1630349278cdea3af0af45ca4d2d88fe05542558a08921337147078615008634b433a91d727120b7c4848e070ece38d29c4c151181d475e0a88f4b181d422629e81872111464e3b193889a5b464c8eb8d9f1b16360c5fb8cc71e6e34b44538f5f1b560b7c26f8f3b1b36534c2de81a50add4b461c282aea4531d9c2b751d7a326383c7148c0f19c2371426f85bd057a34b416f91d704df381c79b88a71082185413751d797522ecc3b394dc9a5b118416f91d7210a3cdc45086750d4234b28f8c72106b5464e8c981511b3d464e15e8151175a493c67e5183836243f287bc6c91c4542ae3648e38820743f4023808d020651327d1c03f032e0ce40754129825214c215ec06728360af47074f838d9230ba0dec1bd23350af615e93f71c750af6a1f9529057a38e261ec4c5098630f215ec2bd1e830b8c607418983123592696ce371c7653f46a542bda87e0af22d7c6cd1dc10af682482bd0b5e0b4c84941ad83ee06b2695c6f31f4516be71482bd294e16bc6704cbd8e760e741ad86ef0e4243da631c4510bce09524f0cf83031e069c66045af80ce0af405e82e105a6019c0459147002e00f49fb809f03ee16bc0558823114a11bc236860d09ee38d471d89e104763d042bd947293c3499479845af93c206246b144a18f322aba15ed04905ba0b846318067017a081c10585af09420b4c15e903b06160c1c9fb91f1075a028c18f8e29197a07449898a1d264613dc1968a1f1a560dc469685f528ca289a696c60d142e1ef439d866b145a194c9f586f112620d6c7bf889f143534ae4a9854328ad318e17082d320760c2c1838c63197351448f84c63a7ee0af42d784a1112a019c7148cb91a5a1e0405e803d01464c4c0538fdf09ee4bc42de858502de074215ec2d305c234ac105903b0616318c15e922898c734ac03380bd040e40ec185809f18c6082c15e4c638a8600f405181d118c611b427b858b0d361de43c3940c9a5740eca3b82e11a553d7ea6a8cc69a57019c05e93f7207648a4185809f065a34ac092821302ae15241cd8f5f0be63d047d98469096e427a7afc03d08d61e043fe87bb0dee1bbc37a86830a2e454c8c1858a9a5740ec1968067017a4fdc91485af1b520c2c051846b013e022c00b8d2b0f7217cc7a084b90a92151410981d106d242ac8c98db31b623d7c6d650ab8d3e163431385169e8312fc34d8fb29a570cb403380bd27ee48a425087811a5612e42a3869f254a19843fe4d2ba7ee48a43c0801700ce02f41858307007a025c22f809f097e3d0433986810d323bdc335873b012e42ac6955229807a33140558823114a51e27eccfd928613c6e09282129a5b48a47ef4cb9a92e3f7a631c8ab105202ac65c8189034234b22d7c06705a6024c2d781ff25a216bc169809300ce51022d7c15118c60c1c71c82d300ce023c00b80931e364fdc04f80bd024a16bc0ab93532a79318e16980931e36318a914c5c72451522e0be83db02ed50e63c694178de21a222d7c12502ae0e6c3388699097e13bc2d7852c98c7019c0618333024a0e4c0ab4c5f98be318c0cd8c94a76736bc75991ab1ae94e7602e919ca71310a41e55239a47205ea878c4fd1da5435e9d985d7103e228486b42b785860adc1b8492383be248c9c441c1a276229c79d884109fa213406494f303ba4e740764091838250fc0484f318d9a38f2048c0911e623384819d1471c693cc682481c118fe43c4714803d014e208c452846f0c1a2084460882711224c4c27b82dd05c24d4499d85bd28e61d7c3c0903309423a046f08eb703423cc2878d049038231fc0488cdf007a029c41188a508de183441088c1262613dc9a8933b0b7a51cc3c090330942341a864c4c109ad40ce16994390129362606c8516838331fc0a8803d08be0c7c6c480a72626208c452846f0382)))) (q (q (q (ReplayFast.packedGroup 6 0xeb41d780d30aa640e293ec36b06ca0b5a916c1ed265908262a7927d23b20824172922c9247131c49193faaaaf50b499188212aae559aab4d22124b24322ab3c8c1219124e62a792ed256a24e2891c03122464bbaab2c67f22d94a664519298aac7015497a5561830624ac40f9354a2ef018ca5e4f05a2ee3c1499c555f83463f6aaaed25f26c94d8602f9360aab74b84aacc4b90741546604095191029555e40f88ad1e1640aaa10c4fd2841555618980c2aaa713b4275817aaaa323fc48853efa62e1b7a44ec7db077a10bc44e93eea62b4c541d3554f8dea1bdc299836f0ca51dc61c593d48edf1dbc3718770aa9b0e2c1b8443584ee0f42218c43506ba10c27d3c7051f4e4832a97c42f11364832a85c36706de056aa5ed34324b246b2a24c46100be5122791c0351e4533ee0ce819519f5442e1df910a8163086c0584ecb85763b2a99bc4612a1508e611c94bca56f176c95b46238c4654ba900c0d324010d063888340a3bb003c90850f5870a4cda096c12d23b902d626680b4a11f150c84746138c2643d281cc0a120711a5e2318696814b026c05252939fb24a4a904c4b924114cc63a984bea3a74cc48e980c0aa9713ec8aa554983ee2482aa3cf0b23f94ade2a192b6901f3c2c456880eaa87165c744411980c61e9c36186bf05f218f408c55419e1a49e2a9fc4d101323c2c41c800723593cbe2308f2eaa7b49b46af5539894e409a491c8c1124622faa9bc0350552020a84ec61b213954ce02892f4aa5f097c328812a8a3710141c182890272146a988c2a926210b3e24c82ceaa5b0544a5f5285a06a02fc9425529a00e003c97a536189824d82a8fcfa10629544e32591b9280f1afc7d090989fcf501c792469580a24ffa2b6d0d90096183423b869509ee15b22ffc06b00d2024c7f385feaa231be437885149697127426c4b4189463ffa0e0c04103812cfe59f8b410fb62d2a59fc7c10f9e2cfaa25d4d5062d2d1ea2587c70f9e1f045a355079caa39a427e8ceea36f06648db55038b7a4be2a7fcf75234153f62a481b50b0d53ae41492769d2b154c74a4f87832a3e1c7fe51878f02461a96fc1a525bd531601994c4a6b3153c05093589247213c7858922a9d3497c8b6406d80da124c32c808ea943175ca5054e5894a4dfaa70c1b720f953760e48f50a9af01c4a4a80c0a5c707ec971506d813a513483694d69e073c0c9db54b78bae150c3c481cd0b1122d62d284de8bf317e4348874311694dbe0c890c6a3fb077c910493b8152209c412890b1e7624ec34a511d857a02425a6d39326dd2d2638c91fc968b0e5438b87f90e791f5e3eb94b686830de4073834096872d145a48b430f9e2d325a4c7cd0fca2d225a2c7e10fbe1f1c5a24127824a049c05e4beb983e2f640c68bea9d9b447476b85bf1d9944762e085c51d893b1e76e8ec70b963b42095c6810c1503ee095816b01f6447298ec263263a0dc27dcc543222e3ee481654d788c64aaaa6acf47083202f2a69c5a3097d530e0c880aaa953063c05554a7898249ea278c4f1025a036a9fcc05d27f1525e38c873ca91f29441928a4aa8f31044205875c860b047c182547780e6124a0b2c84f02c951862638eeca8b718f488c54578cfe4aaaa28c1912645507e15e94be951306ac8cd4a6994f229a41dc8a88a7534bc494a52f58c52126423c52f18f060bb296bc03d2646029c0bf92f0a52b18a434f528f8b9a010497a84fd095a4b5a91dc5430b1548ce26092f4a453299c53b83bf152d15b6258856ca10300c484051cd85be07528c7c13d13fd460691d881e8cf7126433d5171904223049a1510d861e507a7edc0391fb53f3e2a7945a960b0ee47e7889e95f32c141df8af8a2171c2c9f850a980e6119404f935309263fbc32793a8a13b189c8b84f1983063c627e9c60d221616127c1c81f25d13c6678394fd0016473274ac0d3075652a2717c19f245138263bb87ff90061ffc39d87ab06e1379e24c909c9b7b1bdc9304c0d8a5a04c44904bff86d2518248dc53522d924260588d8c899700c404b805f099611847e980a7103e208c41088ad102e2304a1294710102135c351811f070620e40a284e70b22211c7b4852081630af40588b9691a33f645cc48198c4e463a320c2bd173902c605882e3215638a2058c4cb1c52303c93d881901621904314903d1c6919062658e29181e49ec3208e29181e206405884630a1640f430e862d11a21a8448448d1806223448c088c091a3132c04f86c909ae3a2c2de80d70336161486392c3103e234437d40b18162383a484c09f039a142c81e861d0c5a035c919916c828718c481e40b180be2064265847f057a11ac01b80b11e960b8c0a1864124a6230445f88c3114622b440b846f284a020c306863d054642a2320c6c91c81050e05882e308d638bc16d8908819f183488640b18162303c066cfd91d2902c60a1846b05b2033423582bd01620b840674143806e050c3208c0f1fb23c6494988210156066c6de464185ba00dc15e8f831fb202c494988210156066c7044143806e11ac02f84cb08c20af418f8e8517fe0334058819b123646c4991881f10461c3445688172702404c04086410c7e050c9478868819f033c6f34bff9d0a00dc02f84cb08c20c7c1328bff0d1630340cd891b23624c8c40f88230e1a22b440b938120264a540404bff857a) (ReplayFast.packedGroup 6 0x2b9486e83ac95cb12d4ab34adfa60212d486e8d7095bb2b7456f8b150b362c7a56fc5990b2e2c5a56ecadf15ba1654572552780e202f2183c071060e030aa7fc0f7020a041c980897912e6254ca75c5611d0d534e1c6840b06ae534637783aea82b4fbc513855f14454fbe5178aa10ac22ab2245c48b0a5d4f06492892f1ed223cc9b88a43142a15842e948d3870a234a98ec6a922a909d613a912ea6030414a0a4ab185262ac2027c04f01594bfe4118817103e3c2c01894fea58314dc2df84fd2276228445394031e761a3c2b3511f8062447a94bc687097d4926a7588e8a3ff06648fb50718bba41c28dfc0991e1620e4059853525fd467e0f391bea2533c348d650d7899a4cfc08c851d0972445a853c54321ad428e3519380a0d73e849184fef806e549a7a9c67f061e443432b80c10d863bfc34f4f33a4f206748354d9580ce02fc046808f29aa049c8514b4d893251da582c4c71142229478588ad1186488455ad33f0b2e135a3b8c2770ee12ac6147802c954f1c0439744078d5a1f1c203872f12821e7a54ec7530f6529fe2a18781249a162427b817f285929be01e81a7233d0c76148831c9497125c5d74971813e3cca4a4c5351e5d226625184dc838306340e048718f024a523a6c5cd2492494a298c921017a01bc2984705a78234c44b88c588deb1c1490691ff124d046e337811b0dc61d9c7a58e348dc70b8c71c46bb9ea65132337c2df1c0d143e28793648c07180c13146098df21bd42aa45a98b9e1724768448d8dde1bd431d43a58056098c37c86f50c1255121bad3ef0e5d046e9d68f4b05be0b8c06e809d02363d8424685a90f220c7c1ba83a50f261aec4c292c2874b1c543908a7086eb1e443de8375074a1e4c38e871515062ac444f83b91132429a1d2c7910f7a1cfc33783f7113e0ee41d288968cdf259496143058d4e0c122d4c48d083e3d2c16f82e30f221ef49d68f6105b60c7c26a80dd013a1cac2d483330e9a1b8c527920d125a249c489887b0dbe4b04350826914fe1c74a2287930dea18ec77b84a30cdd1d367b083810e9a0fdc1fe8a65150e1c843a587928e9b1e443de84d50e9a258443887930de61bf4378872f125a244c36f86a10d12137c25f85dd0aa921c64b092c28e9b1cac3c887bd09aa1c843c986f50e7e1d3c3a6874b097e1194231898d0c7619ac18286e58d423bda371c3810e0a2c122d4c2db05be1dc4195848d07023d2c17187910f7a4eb47b0831f09aa03742d487e90e9613843c9865f0dfa1cbc4988f7f0dc6227c52c86e514dd1b8e52d86e5150116a61c085a90dc63e9c1dc8a870d5a296a371ca590d5a29d22d4c6df1222243c49489430e5e48343718a59257e29d2246cf4b05be0b8c3c887bd05b60c7c26a848d06560cc43b88a5d14ce21c454a920d125a244c36f86ad153a2a62246cf4b05be0b8c3c893ad1ec20b6c26a85a9091a0dcc1c2837727aa29c43fa8a668b531e443de831f14a2293c3f5832d14ae292c20187470d5a0c12246cf4b05be013417187910f7a4eb47b080ad05b60c7c7aa809d0b5229dc1998871152a25244928943091a2a763f484de891b25a43de84d51532200420187470bba0c143538a930c0e25d42468a8d0b3628ec108841901725344016448d9fde00b424681330a612526906872f14ce1c0c0868a8a90e31e4435dc7f309bd16a67a582df05c61e443fb84de860b1e6c36f891312910afe03d815a82374eb47a582df063e3d5454e8ab7057e046c3de87c70fc21f7c55d8a97155a24d4208832d06622a1422b8a6314aa0ffc1b482891b290afe1c08385152e0cc452a411ba88a2a7455b804d015a4eb416f831f1eaa13548948925125a244c36f86a1057e2a5c196833114c629545a686e50d5a0a245428ab515760ffc2088f7702360c1452386bb02421eecaa78aa6857f0c7c26a804d015a2a7455b9129125a244c36f89311efe21b449282df057e2ad435486a714c62aec195893514aa2a14145889f07ee3ddc1598a73086604ec43842bf863e135402680ad153a2adc894892d12261b7c35089311efe51149d682df05b60afc531832b1dee2d343788a85113e0fdc539842f086604041aa8a1106ca08842d442bf883e1a8418f82f90d5a0ccc55d82bf05a224d43298a850de2227cab551298e5e48343818a73021a2a82372c28d0d521b926cac305148e1aec2f746e58dbe244447f89290c861b9439745a98b52291a5a6c3ad08264c0254eca9d05b60b7c1e88a73063e03743308b4d0e1e2aca5a6c6670cc2196c52a8ab3156a0ddc134828b252d21c60808a108d774eb402682df075a2a144c480ad05b63d5404e84df09ba17745a68a9710e23a3c3e787e115762adca6987530cce1ed435d8332969b0cb41989129269e115c5318a5514e628441b983950512047455b8705169921c61dc8a7302020f445088ab704421f846ca45a9a75a01341db83ad150a262405682db1eaa02742d48a97077229cc07c88710426083c98e807101725534199531d85b602740168f47052e098c26f86090b4a12fa438c36906de04bc1aa86f1263916a616d831f076e0274196833114c6295414483ff060a04bcab68f47206e0842182c213041e137c05785dd0b5616a4438939515762a9c1b98a110d5a0c12ab6c989076e0da41b7812f08ae4c7454b86f1077255ae1aa8a72aacf)) (q (ReplayFast.packedGroup 6 0x12d425b93bd208d29065248a411b4206146b44a499cfe357c0c38d98947f28fc4f14a41833e064c6974a3f82fe3d424f1d23d04bf05fca80840f1fd205cc083838d04be0d5c7ce91c50de626e44f18175258e004c0568ef10b363a2461a81a11a35278e0bf91c52756013c0c449b982fe26e49f7499b989a068464a49999ca233c40d08c168e9f063c60b472b9ca2069c0c98be884bf05cc7f486252a02103c21e825f22ca05fc9fa81070e9e3e6c2dc93bd13321cac4cd89a925863e024d4c17f150a4fbc0b08d709337158c4cd83c115061f5476b499b8ac63a3c6b287d502c22a0a4ccd16514fa2aac55785b70a9a3e0455683c1162d1d3e0bf93f50e9e3d5431a474f8b363bc437986f70f1e1d3c53e8a9f14862ab40b08565078235923a7c72b0b322a1c55d81610782358a395ca3f148a29242b087c91dad166e2cd872b14921654520463597e23a2212fc17f020e0e342c6872127aa18d412f8f4e8c6b041c060814d0c6a41523a4cc2d031e35ca395c5970b322aa231ac38d02fe041c2c693d50e422a9494384bb0e9e151406b93010f1a18d4305864900f11896206950087cb02f418a42c5881e084a150c40d0536540214ccecd1d8d09d63df8b1e810f0e341508087020e44bc1f283d10c4a09d4162831f0e5611447a6828502b601ec04480850cd60a644d48ae5260212f434f472ba72a0e3415083550de6021c083912f21ca0f941e881050c4a3e3c13a82c50e561d24057899b13322c2c21c934b011212a49d3934d13c617cc91d85f4961709d431282a107a20f9439582c5133626643a480af272a0e341aa86f3010e041c89790e501ee04147c7934f2a0209244f193bd09163bc47cd8ab10cd5278e56e85b9187e0244751499b871a0a841aa86ef225e0f442088fe90f6a3bbc7d849998fa648e23a4c72b058a4e541c682a106aa1bc43798087020e44bc87283e507a204143128f8f04ea266c7f4950108724d2c15e8089133212a49d39443239e17cc9a68749097216ea4cdd39506d60c1c9a7824913321f4c5854999993e02445e8472b85420f445f042a1871a487415080870c4a09d4162810701961cac13280f7020a0c7c1c68331065a09cc4cc802d010a056c4cd84392a01266e4f1866a9333266c4cc8d9d13410a860438351058a0e345f086670e7a196c2288f4d02b60974042832d05412f8631282751459083e47f8642810f0e340ac820f071a0d5c37980db0e360b143128f9d275609d418f810700f60224043808502ae10e47848273050a26a45edc0cb005918961078243020218940e8420f841e3e3c080862585b64eaa107c173071a189407b810127ea08f486e820e8c4b0e340ab838d06ae1c6c37786f31f3a4eac13a8173020e092421c823d04861144a8792c702f21edc778862515ba473c7728c3f1a46451c7514aa5896a161a4f0c18718ad09d60bf82c5020e0e341988275049210e490e8f8f13c2425c8e2858d207a05349e984ab2a5654024f0c38d243a05cc1968275049210e411e8451154a0cc40658189029a459416295010cd6278c327846309be12aa0c4ccff17b627840d1818897b733fc5f54aa582fe041ca87817927ea4b1c25c90992756137c0608f8f0d8609fc16e932f154a2f6c5f081a51d0a3a3c3668c2097c330a461c86d3186d2f6e5ec8bdf17b62f8a552c09117c22a9213ac17f020e379460e8f8f17ca09d42c54f8f85b63d449d54275896a379419880cb02fe0b14083838d0b1a150c7c890bf02ae4c0407b827327b209d41e885f31f1e19aa60ec17f020e52341c6815702fe05cc1c680f71ea23e5460e95009bcb05fc0b9838d0e424f547ce82dd01ee37947b9817b0aa61e4a6f2c17f071a4f5416d827304fa379416e827f1f3a1c84065810717ca161c94384b50e9e035c3c6860b1f1f278c7a64de59f3a032c162838d1f2242fc3fb9301272a4d3c25a93bd082216ec9ee85f29b3b0a2496883850e063e3a60ed3f5047a36741074aa59cfe30740d18cf4858b0b14392871b066219c2162c2c508a20e341aa916515490b161c682c502b52a96163827f0ce1166e5578aa50b36290a162c38d06ae0d541c682c504fe3794338843b0e7948e659387c71655473e58587d90f822c7a585cb270fbe2c72583cb071616157c58450dd857a056a107c40f041d42fe0428f90a08f13d43ae86fa9fd31044a804b15881a0a74a80420f962a083a7cac40f08724fd45f24f918492056a7bec1011df93d3e06b858699ff33fc7a78bd303262f7a7a7c18b1f2933fe0d089e097c3069c0d08cfe97b706945f086cd17b52c5e3df8e8e95f72bec57f87c916052c5691c817493c70a644f14ae59ea20bd20b9c38d081605cca68835493f715942b189dc93c70a7c98049df806254c20b9c40b071a2c5c5728173217e3d3a4dcc5650ac62a7a15bc7070d261ad48aa41739fd23df41c6840b075e0dc458a8453162e2b943778357050a0adc3ac8935208e05cc8e7810726020a842c5838d08a60d5c08386c305ba437415b831f071a09fc0ad807b1352278c7c889df13f627b44dc85650d5a1a4c7734f918dfe3e42a69c385080d3e467c8895aa1bb114c15b865b1bca056a7f4c38d08162c54196845293c7278c4da89f90e063e424d4c999134226b44d487091f212c5ea688fe892771d9c49d4b15847a090c572d4d30816) (ReplayFast.packedGroup 6 0x1dc15042b79ab6064c0c78e731e96306214fce5127ea3d44a17872b0e9e0a7a13ac36b08a608f412193f504ba11543fa87eb0f7a092410d827504f60a848d98129056e16e429784ef0b6d0ade9fa8f510e923a22094c58f0252166a150c979005a02747cd898b154a25542cc863484f7257c191895a84eb0dac14d93e5258a4ef44b9898512b625dc2cd93c11299097e0bc838d010e02141b58453048608f41248173020e163412f871b07a24bac1ab93f504ea09ec15b89b905410ade12e836b05364f9452442a185420f046b28161146a0c8c51942a1949e0c8c52d427b810e37f213ac38d010e02141b5845302e608f41218249020e16340bc8a8504ea4fbc13d4275871a021412f871b06ae0f4412e827514a909ee14f8161148d09d607b81051312261c01683230542298a12fc38d010e02141b5845304860924083858d02e6097c13a8a8502e62a0c0bc8173149e0e34043808506d6114c124817314fa021c1c6808506d61154229821b0aca1c243de894d124a249c49788fb11d623cc2ea8e69071a021c042836b08aa1ef414281730dae0c8c368876914b61b9c58a8643150109d612f838d010e02141b5845302f211543de823d04ea159438483c10e8a09ec49e89371252222c1ae82b7010e0e34042836b08a608f4522435d88023f2215bc94d266a0d741d38161146509d61c68087010a0dac2298249155a0e34043808506d6114c11e8a4702f2097c200816114aa05cc043838d010a0dac229823d04860924083858d04ea4fd44d4427582e6021c1c6808506d6114c11e82430492041c2c685610436115414283570dfa1c946a685610f7a05d4009801b017a02b45598ab727d609d41c289251eee07c44cd8bcc853f35649fa817525ca266212fc10715420e34043808506d6114c1218249020e163454f8179071a021c042836b08aa1ef42298243047a05cc083856304be2cc459b840102c20f043a283a71aca22349fa893f06ae1bf413d425f82f2158c1c68087010a0dac22a87bd08a608f40b981070dfe097c3de85630dfe4fa449388eb14f609ee1e093f084bf2cb4599840102c20f043a2931527e105e61c68087010a0dac2298243020e288c1c68087010a0dac22982430492041c12f875f0b1a05e422a87bd043605cc56c8a27145a157c3968927125e23ac47985d5143a1d143b486d71cd109d639690670ba5097e0bc8087010a05cc1c6836b08a608f422a82430492041c51787eb144e18944cf4179871a021c042836b08aa114c121828502e6041c38d83d125d61fd41ab826504ba05e412f8a49054209d43308a2f143228c451482b7145509d690e866c84bf0dac00c93e51ecd05e612e829f12a22922042c38d010a1c8421e827502f209ec4c1825f020e18965118703145910f63fa873c866b1ab495f4275810e021419a827502f209ec4c1825f2a02103c7f48173144e28544a08a1c866b09243fb845884eb097c0bc827b130628b2042c10702e63fa4a80840f04be05e413d8983071a4874312808504ea2bf45708b25161e2c8458c859915b21f2213ac0850c4a05e413d898304be54042078fe902e6041c4d2833515f610f43ea827516352696380870d1621267e50e8a15145a25063e48a30866b02147f48625010e267c4a08334887b278c595433582f209ec4c181070c4a163412f9501071a04dc19a8157087a26924f1ca3f163a1f2459349a59af230cc68c8ed7019200e4a1490e6933f05e413d8983020e163412f9501071a056c21e94151dad25060a687fb08b10216312838d243a05e413d898304be54042078fe902e6041c38d83d106ae09f413982770e7a402c0ad93a7010a04a456e8940810b103c7cd85b914924d3404286f909de4dac33649418b1a3b444a08a49010a2c1a4a0c99f134918960bc827b1306097ca8086251fd2021c0b9824908b21ef43fc8a19071a041c1fa921d13c62b8c5928b0f16423fac56c894095c70e341fa921d13c628c47f5894712524b2451649e396022cac5788b23164e1d1c356879b128e24a496447c98f92278a56dca2f14621efc5164ad98e061c24593494192821cb24c1c243279d09ee7be827b130609247a591c4930709ec7a5923c929b0e1499a427b84be540420783f50c4a3fa40b98107071a260c39083ef27aa099417487910f261ef43fb87f50e7e1dc4571827b15b22b6c5768b1316222ba44a68289070a0c8c9e5894695c72c7c5778b0d16362bac38186ad2a0a4fa256cc983071a4f5417487910fea1fdca80825f081e18947f48ae284f72b645818aff0b321e744a3892925924f9c57e827b15cd2b8e1f78771145a1c0c50c8a31142a534c50b498384be3fa4043898308b2090c0838a2308b2090c1248a2f22ca289c2af8ed70fab1f543e18b28930705e480581011ea2260a51fcb1d15c616645954983871a402c0ab4101820207520bcd501081e05cc1c68983097228fc0bc4983871a260c51fc24327a128565138a150b3228c24f1c72d128225d24c1c1732a02103c0ba838d27ea0d5c39280131f3a021c34f80ad05e5097ea80840f02e60e340bf825f0492260c9fa81569307097c12489832a0205fc8cd934a84bf05fca80840f02e6097c4f193f5147e260e5728983030a063c5f9498393062f9a572cfab180d2a9625d8586950f518c6d54a4986a203dc08293012a12))) (q (q (ReplayFast.packedGroup 6 0x1a9c6f749d58f821f344f448738d5a38f43e089d48d5b35344c442b588c6005c23380290d5a1c64a4b8873071e0ad2439c46308ce15fc691485990b221ca406c80d028926fe4df80e913b92c1e58389bd01c6264a6b2c7151989357e38f8d5b88c6119c28843d98e421d441ec878c987f1f9461f4d4d8fb638f2295c46708ca14aa697c7250c75348e38c851084eb12d438c827493cf38f400b8029021e045c12486ad13cd18be0158017072a18ba67fc4b70b2710342c9435f802e02b215ac10f0a2d0ac615a835f056133ee25b86630d3d14ae2d3852a998b1d2c82247bf8f7e2612660c66112dd327e018901b104202d264ac4b7096a0e54a3c845693cf32544f387d313d132563ec87df13f1275e4eb87d913b1315e3e7898c987f1f844f34c39930a1f4c4c44c3583ce46a2614c68f28053086a7991af0446445260fcf0b115a3ce260ec4570665301e14a865297f32604353898c97eb20b494c882e97e7005c1f380ac84d725841dc8964801300241354bf1aaae46c25f7c46308ca12ac4b74beba1f62fa6786901a97c700ac00b801f005225e25f0c1c3015905a60c5804102d12f7e04f854d252d2f6e02f8037227622844558f0b115a2074788922125de020c0408bd9880a04741458141278d09f6139827d00592f561b48fc295f32be4580c3b9078a2c025e9c4c900c6079c05991b520b12f4608994fb021d2c9602e91a895e32c94578819b033e065c5ef4bcd89fa4b9c8704b37a5ba4382599d1291ff92cc624c910695cf0e5c5734b2d8e961c543f3878c96570dec55340e781ce2c32594c327055e0d842194b27883e0c9ca474b25998a2bc45ea81a517f12c8e3a8879295e32c8c67d8af1183d2c8e6628bf4964339b4320c64119592c7e2758510963b103c20680c0963704741fd8f7693730a3498e45d5865e26e2276c33d0baa3bca217c7db064e10ba22ec69d215910562c1845c876313b4275921282db05b420a83b08ee30fb43b8462587b6189258cc27727312c5e1219040962b0e241f0845291370e04219889b154d1b7e35493ed2aa21b7a589c5430b112c468d98494961f33049e18bee954b4f0c5524b0d86f24f6a585c56519812c1e07480e513212c0e09e8daa95ff04749c94afd87120f8422a4afb9f8e520214ec6bf053a1b0a578c199033e2f62577c67f0d7d1416282908695db1dcc34f4aeba08a035c4b84ae9897625c2573c2910e112b962f388029357179c4d54ae195c2461a571c4a700d52b8640c926495bf1b347384add814e3c347954ad9a4be4a522a3c5450a8e433c23a85090972035c324860b003a124a127c24f01652ade02b8ab39d9e18c430f847d1563035c281905d22d92a966888191197d2a861b48365042d0cfe074833e8977151425d909c8c431884ab24a8586f63e9a453c7730ef64112136c03704d921061548035127905a6064853d09fa44ec45088a71e0e210479d816895074b0c8144a81807a1e248c2869e94ff0a2419192d08d6b0a3435a8eea86430a2419082ae94fb131c059925927f529ee29b87d494c7153c0bb49a5914255644d2406b85a6430c0354a5b8b3e0be43cb86c280db012c0364a4f85c63a2a524d25f2279291e4108a3f8b7a4312515c05d098e00dc8894a2981a606c40269298942f45440fb81a921dd2856a0988ad1fed16b627785ad0aa9278e3f787b493730e4414882d6935b233499c49a9a67207b42a080c902cb059441649a59142229497088c30b7a43220ddc1bb24e5267e06a899e9347149424a499f80a607341a68505022d266e2a584be9333176453f45f98e0e17e24a8c03d12a1262ea6a821293071b448aa942492a30e84981494d8e3e13ac28a49418c1a44f249ec05d261e20ac79541578246055a2bcc57f0af2160c82f491fa39a43f2446c4df1ea61372445c4a308f121f61878ecb058e408a3eac09922f91d3e50b8327143d1d263f392308e631bfc3984027869a014c013472b88324442384c41929491ab638c941c86830d047bd92ac8c6b02141f0836f2756051c82045df8e36177a312c16d1fad0d6638d838f06b104ce09993208bab23dc43e43df8e323d8a1d8c3df0761166ea5790fc8583044408a834d03ad01ae160806b00d251f2160c08d011e0b047844563827a282a28cc67509a622f225ec1f71e2911c678693f8887b1e9c84143a7827a0ce4501435d8bb608048174357923e406a15dc31701810ae60e190fc856f29cc1dc8a848543401c0078499220e1a1c23b847909d2433a14fc05d098e029c84092ff22b50a4e02e9100851f2aac55687bf155d0a0601e8fbf08e109d623384630b12146212fc75d208908f63df8a56831f10443f7845a82530a040948bef17be06045fc41798eaa3cb20b9c4c71e1d04a60948f8917a904a60cc818717a5032e01c80ca820b26e4a0a40f789fa32fa065c1a321ce4654079408587c20212043c4bd096e2ac2042c087071a02141b58453049208f4121812902e6032c9d582b902b1032e083858d051e0a4c06e810501ee05e406589b917b63d440128c2b15be063ca7f40cb81962ac49de89a1132e26b44d389a315b2157c090932a82f30aec1e84173810a04a41c682bb27a904a61c68087010a0dac2298243047a092422a8173020e05e412f93d51f3a1fac12e810501ee4fd413a8e51053e0adc2cd8129277a) (ReplayFast.packedGroup 6 0x5c00f86ff0d3e33ec3328985011a18d44b086dd076e0f4c37a874512c91b762068017003e023436e82ec8dff0e442ea840d08c6005c1788bf308a63a2c80e8f5515123b4c68a8e9b0d5305a46ba463b84f2169e25b869f06ea0acca5f44ed8522007c27643759312039c09a82910566007c26e85a70cce1ff420d837509db2b9c1f243759312137432f85a70cca199c31d86a904ca09dc1ba870701ce1ef427689d113a626ec77988bb165513b63838ac70dfe27cc4e283c509d91bfe38380e70f7a1cbc3eb892d138623dc77946a984ca09dc34983748c7713743338985026a0a44159943f05ae0dcc4c484dd01ce118c33384b70cca1a7c31d85a70ffa106c85b84df0bba13543de872f125a244c3548f490f761a8418286da8d5304d414882b3287e0b5c1c5898909ba039c33386650b4e1ff420d846908ce1ca437d87a1062d169e26f898901ce04d414884dd0cbe0acc25b840d0fe21afc18b442f936a100c1c3c747052b54149064135896e04d436183f9056626244c6895f1302039c3e08feb128e23fc49493ed12fa198c3fe87fb130a1bfc397920d070e25844a787250492097c58a4135826a104435687ab085e1fb44c4829512d110be09a846908ce104435687a50df61ea44c485a712bd04d64c480e7026a1fbc4af8985085e12dc32ec6c10cb3197c4b7442f8dfe039c3de83f913021cb449288fb27da105e4be866512dd0fe62348465180d04d64c480e7056612dc0158017003e00a44b4895f064a04d44b682950cba1fb4360898109be25e43548e670b8e39e214ac95f064a0fe407387bd096e261437f8381082e1b0414a865f0cb21cbc98b842e882f0e0437f80e70f7a105c4b283bd250525b6073808912dd04d6159895f12d20c944c480e708d2119c09a87a70f461bec2d385e11b2d169e4b4832501ce0acc25a802b002e007c014880312f2197438c89810b0a25cc354855f1ced04d64af8969064a0fe4073801f056612dc25a802b002e00a409a903f0b4e200c4bc865d0d82260420b86a912ca399c73c83bd0b7e39440e38e768b4f039c3de87ed130a1bfc1c0896c826b0acc6cb4089a06e118c00f802908ca12ac4c88f85011216ac2d381349323199c401491185ca075244ec52f026216da1bdc37b26924832299c46708ca04c429946e18e161bfc4e246dd802e02b45f98b168cd300ac00b801f005225a44bc822d129d0dd64f789cf13da1f5c4e042b385662624169837517dd10be07387bd08d211944be86690d26194c35086dc86eb039c3de831f09aa137433286670cbe25f44c289810d261b7c370895f12220cbc494896907022a9a182c69312f90ace18f895b13120c14144c98521ea24944a18289056601ec1ba8bee8513039c3de846908ca0d84144828b1322257c4c0898d1dee1a849574375a1ea24c47bf892d12261bfc1c280e70f7a135426f84dd06ea1b842ee86a10d2625f432b8bf90fe2105c4b4842f12c90c1607387bd063e0ac45f784d509be13743fc87ed0cb625a44c6830513010ac64ad8017003e01ec04786610cb625f44c087070d260ac41348961113a09941e8489d87c20f5c4b4896506fa0fdc44e42b1a5120ac24c8c46908ca0a24145895f1df2260231dc46908c61bf438386ff0c7627b2159c38505663e3487a442f86fa0fdc1de842e860b1d041fe8304931f12e494f425f8822097a440c3c316011c463418aec838f071c4d5433f8e220cfa3ecc46713350c861be8320894b129452547bf87263e42207c4d5081d1cf62a194a08e2f00f42374655809a521a317c41123d1039e3af80e68c270d9465e40b5806202d22b2c2ad1101046626681188a57053ca7a44558cea184a21cc0711d5910de1b48f70881f1a2ca96440b8bb23ee2200c199251d0de6019942a86bf00d482b42b58302418a0c7c19f1a65039e71e8c390d5a0e5407387bf08d211940c78c9508ae0dac208840b19fe41148b289cb139a194c37e8717077e276c33382b4831f1ab41ca80e70f7e12dc1db896f0cce196c33091650e7a1bf437782b50822063c4f1832d0d810ad64db89f713e2272c349837704eb09a4276424383da34c2073c6ad13aa12d412182b5048e162c13a80e702c31efc4c640e7886e0edc1238029056a092425a824102ee0e5400f852b026a0dc41428f9312ca45940148017022212d40bb80e7135e26444ce89bd02c2039458540e78052005c08880ad096a05dc0738b0706be15944c989b106f2047458684011e2d0d7e587816112ad039e4d08997131e10041bc811d1e2e039a13ac2470052005c1248111015a12d412081770b7a0624439424393aa1efc25a846708ca090c1b68411081e102c12f843713d627344d985b70e3614cc4e589e5077e550a121c24313aa0e5422a8e3d096a0f9c57e858913ce09d426f87d9134e26fc4fd8d0f0db233c2121ce3d08c6005c00f846508720d7c198824309be022c25589d6887338f43df89d9087227541ca862f1fa2278a317c9d5096e0cb436086550d3e275419884450c5e0bd24ecc7d913d51ab6356896893ab26143e98e3c93930a344af487397c6091c4a947bf90e626243df8e3c84bf12dc25a840b04bd26d63e387c113f121ce71e802b002e21cc4ea916513922d144da89d893931f0471e49b58cce196c1418797096e1afc71e87c113de27244da89f504d2)) (q (ReplayFast.packedGroup 6 0x4d41f887930e9609e4042813507e20bdc13283b9037a086c0158017003e00a44bc898d011225844ba83ef0ee2251c4a5894f12b621ac7bf837f165109fe1fe83f7139909e60128279187e25a213cc0850e2a09ea0dec1bd04f209ee0b0897a84f3021423484671c7a1ddc71e8085114e0bca0dec0850e2a06f44c2897b1c7a00943f18968837b04d40de825f810a1c844b041bd810a1dfc0ed8715130a0374042877b0efe1ef437e837b04ca0bda0a5c02512d104d609a802b0052005c00f89790296058471e808508d2119c3bb4161804a25a404287d1198a26320a5c02512d202143bf87e51c7904d604284b50052484c09a8025010a00ac00b801f00520944846896512d2254c4bc83bb1abe53ac4b9413597ca254a012c1bd010a04d44b9871f0296058400b80ad096e11a40128d5b213e0bca0dec3e90109058600b814b015a04d4042846908ce0584228844712e6254c38f86fb096a00a43a8877502f62f920b0c085037a1c7c6628160837b04d44b9414b810a04d4231846712e61c7c2c18510826b0214234802b002e119c00f8029029638f40de874b026a25e43ef86fb04731c544c24135810a06f477f89571eb625dc0908411029648c42c7874b026a11a423386fb0e2a234c4c241bd8296058671e8085131a1f1c9e98984829704d4042802b002e007c01487eb0fee1fd44c68979130a0e143818089080e1f244af8965081a0f52044c089037904d6042802b002e007c014895b026a18bc1fc898d17f2052c3de87f70fea25e44c287030e5a249447d8943082e0fe44c080850c5e263400f86b51dd6257c1b0832f081a0c743cf80890179052e71e87c7130a199c4b7413592b612dc09a86590d7d04d667f81350722021425b801f0fd648c422d92691f4a197209ac4b7065e1972073d41f18d102262c785950a6625da042c135010a039c044898905622fba09ac0e70511021609a80850d160dd4080c27f0201021604286ad216e039c09a82b3096e12d423180170052052c1f583d7015a05ec736869f0c1a39a472a8d5728a230520a5c2b3026a039c04286ad207e137c2ee90b71b2e05843fe84b7096a11a423184671ca2052c7368e691cd6395434f920f0c1a1c946778a6f1eda476460a414b88ca0acc07380850d5a40fc26f85dd09ba04d425b8463003e39b434f814b0c1a0da41b284a9042602f472a8ba50e0a323c9178e5e82c3137407382b3096e198434f83751cd9021609a83e1026a0e24159823902c240fc04241619faa058211cc13507120224159846908ca114c1b5825f19fe1c9438d86530cd502160448135010a2fba0a5c4b7243a1a7a042c017003e022c0a5808481cf02244ad898901ce1ef409a808904ea0e2415984b7096a005c00f827b081a2c541f0921d0d3e0c144be82791d161c1c4b283c10e8a254c43983e304722c5c123897312ae022c4a785850abe0e0c5df8769054e2bfc49f4279802e0eb486d82f2826b0e644c480e70f7a04d4370808904ea12d4014895b130a25849f4892711d609e454280dd077e2fcc22483e707a6254c0bd89650252155c88543bf8112256c09a8985070a0e644c486e112c2039c3de93e9124e21ec13c833d04ca09d415983bf12ca1d1437a86cb0dae10bc742898d0fe2137a1dfc0e70f7a24d44c682ef0e821a2c37a42798732022413a827b081a25844c482b3096e007c1db8279077e259449a8625017a0f9414e8318873304d4144c08912b60a244c44279931225841e48952826b330409a80890056005c14184b70d3e0acc13c83751bad09e60448376826b02240158017050612dc34f8135076e0acc13a839525d605843fc82f3015a08e413c837792b62584134897c84f312dc34f827906eb0c144c44279896a16dc00f802b002e00a46fa898d12f206f62cc8956826b262425b8135037a1374330869f09be0224159846908ce039c3f687f904ea394413c87370df509e615984b7096a005c3d5875c84eb256c1938968837b022400b801f17de023c33089890cb6256c4b0897d060a26041bb870b04e904d6044802b002e0a0c00f8661011e13745f7408993120e6404482790609022604483990d161b72044c089026a1754159840d002e007c2d3866509da0232044c39913120224331830481130dd44c480e7100606f409a87fd0836022414882b3003e0fcc11d83e4837b06f41b48089026a262407387fd0836200c1cc868b05220acc00f87fa86eb0e6434582b30fad06f609a829105660b5c4c480e7026a1ff420d829105660c544c48399026a005c00f88ef0cca0c12044c39901120fac34582770566005c3d2410188d2118c697408987160e64345813505220acc00b801f04ee2c6421a82d705ee06f47a593ad015a04040468089081a2c52044c3751312039c09a87fd1006106c04485ec873304d44c480e70c6a12dc1cc869f0cc61ff420d82b308ce41943d08fa8873318d431d898901ce04d414882b3003e1bfc3f7836906ca0e641c587fd10061fee1f285ab05661f5c17883f3036e070c10947ef826a0a44159863b05ae1bfc31a8017003e0bc405681cf0392070c3f78667011a3fec1b684ec8fdf26240738375026a0a44159801f0ffa200c20d831507ca47842f647d7802e1eae1ed87a5815a0bc237fc63b0dbb0acc1774635826a0acc31d85d5081a262407387bd096e) (q (ReplayFast.packedGroup 6 0x10bea1888bf115a3c2c03194bd14fa3c44977842f267d18d604d92468c5f39447928baa8c4b0be482545d58f121a7a2d3c4c1014e3f7440f85bd2ab511ee51791f11435041e25382d3009618c423d828305b2041a13ec4ed0aa9005e00b827c8b3b005c5ef4599802e2a0a2b9c0170ae504ce00b813282af005c0ab4209802e0822091c0170245165600b89708adb005c8d34569802e515a2afc017213914ce00b93f289eb005c9c544ed802e4b0a25fc017255512ee00b9038896f005c79444b5802e12fa016c017005911a63c4846789824c4c7ef92d708cb13dc2de8e2a81df43f40bf82d3094e513404984f7026e03bc421883f1216238c2b6446385a6129c35d8092888f23348a244358a1218b49b244338f0239c2218c9a51e6d10be9b882fb12023baa20bc4fd0ad1104633f8118881b1d942e593a5267508e60f68238880f005c810897102de466a1fec017207648640229021017e02748cd81d519720b548f083a50e550ece3ad83b287f714dc2df856a84e320f4431827087f30b4448e40d7861e1874316866521961b1406b905d06661a1c27a92850b623d621fbc0170cfe25c404e9457066a12ec323869f227a41ac57743ef88de15ac1f3c60d22690f8e02f8543205a17641f1911687cb005c81a800f015a01bc16f830f1e2a02742a18bdf041a417c2bc8eef26ca0ccc31692850f190f8e0ee851d01663ebc966432f861e23e416f903500de02fc78a84d5065d0f5614388ae87a344343238334877f0b8c6d743bb806a230445f88c31146205c237846d0106099ca624399831626a21c3c099006a017c2608461118222fc4618f0b115a205c7889221284a4b34041828d080a048415588851112215c48286430bfa221c979853d03e90e1620887eb24610e06318887c86ff16fcaaf437d80be3c2c4569307119650921bdd02d21d252ea067c03700f6135446088bf114622b423780cf28490dde2a1928086eb3ffc0e5869720790d86153898286ab4944a094335802e19fc04f8ae922a50cbe942833305a23bbc8f087a90bda420a13cc11d04f10c963798554863b005c069805500590c6e0d493f4860b2eb415e8c9885ef1e047d992d709722502163c1ed09a206448d442b39cd2046c61542178a7a2462097c1cb013a1524079c01701a601348ec81772402085c5508125025e46347f6810e81df03cc00080ee8563018c2668853000246aa14ac8b70f12532a144c7e7063509fe00b909926621eda13dc37f1636245a13cc405278d09d6018895c84d7067461a425f8eda4c649ed42398b7e55a2115cdaf1db2079c65641bd89824324925848482db018c2ce41619da639a436b8ec4829743c468a413586d241ba080cbb7011336bc09e8d14810b331c65f818519f100ae5bc8bbf16fe248c5ae402987a206fc1ac40258c561c4200fc5971cd5005e00b8e3d004a02144b4801f0fc235944c2401f802e38f40128c5712d1005e00b808508d2119c3de87e90296007c31e8029070200ac390898d17f20ff445386fb0e7e1e6c4a38929154e0402015c017010a1fa44c68029003e18f40a58017010a1fa43de83fd00560a243a3896117f20a52015c0290f7a00ac4b08089128e24a4906408982960ff4014801f0c7a005c04287e90f7a2fe44b2879b241a1b9c49288fb0c86453c4e4402b82960ff401487bd12c20e041dc952e8053005c04287f31309007e00b80850fe626144c0801f0052052c00b80850fd21ef42348467131a25844ad83fd241a4f84496826b10da1d448a786fb12be1c741bb8a7e8053007c0148017010a1fa425b846908ce0fe43618777029602148a7832b04d63942014c14b002e02143f487bd004a09d41fc8289131a258435083f7070d007e00b80850fd2052c390846908ce1bec3a8827f0e7e1ef4232801f124a250c4c683350f361b944af401f810a1c8423484670df61dd40a583810f7a118c39787031e9225ca00bc02512d200ac00b801f005225e4044808502c21f8c11c40899c7a021404487750efa4112044c089026a00ac0148017003e25e4056808509be05b44b083ef0ee2022c5f7416d804a25a43f28e3d010a005c05683f1045605b438a81bc8457021400b80ad07e20a241dc825e837b00944b4808508d2119c72886fb07721d444b24135804a25a40428017011202b41f8831f05b60b8c11583d10f222cb438a89610f7a2634591879309be0ff44b2873f03790226012808508d2119c09a831f12d208ac38a827b1c7a1f9c26f898d07fa1bec45387770e7e1d444b281bd12c20e3c1aa82c701110406080897c8113119c042822b0e2a09ec71e8469063e137c3bb88a70fce263401289690df61cfc1fe875112ca06f44b0838f06aa09940158029002e007c4bc80890f3a252c7bf894710d6256c199837d1df610cc15789570cd20a14384422b805600a400b801f12f200944b4831f010a26143f18e3d02da25843908cc5100105b60128969130a0e043f18085241a24c47bf8efb113e255c4b2816d12a608ac1e18430837b0ee444f8e851d16225c3649120826b00944b482791c7a137c09a808507e206f4728825f9d0a1b5c4538e8a837b021409a82791c7a06f410d825f114e0a2404283f112ca1d440b68b2308ba255c38a897d07f6226c4c24289810a25948a7832512bd097e13c8e3d010a0ee412f88a7010a) (ReplayFast.packedGroup 6 0x39c467785d1085204f4566406980d239ba10ec21d0c524d9492f8462843b0b8c08141538aae0b8c0a9858f07fa43242e8821d1dc51996810903b2432502a25bc4d518d237bc36889091ba5118e04e84be83cb4d8409e8c4482a7155c0a981e5043b17443688e7083cb432446188171e462b7a0a9c1490ba2171c7744149806a017c2609361037a432409e88c1117e230c1fe88a3115a205ca359387259a020c30b88ce820701a473886cd1cb901a636c8e710da2393a015c149181e36340158e351c72054c0818dc50d721b5c034809385be37f2034d383094e513436b84f70c5a018c2e6804509aa0874169941b08c63c7487e809300d20d6c0bf91f70d9212dc0f28e8919ca17b49da44b788c6382c0778ce8843b17347288665043a39ac33984b68d731ae436b89231aad040e0a98e391c6a00ac36e8d8d0b9a135408186d718ea0b7c2318c77188a03be3b3833901dd1b766c685cd09aa040c63241539c72363471a802b02a61b7222ec48d08b9054e6c68dc502a6383a36ec6d70dce1b7437a86dd18f11bd615e8df88dbb185436e46e789aa039a35cc463123d054e03185cd0dba010ca189569037a52f446088bf03c6228c78588ad08da3c4499f815327d9040e253804500ce040c54d85ed04163fea197d41f18dd079687e809d096e055c77e86b880573634197802b03ca2e5a332c76700a2513423c84f70c1a4034717421d9d7e47d485941e59b8a50c445f8f0b1e2222b4a12828d09824b344618817118240c492b81e303ca018ca5e85cd006a4c3c8d082ab043a4702015cd8d065e00ac5cb85cd09aa017ca1888c31192205c430919d1b8a199401a808305461b9c37a86fd121231fa273c4e719d11bf663f84e71c751bd63328dfc8dcf173426a8df90dce242463c46e799b6385c63c830f1e2a0b7c19981dd083e4eb452082328dc306c432ec0d3240212ea273d0fd061e3c540bf93a106650cbe6c6832f1bd22ecc03184c11da652f420386d30d924cec2de8ed51da23b5c3d381190972445c2db851d03ba4b347d79220880f018ca5e80350132130445f88c31e1622b440b8f1100c24e3ca1292cd261e0a341558889120a237429086eb09ce3cbc32143ef827a467a197c40719523b4c26a86d307de0cbc76b440789aa0582015c4c11b1a101c2e692332862230445f88a31e1622b432e80af00c652f44918a7d1e220184977933f03ba079414686f50dfa3cdc5b6802b24fe2f1232ecd8d080e50c446088a3293a1b8479b8b9d1b1a50c423584c109aa12ac32e46e1a862230c40b88bf115a230445185cd063e1b843508b8100be00dc9b0942501063dac23746e189aa1b9c4848dcc880f3634a4e831f0dfe018ca5e8de90dc2432420386150d923cdc3838bc1134a2ef2383d22f04460a4a203c063297a1b8486485d1008613045df8407102622848ce942708da11bc09d82230c2e48847cf882f11624cfa37fcd8d1bd21bfc65484c1061e40d402d806f0e0e43247698f37114222b4242863d0d8a51943d4928520011c1e46088a31e6e033c5df46ff89aa1bfc381c6c91c851bfe773890919651bf65b18b8724fe2dba37ac03726c24e1c8dd93708dcf31c43648c6e8dcb4e1c2378f23101e204a370c8c107fa228c79b8bbe82933d040a4465d9186205c02f803722d6197236ed4310086511a32ec8c1117e228c456846f21821212312c13d1a2117d62768668880f3c2c4568c1f1e220184977933f051a4a8a1fec03700be130446088bf1186228c4568817270e11bc9669427233a185c7a243ef9212390a0a4cd8d02920fbc71a83fd080e464461143fd9b1a17d48c885cd1caa0bac1fe8e7d1932067c5e98e990ada359c8fe81df1062217c9cb45f59b1a19fc26085f500a218a494a847d05d61d7c27b8e07033e1d322facbad1bba199472a442f85f24c7a1f7c1491b1a38d41f7842f2322052471a83ef181110be71a8407980230543328b4e87df0fbc8c88e0e87df36342e684c124a623044619031102e0fbc2038e55174a0144314805f233a11f467784f729224eb46ab44079b1a19945cb43ef9bde1b446e941499b1a1aec20383ef0bea50c446088a3246619fc3508c1518022f74021804708de11b430b861109ee13e42178bcb013e019c17683b70c4a05245f64625a062173434584c108c2061c29e86350ad61d0c40889370db21daa2facd8d286222fc45685cd0cfe11ac26a84ab153617b42fa87a70d7e18f4a128b4e87df0bac6c683ef07fa50c446088a3206222fc2e692330cfe1894021846f08da183427b869f07421972312c3a118d10fbe6c694311182228c818867f0dba14d42e68e070c4a067c1f746dd813a18be33f84b48c4b00dc0218b84880f1aec2038c2a8293034c0d9802d02924acc79a91e5238e0302095c6470255101e175867f1b1a39a46f4862507fa32a403194bd1da2104436c8ed687fb101c1fe46259cd23634743842508d61354255862f17663c9415480cf1036432443b94630c4a0ca235dcdfd0d6b1b4471d40cf9186205c235805f006e45ac06746ad884a243234bc6d11da918be26a85f508b240648648b391186109440b862e8cd33cb425a4665a8624944791466386721d941e7465d8ebe027432e84b70c76313c623819f2311197632e856b0a6a12d232ec19f13c119660228d948c77195483f838d27a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f045df84110db22f0a383c4e70e0d1cb65e28bbd16d60bac396475d806e017c2308b0523861a34237474d95c232223a2c6d9178d1d0e5c68ae10db22e82397c0a308fe039c27385f30e5e2e4410e8dbf1bf23c8c4098817115a230c36c9425282618f470b873f95de38643d38e128e5f028c23f80e705d653dc273872b0e5e1b4439f472f814611fc07384e705d653dc397873f9ca2335c0b48d428e5f0baca7b86d90e5e44ec45088ab114a22b440e88c3284a3c94a09863d0e7e376c0b48d408e7f2bbc6e787a71b911cbe3978f2519951cbe4098817115a230ca1294130c7a33ac674911919c91caea7b82eb0e551cb6744816916ed1cae5b28b7102d22e3a2f9c5f319322d5c647872d102a228c395472d9e4a31a2395d13b188917ce10d85f28e13228489d45f38e0e36fc5c88df9108217cc70b47078e0e2d945c6913b0da22c145cf89a517351c1e383913b114228ac60f8bda8e0f335c66586d1070e1bfe37290c88dfb19fc1d044e7814611fc27346e5806e28ac37246f5806e230445f838711463c2c456938708de3c4497784fb137117ce33f86a10dea504c99d85cb0be51bd61c38dbe8dcf0e1ca09450fa52a143c2fa468799222d747918c6e8cb316fc65545f587ca17d43c786418c8e486a2f9ce13023238622eacb611f162d6a2cdc54d0969139e7aa80e6896f210463c40e78086039c60744078dae30521ffc2bd19510f962a6868709690e9e16d949c81cf135417480e686f70ba471c41e589aa0ba4a5f41498d922ee2073c2db297d033e1748ed280d319fc1e8859505da20642ea4043981e00ae0158d8d00d2039c1bd8d8d0086039c0a48dc5074e1a2c0f280cf1956171c253944d23364e6c2bf82110e0a290a0f2cb971b1a00d41f28cab0b8e3d2c0f243e5806a017c3508e370b8e4d0c9b088c3119204f440b886101060a8c7a584e702ad0e9e34584b71e961bf20a4c0e7008636340a483a707c90dd604e8374874f018c6c683a71db23afc416882f109e205c1ff8bb720f2526468a43ffa33a3d2c68a43e5815e3a6474d85c703ce3afc418885f05c60bac72a8e7d20b2528c0cb8d67025e33f21d3c67f0c524a549b2858321f905266c6804301ce1c1c0a483a707ca32b45db84a70cb10f961fb919116ad0e9e0a4843500f60f947a582e305be34540aa8e8b06b60e9a1f2c3e51db239b437f8f2287cb01ec33f83f724d618a494a8cab189605549b285c7027a15f450641499d360fdc64c40e7808636340a480e70b36383c1f282df080e0ffc5cb4407813a12fc34385690a86130420383e3267610d42de878d20bd166e6ee83ff170213041f1953487cb02742b4859a8293010c0a48e0f18fe43f41878f1500a202742b483e50bb215fca00847d0cae51320a4c0430292039a1ffc4a720d9052604e85690dae166c72a40439b1a010c0a4837b80c652f471b41498086039c2188dc481cf02742b48e388087363426a81490d160dec07380430c2a51aca5f86f5176a3d2c373437b8d16135407386d71e6e228445288c3219216f41bd858b18fe1c24456846b0d42130426a941f206a3c5418780bf0956055416f805b1fae297c8f08a791412120c242837307fe047c994458b8a86027425f868703961414943437b8e36323a073c68b09aa3d2c073846b1b1a13542558155199e282409e8b8482933634383837b008613540a486410e361cac0dc854919564d0c46088a308da13dc945858b0be61e04656464185c61902395c04309aa1c6c1088cab0b8e51ac3068cad0cfe0bac89e85f30d3211643828b2e8e370fdca5f47118cfe44f20a4c6a10aae05242e38cab07ee3b621bdcd8d0e0e1c4404e856906f61902388c09d0ad252721bdc09d0ad21a842ab84d5029232b42e894bf1dc202fc942837a8e0f37b41fb8c688dff205ca6046fd8dae00d438386ff0e120b7c37e46ff99361bfc6244709a3ba40d2383cced1cb21bfe09e85c726c11bf601a86fd0b8e4d8409e8cda8dfb017c6808d6b1d124674839835e8deb0af464146e780861854a358f371156207402f919d19c919966e585691b9101a6a928068896f2eb418294b0837b32644848e54819f0af42cd40699c7200ac03481bd1c76033c171821d08cb46445cb421d8da23952067c2e31b1a3d2c06788411caa01449088cd723e6350a067cd8d019e18a487e9365043a160c94a41bd805601a40de82e30d7106f66c6802b1bde010c03194bd037a1e0476d924d248213dc0dc846d1aee551c45041bd9b1a06f42e88ee2837b018ca5e80432ad243240de81e3118222fc4518f0b115a11b42378f11267e18440a9c28d1e02240432140cf80c637444998f4b105e490c66640699c7212dc03480cf0f02383c10e9294819f0b8c6c680cf172e31fc9cd81530cc9033e3c0855708ca072c92086e7019e4d0c3688e6a8dcf05242e38eda8dbb345c4848c4a8d731b446fe4465806a055c40a88171146230c9c3846f08ca43220abc05f1e464674677406980d2055a34cc6ad1ce210a472843fda322326210ec6992ab9055e17182eb08b2363426a8b9702ae17cc10e8e711ca217442148a8e843b1ab454785c71c6d055e1718c7f02a7011404e92171e96019c81d831720ca0d9c14b81570115040e5dc890916ad01a66c6815305c60bac22c807b09aa08742f9810324d6055470380690da2) (ReplayFast.packedGroup 6 0x26e3648d528057026c23f80a30086033c7ae82df005607bc345802f09820f8c69c8d671e6e2c146a7402b805e033c051847f02e600aa11cc2db0135038640780e1041f204ca1341ef81360b8c6ba802f813608e401741e5857a31fa017c02f0136033c23f8d8d05be3d740e284d52086381c0c581ee805f363401780cf03ca1a2c27384d5297e40747ae800f188a40d466d84e72086071416d8b651a5a2054a1386c9026e1b4c6318d28805f033c6c681c52086079434584e70982083c16f901d1eba00bc5b2843119ca176c95b83e3218a13dc45186c9270e34121f1c1c5013a0f8a218c75d19b50f8e95b83e30b323f8a208c51d06ed07960f2809b047311fc10d80a305b6010a04dc09b1bf907960678d8d1eba0792107c09b0ef9079604d84d503ca083c72882eb297d083e16f8a4e83cb36340f2818b019e071482184d508fe07be2558a2083cb139c04d8e9119ad026e04d841101df11fc051802a81371b5c04d8f5d019d026e04d8d75013603bc067831f09aa1b4438d8d5281df079406781c505d2026c07781ef15c21b6462e41ef8132017c2308d451a6a1b440f5c3bb0dfd0796067809b02e7410c5b8409b819e3d741bd949b03ca033c0b9809b07ee1b4470b409ba0860c7c26a871b1b8a032404d821b0aae11845cb805f1e460aa41dd881304da1b4410794690c1a1b64339913d1c9d05ce06781c502e607ac64386cd0e9907ae0b981e5019e071482181eb0da237320f5c1ef1c2e12dc5c8417383ca033c0e29043013a05cc36c874c82e715a40f58b811b7e05cc33241eb807e13040f78e1303d62e420f7c0630192026c10d831f0aae118411c874283cb139c0f282e919cd079618f84d5297e033c07784e707ee0792077c0cf038a139c0778c5115c21b6462941eb855248b2077c4e719ce03bc0f2c6d119d103be067904309ce02742b4806319b62d9466581eb10563c92075c3e50879033e71a84e703ca033c48f80cf03ca07bc6a580eb1c721b2402884e708620b6c16f8e0701de3712218cae319d103ae71c82db1b8a1b240758c7f22ae38ea075c70705be13045cb803308c21b2487e817f04360e1c26b85bd086218d43478e07067203aa218c03300be0c7c40a882d115e020c0408f1124422f64a1240eb819220f4427888f01d644541e78137226d033e0678e0e83df0b8c0f2c1e503dd1046174949a84e317346c641ef9bfa352c051847f01ce033c13881ef1c1d0ffe392936484e31c1c051847f01ce033c70791911b8a014415c818d01922e5c70382a91e460ce41388814874f10445c5425b9e1622b478892ef05f617f432188ff0cf9096688c8d1883df0ae417741eb9976451467240cf814611fc06780e683870114175813983aa02b2067c13905b6527c06741418da237fa09cc3a7019e04e469d86d70d923cdc6ac8d7d22ae316c58284311af504e61d380cf03861b24273949f089207ac0a086d30271050663591571be504e602f80410192026c10d84610c2a3cdc45088ab114a3c1c456881d118643242de9101284a020c4028137028204e4145825b0c86240c48288f31112174c0f791cb02fe062ca3d825483d70ffc5e0915716b1070e06786c9019e139c1d3949f08920104064831f1bd2018c04d84611e6e228478588ad100a488478892ef04b609640f581c2889333443648f371a3e455c6268b050862346a1d3c0cf0d160e9c345821b09821184224805f0d1a44ec45088ab114a3c2c456881d11861b4c3648677264e4324a0981370b7a52741468d7908a231648ab92911b011a3622484c1006e017c10d84e70d9234b440a88af11824c9c04192cd284a504c1c1828b028b047c0a2884711f63da495044498d16086c2608461089244ec45088a51e1622b446186c9282619dca4e828d18b20af48ab8b7a851b488478892ef267e1014146812103ea235c42b467789fa026c29e90b9031a1a3c3468b368893139ca4f8cbf0892139c62582bd16c91126364853d063e139c665809b0982118479b88a11e1622b441c92211e224bbc33b81eb051a070e77a88750c85033e0e180cf0386112417482df1d161aa417484e719cd1cae45088ad284a00dc02f88ab103a020c145932709824b3408f8a2b183e4a8a224c1e50387070c71a423982e60eec107d0c9006e017c2608f2505521b4436c88132892174c456825b04b223c41078484801b00dc02f8461270e11bc224800d04ce37fc49e86e482e7032401b8447160a07b49c380e502e5070e0e187072276229446190c90b9608e41718d50889320b4457902a8387070c03d846b09aa1cbca5f41c389ce070c9d882e305be3a2c6ba81691a29111e0318446847305a4a3d81c08387070c6ab879b1bfd070e11c81c31c6a139c224918b0ee23162224cd71197e44ec45294551ae5070e273846b0a26112471a918b0e5606340b4913b09fa288c0e186d119262694746472ba316139c62584e71a2a1b4427382eb233605fc3b48cf8889338d426a870729f205a40e085bf05321124744470789ce338211cc21b04721c1c3958b5684731db4273872b16ae1cb411c8bb28f371df4a7c81690382172c72884491ce11df62738cd68eef1044738472b97321354a5f84e70e551dc636884e7197644ec4d28d528edb11ac5bc872f16e91dae2738ce28ed314f42068ce9082233aa383c6d10e0e)) (q (ReplayFast.packedGroup 6 0xb1e00684c116a22f3c61d8f230402204c36c88ad1882533c9c040e7801a30dc5a883551e45007e00f8e0f2322527200fc01f01ce0b1c17d803b25522e9440f8f0b2442077445684c121024b347ee8d8d0a3a165c85d8e6a85f7327c5c142c781ce007c36b82c71bba45845d642c7801a0bec8b082c717390bee36c8ded1be219fc43840e7801a039c60a42c78cfe4a5412dc78905d9039e0068c2308fe010c006801f0dae0ec412d8b510cfe18a489e80e684b71b5c006806309820aa47918035265a204c0ee8f0b115a3c7c96682f90a3a42ec617867f0c524a541be913d0ef248c47ac927d291d007e71a825b01de007c1638e55232239b403184c11ba64aa440f8f0b115a3c7c91082f903ba39ac17d802f8f4e23e4362802f070f18f424485ba85f71b4c73842c784b603bc00f8e550b7e14dc03180992322374c736803b25520bec163881f104a33bc6ab8f0b28063cec3478ebf0ace18e46c642fb8b7e14dc01c81a321ce449c614881e853f440c825425b803e383c090d191293503be0068c0e805f152c8679382803f00bc5d2802f173203bc017801f0242504c36c825b00760a1e2d38bb484b72e241d38b868243230441092a9170103be01780ee81cf1b645a9402f80c61a84260802f0062039c0bf90c712ce448c8d4881f10460a2c78588ad102e3c7c9668081080a0c8c0908383278d039e01780310982039a0fcc323228107a6a538d8d006213041b184d70b7a0a1c862402f803e1a8400684c108fe010c10d802f18362fec60b838709ae504c2e58777183100be00f800d18560034350847f0086086c0178bfd0db207e2017c06309821184988803505520e1c40a8813265a504c78588ad005e3c7c9c092cd03d218d417d85fd04b6190c37494e7120507e60068c03180a033e33f93a8803f033c00f86d7174903be0068b4e803f05fc03184c103f200c486386d72352207c41086d3115a0df44608e71267e135c3d3801e81cf406c8408fdd104228fc6c640cf972e11fc067821b2102039a067c4c11b1a033c0fc80310dae03bc6ea8d37053e4dba067cd8d0d42033c9368d8d09820f8c01886d701de374a1f1c00d07621b5c60b86e718310ec60068c00819f363426080cf006607e436b83b101df03bc95443b19baa439c14fc821016907e60068406819f033c018829e81df291c7ee40cf801a1b5c5eb400d81de0b6c006402b85c63212006c0cf001a06e401540cf814611fc02180ef001a033c273802b03d7407400982df0a9207e2077c00d005606e402780ef0056028c23f804329ee31fa096c6d9196103be6fe80ef001a00ac0dc82e908fe028c0218549230e1b6471e40ef876239b41d894b303d603bc1d883e3001a0b9423f802b0db206e42a48e4d06ee4904096921287c700348218d8d22ee391a1d8c00d03d6410c6c68063297a00ac0dc80ef05ca152427386d71c0254e43698e710bb249041d8858681df00340f5904301dd07ae006802b0372013c0f543b18e3e362490941eb819e139c21e84491cda11fc05180430056003404e81eb07c610c45e241eb876212dc36881eb1bed12de75288411bbd0ec635083b08893130466a8d0316da33cc79188410dca49d221ec0cf0dae11fc05180430056003404e83e31cd62c14a5c8e54886313045db8ded1e4600cc1548813102e4cb445688c315690f8e97184bf0bb607ec0968ff082e305c4016400d801a0b6ca4f837b00190a367708f8b1db10036006802b014611fc07394f719020f8c14680cf001a00ac051847f01ce06ac8cd802b03560b8ca7b84e7086232745ae8c51227622ac452881d1186509c8649413026e16f42e5843c886300ac0d594f708623cdc36488ab114a1b4c40e88c32192504c2de843d026e509c2ea8b5e887b093412a81fb08a232da218c02b29ee31e21f1c28d019e003401584e7014611fc07394f707c60b8c4528c6f11861b24369941318e231cc7c58c6c87c7319c89d8c42851b00ac051847f01ce2a2401580a308fe039ca7b80cf001a139ca4f872f193a1a1c86a8c5081c31a2ca5f40cf8056028c23f80e7035643f2006c0a308fe039c00682e3019e390401581ab21fa0b8c10d815f09ce385468a913b11422c1460f802e819f033c015821b02be0a3407086c9005606ac87e8e9c851b033c5d840e18d920382067c0cf0d42086c015815f01c200ac11cc1ab21fa383a070cf3711422c1401740cf9bd200ac350821b0132057c07080cf035607be87e8ddc81c3139c66540cfa2764b0401788a0801b0034a7180e1019e003473486a10056086c6e983870da6504c7388f8b1cd5038636b800c819f00ac5448b96801b003435d402f9e1622b4146400d801a033c71c400d805e1a8411c802f0d42086c27384c1001a396c6798e750dea44ec26b94130b961caa006c02f0d42018c04c802b09ce1304230856d03de39cc72b8dd519e200dc1dd8b0509ae4e1c23780e1001908e6273823903de339c1d8ce1503d6372a11cce110ed6371c0f5c063013211840f541ef80f61cba017c02b005e2a245ce80cf805606ac27382eb0cfe0144314929508fa1c7c1d885148137347469394131f163482017c02b15122e74175802b151202bc27382ef0be62e62015c239005607bc01780cf293e03bc04d901d001e40d462a402b847200aa0b9cf5d1b1900ae0f7802f0056) (ReplayFast.packedGroup 6 0x4e048589427270a1c5c14583830bee1c34434400d805e02ec06680bb2552007c26a802f012202c47ec8151223a003441088c121924d0c2e88103177a2efc5e0946f1785040e10d80af063e2c840348102817700bc03580bb255105260bf805f007a4fdc9e190c903ee15242de824d026e546205dc3d50982017c241809708c2207c4118821102e229446090b1284e4e1438b82ab04ce047c50a84e30c2e5314280406b803e00bc88e8b96805f371405d81491c1e01ac8408b9700c601ac840803b23560794260819d235207740f39277103e3c2c78882f9005e06f68c88e38805f00ec93b881f115a130436486d3005e2dcc5da8bb91776153c0de402f807649dc40f88ad1c7638f40178e3683cb00ec84080630982029c5d9881f23223c2c4568ed31e22488475f86d305f207747688ed7005e1c0a035c01f1b1a0c7c11f803b014e207c7858f1105f207942328bb7094e01ac789832e83cb00ec053881f1e163c4417c86c90da62e5c253806b1e263b8a0dec7a7070e1b120a4c0bb003e052463f8e35037a529c02f803b012e007c18f84c1014e456c7ee881f104620a415182ab054a172c2df88ad102e4e0496680810c7a047c95186a109960bec31f86a701ba14ec29c855b0ab2148446a88dd11b623b4444892f06760fd439a87130c1a19ac1ac8a73051229d20ded4a71b1a455ca92414999be31fa05dc0bb1b1a007c0068149037a42042328e0e837b36340de806919320ff49358b57249e312a0decd8d063e13540de926b2322040c92786dc837b06f474e414980763634053881f1e1609e40a490811d7e48840ee81e506c22ed45db902d0da62eea1b0cf1105f2012c25390d908ee18b428190cf20ba0d843d686c286c33afc71b41e58076029c40f8f0b2442077475f908104f211fc0f2921f177107961b081e5050e0cbe2d78ede850f1b4c3648ee283cb129c86c804b08ee140c867861d0c5a0b4c2ec87750f462b242dc844d08763edc982414980763634053881f115a130414381e502922e5c9c092cd1fba18f428e85d1065e0c3c3628e3d0f4e38da197ccab06ee32c20a4c03b02910a1e01d8d8d014e208446088271216130426a8287065e040c9278fdd0b7a0d842a183a7013e242476f8d1722da142c81e86731fa50e9ea918cac86c33b643648eda865f0c7c03d82bd2a462c82143d3431b1909e601d80a7103e3c2c74d86d31d3e09e475f92211d320774816832e84f300ec26080a71d361b4c74f881f115a05241b083051d3210449664149a2e2029a05dc01f063e00ec05d8149050e08fc8c884c1014e09e47ee4287817600ec2608fdd014e207c7859221115a4cfc2cb8c1f1d32169c74e41498176007c18f803b0982029c7ee8149047e09e640f8c1f1e1622b4910933f0b2e0a1c5dc423f80c600ec05389df22b6207c60f82ab054a3c2c78882792441052600f803b001a029c40f8f0b1e220be411f406b809601aa05dc01f017631fc707814907a200ec26080a71fba207c4568121259a14748668e3d0d9a171476d414987a20af4a3a81218c52048205dc01f18fe05248ab80970982549476f86cd1dc2179c05d8d75074e22b417d92cd0a8214748668ed8874f207c95443619d360cbe3648e9c8293455c18f8b21057a052217dc46105f5007e00f8dfc85333f6473441578192111a00fc0ef003e0a640ab8b8505ab4c944118817103e22b4989880b0e1a1b5c1b090b082af007c14c916102ae0b544688d8c85ab007c260935105324aa436c8fdf0b7a2084460881f115a45840ab86d105aa504c5dc8b5717762ed410091190f4e18f48ef85b885ab45845d94299803e1b440ab829909821b5c26a8fdf26a2202c36c832f0c1a0b546c685cd1bd10b56992881f115a3c1c2608fdf058e0b546f8429989824aa47ef86d9293a202c40f88ad1e0e0a648088d8c853318349a884c11fbe135416382d50532462c65842d58cfe13047ef85bd074e019c84880bf1e8e3fe416a873b089e54721d3c4c11fbe0df62de84c1195219643d38f8b15de316431e84850902000c28e92fb03ba16e2163ccaf2316096e76a85bf1db5055ea4e800d003e096c233401f801a0b1c60a82c7003e39bc1638dd3074e055c1be82c700760f8c1d88d8c87c71304a6f84d71182208493b8e688763086c73483b101ba132c5d243b184360f8c5d284cb012e130423090e72abe207c73585bd115a307c9c094710762323a1f1c4c10b7e557c67743b18d46147404f820110723fc448d4157858e374c1d3837d058e0ec46c686c91cda49ac01d80a71046205c0ab8ba487630b1c364837d1cda18a436681211ce10e9e1be82c723221b24736437d858e395217dc839115a428a163c6d1003e38ea090ca491c35033e9ad869e80871c9c28a401f9bfa010c00f80cf1c1d039e04f8477058e11e2067c0cf22c204845cb40cf801a033c03480e6858f18b430e8ab0819f033c8c880e78dae37b2067c4c1170a37a4018927b1b1a406c7ee881f0db216fc4568df11bd6516c9c0401f803e31fa021c01f001a308c0068c15001a0bec0218069001a1b5c617404388fe010c17d80e70762033c163800d06f90b1e1d3809f2232416c36b8647097215342a582c70cd2433c3bd869e874f003461640cf801a033c1bec6d91865039e02584a729e1033e00686d7019e039a17dc00d1795))) (q (q (ReplayFast.packedGroup 6 0x3400e8631013603bc203803100be015c04b84c108c219fc34f80cd0ebe406c8ad8827103e208c1518327112222b440b9381010218f433585df0506095c40281450342037c1e741459a221c4468c4141801a0c7c1738107801a007404d805709aa05840838cac81c3015c68e810718a1026e0778407016a026c20380ef0aae003407086d70532538c16c86c906c10386077800d01c2069c0a082d91c0d05060a0800d01de03840d38e5105ce39b20a0c09b2966003407780e1034e026c36882e71d19038604d8407098203bc93d8d8d0aae017c00e800d218e0a6440f882306c61b4436c88ad102e135c9669381202616f428e863d054618c43358caf1dbe3b8c12d8737031605e204dc40701de02d426080ef080e026c36b8299034e06440d1801d24f6363400680e1028205141c08c76828b003404d840701de1b5c14c8191034e130493d8d8d0346038416c8141803a1b5c0068e510c3e0e1c6a140e199ae311425e8cba8137101c077809b016b02d480d409b880e03bc006809b063e0b7414c81a701770b64745409b813603743508407098203bc93d8d8d003a003430f80bb0322069c0668e8b01c20d8c36c9413051a35d2070c3871ab9033600682e71c0d02ee20384c101de49ec018805f218e0a6440f882306c622b440b9413259a4e04809808105160ab40a2409b880e1304077927b1b1a017c00e800d0c62026c0d190e706fe557c40f8823104a172c78388ad102e3cec9c090130c7a0a8c33580bb195a3b8488c8ed88177101c077800d003a18c4260927b1b1a155c899867f09ee057438c82e70d3e02ec1be878e81370334070800d080e1304077927b1b1a155c0c881a701360b9c67c409b99e6330c1b186d90135038620384c101de49ec6c690c70532207c1b186d9115a504c9c0863d1896096468940cd880e1304077927b1b1a155c006831f05ba0a640de81a303223c540fb8cc2817719fc2ca917b0d3d02d6077805f001a099440f882310423c2c40b8f1120260c8c05a401d9c1e03bc207801d019a03bc0068265098202ec18f80e103d2205445792932162509c96693811b1a0e0c1458091023e0abc0a481f88177050400e80ef09ca03bc00682650982205445792932162509c9669381023e0e0c14582d51ca202ec15792cf03f3203443741e989ca03ba0a0c14101de03342349048828303bc06684692939007610e80ef26a20504a4e801d109203ba0a0c00d05ba033400e814103d20ec45d341e981de119c3c0801d0da21d120a0c0cd003a2e3407784670f02007400686d922be2d82066c0cd02823a5c9a880ee828303340a081f902fe07a407741f981de431c14c81f912cd05061fe80cd003a2eb407783d517e103360a08e970282326407780cd063e080414c84c124f636340a082c7032205fc26b94130b7a0b24222926704a207dc6b542c784020d8c077429981de00c402f8097001a099426090c7103e208c41088ad102e2304966938120260204a09828b0706047c157886711f63da429086eb0a720bec321420182820c140664141819a03bc82482c701990386077800d04ca02ec8d840cd819a3a5c06680ef02820a6426a80e1019a3a5c07783d10982431c41088c109ae16f402f8823102e404c151881f115a4e0431e80cd012e49eca0985cb1b1a10441008ea7193a3a8488c8ea48823130445692cd0a3a1b4417d8c8b1cb214d48024201803a003426a847f281905e610085b502f216e21e8c0cd043b00745d640cd81de103c10e80ef001a099406682d581de003413282d4843b08740a080ef003a42f45d9421da93e03bc8d8801d001a099410e83d11765087610e8407803a2e5a1fec01d17310f5607784c1262615847ef4141828200321e8c2d50175087607791b1103e20844608823114a205c991942d012e28520a0c4d505ce52fa00ec00d043a00740778141043a0544707435d8bda289a14cc1a71cf908766fe86d70283050471c41bd98a2068c6594141801a0b741e8800d028208748d181bd076237e210ed191028206f410e800d05ce03bc368835d1ca1087610e800d059a03bc5f886d1053236348498c8e8283003416e8141037a0f541e8800d226618dc1fac6cd24be44f473843d5828206f41d883d487c745fc25a43b181de119c36886cd0865050600682dd076203bc67081a3028206f21d8c00d05ba46440de83b107ab37e41e8c6d103790ec6077942d0da2541a0dec1bd1c720b1e16e800c837b06f416343879d2a43aca2c43619c16069c721435d834e39a21acd44b1e8d0b1e7078e39058e03bc9a880ef08ce1e1c3bc800d06b2380c30f8aeb191d0d6607784670f020d6436c8ee286b303bc23387870f021de4006861f15d604b2163c2c71c1d0b260d381a303223a24a9e8cf4858f03bc9a882c901de13041ac8d8d058e3f7a14cc29901dd0b26006835d1b1a0b2463f435d81de3f6471a435981de3f64721433b8a1a478a181c99f28b23a54a554289814209e62a484b4849b48145f3423f8e2239c2083c09f156502562df8b66803b506c253801d020e02520fac01326890796341859a83171a04a664165860621640fa41038c1a1c5a035c165244100be064818b01e1007e2a1809f248a082c866835d096a14bc3a99260801b03bc00f831f005e0544006806b019b4c9405dc4c1103e208c4568817114a) (ReplayFast.packedGroup 6 0x15ac0bf80d4816b038401282d5175e009400c94f71b1a16542a8855301c20b8c29a867f006a3ea434f875f016a0484154842504b63ae49a186d9118e3aec43b877b065210bc8ac425b884a067c2e6856b11ce23a443b8861065241ec82c41219cc2398c0cf934320ea0fea05ac75f1d0639ec2e6840126fa33dc27b863a804b009400c8121028a15b405a41919ce2064c2064121828a006401280b5004a051400c809d237215442a9867f0c96501c7d481210d3d059649a9175075d04863bd825b22b1009600c8073013a46e41308019013a46e42a885530cfe3eec3258fa906261a7c57783af02ca009404e91b902ca19fc34e877b032103d613d8121028a006405ac09d237219fc05a40d589da02c42aa80d50ef613ac07a40b59f76192c130829b01690a1680485bf150d09ee00c809d2372048403982618c962bbc24a87550b5905be0d292d48243006404e812102de006433f809d2372153c0a2869f04b645643bd951284b719443058261016905be00c809d2372153c33f816502de1a740c8877b1f76192c189909915dd06468ac86510c160054056416f8032027433f81210d3d05960b78920828b0b8c00c412d844209ea095c41d24610486313861b22b246e2034c1450d3d006600c8e2880771d940c7842903ba1bb41e5401981c200646f0801918021a2c01d864b15de19fc7d0830d00d254a47dd80190aae0384350812b062a25fc142864511fa23ac17683b70f122a044c381211ba104aea94812d1b7d008e07082d5175d006616a80e100322ebc011801906c1008e00c803b0aae1a2c16a80e10cfe1a84a9480690c962bbc7d0830d004602d44bf82ed050a19141db8789150223f44c38ba311d6048636c876e804754a40968b908033048412d8121007619fc7dd952900d2192c5778fa1061a006443f84951ede04ac0118c0882570be401a80e10cfe1a8405a897f12aa258c14282910c8a256448282a905562bfc7f28bc88047192c577867f1f420c3400c80231f760be401a81911822130c5e5805d260e3c2c45088bf08de135c30685c50e2230ca090c03b02ca01a409580e1053200d42618fdd0b8e17146c68e9302423ada14cc4c3006a024480d8fdd104616f42e2881705ee32949888e708257038401d8165053219fc75885690022008c70692950c521e1c3bc847d0256497214cc0690cfe024415241658076059414c867f1f7654a43258aef1f420c241868315052225641548df8861b19fc25a84f510321c42184c67f054b2a04176429980d200ea0b2d3a301223eeca9482f902ca406a0c8cfbb0c960c345778437092a1eb477783090a4a3ea4335812b202900ee01d8dc4825b476c048403b9c6a00ec16a8b9680770d8c6078191053200ec7dd864b05f22bbc0968be928c104b665587a7025a323a0b2c81f1e16518464c403b8322303c14c803b0b960244a94864b0e7d00ee14c8191181e1a841bf821b2a520c7c0488c790076131c02e93632676230445f88c310423c2c40b94c301663c7c987811d080a0a940b2437f8532064460780912a5231e46c3911f26750df63e98aaa832306441b1c5bf0986303c01d8fdc83230a6471b80731242192c57785b1092902960c8853d014907c60f981f086c30b545a7432585f20c94758435586aa4c42133c05d04d507ce0f685bf24b507c622f803500ba02642df941324b6230446183bb03e207cc4518817270e11bc98784f905560a941338836866b262c05e4325a8da3ada182c18703be13442e194a305f7217442d884f1e164bf216cc59f05f21e5c91a42d5a5720a62164c5d10b8e3b02163c5cf03be4b62157d0e111ca105a12bc1a304ad0a660708e1c851b0384754425b81c2302a12cc4c3098e328a12bc5c10a6e4b5204ac8c120620252121c6f701b508761ad87270c664d02078c53d03224bda004c4fd067200240784201834a109c3b28fc11126198a0fcc0af012107a62e4884a837b152423c84750026160c9094001888e24ac00091248317180c303866a82f3079c12141618c1a1c420a5d15f00d105160a290e4829307dc18d414589da43aa0a1c3e50cd1050621685cf0465015e314805681cb03949c24107801e40d2077c5c3272d03860068e2881bf15541d284f30059035606a80d30aa9033605080d3005902ee3f49230816b547c36040b189da0c943c7409b82963a6a040c8512229015e9b2894d0d3d00962b687b7040a555400d8174803f30ac61184fd17b9007601b922b08dd00360778407003e1b5c0068265193e007c3648e3b001a00740128c7f013e2ada012c09b1c69007e20380ef016a0074006801f0286041c00f809b003a00348d1802501be003400e91a301361a5a012c00d003a468c899809b0102187c36c90eb004a3b5a00fc00d01de038405880cd003e068405d401f819a050423f840701de02c49278d8d01c2015c04b84c1218e3f6c40f88ad195a3b7c966801f05f6164476c40cd81c20334736414181c2041e04d8ed2816303840668057080e03bc26a8d2519e6314405884ca81c3003400e8631019a015c89980e105ba0fd473740e1801a026c06fc2dd1cd1033602b94b3001a0074318809b22661b4436c8ed514923b8a02bc09b080e0074077800d00ae0204070924f1b1a041c8ab8cac8103003430f809b05ba39a419a8c8e80af0c7c0a081070db2)) (q (ReplayFast.packedGroup 6 0x3e206fc3af0eb20b02021c01700e6027c2ab805501be075c5f2849925ea51dc9a980fb0a521494490820d1dde053c016847705ea18c4021414f9bce181a07dc4d5050a17b458440f9850a0d7206fc07305561264a3b93530c0e3fd4283945f17fe14b200bd54900e607fc1d681fd0896027c2ab80df031207647038a1f143a0da41dc83bd143611ec5178349002e0b74121879281bf552406f8e07034e10ea06fc1fd0aae1354703814f2a9201cc0ff83ad08960d9c9ba80df05860d1c1ce82dd00d21cec3c840df80aa2484039809f01be03e40168607169903e607c80fb00d20bd434e90e481bf287412a8a1f05ea17ac1de8a2f0d361dcc06f84b483470f540d186c92a6638e20d1c6c903460f542388c0f0aae0d8462f8c61195a558c0ed8155234a312a1b0c6c907aa068c6078e391b1a558c2248ce083471b24607847107aa068c71b85570d9a38f422885e11c72126497a800f0922124c29485250c9e0d843ff41a38b7e14dc71c867b2ac613dc9b981a3034e3362238c6c905c238e221bd47700e6027c02882db289a02b43038437124111a670782cf1c750ec626a83131d1d0b3e0068e1d05430b3c24c8b310c9614a429282a10d7e3e843d68eef219e19b2167c499059e0ec2233c0091ae911962a786e0889f14dca9f41fb835607ec9728a6287530ea40a344498b9a04f4799841f21ce208c40b881f1e1600e402e9461278a01fa157c75b0969088e06480410a7a061c15790e12212088c7b244478ece1854911843d115212c4a44443da5ba488a21dc19317d910de07d802c886720d4826443189863b6a203c4c3080d10be27e8a608833451c6704111a31a2c7c088441789fa3382208c45f259614f4414827a881f52fc00486bb1c5110360068eae880f131c65a44058bce0bda054d18101510ff69b3881f26190fee0bc80b2830b13442a0818505f6524a1fbd2df11ca44ea133c4d104cd0fd62e38dae874b0e9471c42678062099a12fc70b04bd0f560068e1c87a304f466e43cf801a30921e2c00d19b90eee2e38bf687630a847a143a58dae38a21c3d1ed0a610ad609e82b4870714dc0ce85c326e50e060cb8abc86ff0a640e3437d8362034c94c4363853253a433d4361aac64ddc33d406d893601b49fe4355a8fe3fe2192c4d323dd0c8e0c38417108a450a0f4c1e7282246d40f4431d953a1ecc3aa84b486270c4c7144315801a3832189c6cd061b002471d423f847e3a22184c471203503863b280e0860b134c78586a50fa90b568bf916685971a0432940fda91e2c9c07e42c181620eb405084b484b7096c55787c715550ade29e830482970fdc0a541eb835607aa155c0a106390a960208c20853b014c160429b8e02159214cc4990a8d0a362288ae480db11cc036427b81321462104c0a1041104868b2812081fb0c8c52e40e1834e449a004c0e100123872021c1f501fa010a07cc0f903b1009613d81f5004909ee0fa9308804b05d40c44009801209ec3258aef0e9619fc7d0862b0c46009421b87a7215e19ac8b28715237a268c37d40258cfe192c7d08aef0c563eec311923101761d243f586bd004a0b2c8578527162109ee33f80090c561a7a05ac593016909e67af8d9e84c3096412dc7df0f9a2ae212cc37d155908fe6a78e3f19ca05a470940d581aa1f843e78ab8847b35e474f8d1902d23b5a0c8caf915e62bdc1de8af482c3295411e8a52828b107413f412180d2381a07ac0d322b205ea06aca950f8e2a6205ac29d062a1b0a034d229056e0ef41e28a64804b200c3d0913e8047107420c86c280332184801400980120a3400c809d0cfe03d43258aef1f420c32004c0e10046370416a802301c22ebc00480190046038405a83f705c602742b48259004a18a43888e5f1c4203540344025806a02742b482591c42009415480d5192e01a40b0826c81ab0aa401a932d03da351a012cd55191a394c0f693391f7a009205ac009003219fc04e82788047006404e80090ad246e42a280230abe1c42012d25b08de1714306823e8013006417580e1001200946e040b18eb60eba04ac4fd1995002600c82eb0011015e09e805d236d008e33f864b280d00260128023004a038470f801900ae0b8c33f809d096a152c29a83e50ada002401280e11f521a7c2fa877b1c0a025405886d91c4d02c60c88d54812b3234034c6d91949015e004802501c2051470f801901c219fc02b8629252a4d943af84f71c420254a09405781c231ec710835503e2394a004c0e1004a0b545c98019001201a42ca809d0cfe18842878056801303840128e1f01620aa40708019004a01a470280350b2a152c04e83e50a6a19fc7d4869f0ebe17d43bd80b51b1a3d54934800f00b602b4706817f2a6e205440b9031107a218c46180092812342a05ac2a90b1e067c21285cd0ad6239c43b83290db20c92058c0e1003200941718e5e80d302c400c80b50b2a18242ca809d0cfe015c3148068816b02c400c85950cfe460c02b40b181c2009416a8b9301c2009470f867f01c20064012859505c602d416a8dfb055203541d98535013a04846c68f551c9202c434f860d04da3832058c0b10ef6113c1ad84ab14d1048670685cd033e0aa4136860d0d3e1d7c2b58f3b118a4d0c71040d58a6a02747418e7b1d12358413685bf28261834a7c88c10d3e33dc818875f009a) (q (ReplayFast.packedGroup 6 0x6400882df05b6363401b846b038a3d5411581eb08de338470380730c2a007476c40739bd60e6469c401d873235d200bcc7f01ae0b8c008801901ae42ac16f82db001a017426380170a86027401b845f010612fc33980f902aa01cc0448e8b26c6468478782930b7a205440981dd0c1a20f445191bf209e16dc23680df0d6e13dca418585038e13c4596801d00ea4a72039c00d006e01cc12781af1bc23f9432586d305f24a9c6f840f9813a0f942a180370396162c2de85d926c6141409b94c72792044a041cedf1b26093c6f74073898e01cc4508f0b1f6a0774369902d1b6501ce79b8d82803b3634684835f1add005e17182df038a4adc2ed84f7270e228c00e83a7038a3f8c95b809d0b32005c205401d806e131c862401980e60b8c71c807301f20044a9282db02624e8c26a91571b1a1004138810d206a01bc02d800f00363c540ee80bf061e1a2c00682df003a08148e38eef0666107c9428389269e4e441ca85f100320964685401d801a00dc22f8213058a107401183330d8a19cc151865f010600744b588150c2a4bcc6f14131a7461032086d03500de003c00d8f1503ba4e8c0069245041a36340868401017e0c3c1b88eef06664a141c483f9083e09c46c6800d269e337400cc10f022a05fc27b8019046504369d18e1e81f331fc71a84d501f20024039801103e207cc086813105b6135400481731b8904c60fd84d50012119c68a81c102d204c20f9c05d09aa00240268f55047a07cc49193fb297a08fc6bf41f3809a01746db81f3282634c411fc8c106fa230a11ec25309aa002423389231b5d07c60088e3501f201cc0f8823d05b60a6466792031b0508f6008807305b608f46e2803708d6185479b8fe104560b7c0d5823e847b07ec6e2805d098e11ac79b88a10da63c2c16f8fb5260e077417c829f047a3a3a0f8cf5503e20174142933b24b623044618a290e0907c612981f08533093c6c64253898e00dc93f81dd26ae3ed409b882d246e1952127c4c70c2a3cdc14988a1114a3c2c46190508457131c01b88a51146230c2f290c481f301cc07c8caf05c61b24656410d9b5e100468a40f9802201cc71a80f90456043445288c327f63632115c01100e638d407c93ad03e3352c4918d8c82e707c472340f981f21b8a086d13b19c103e636480f905b637ba07cc6c9098e185479b82931142229409b86d31e16230c7da84d703ba16f412984511c9d039e086851280e713540088073181e0024824407381ae00ac0088c0f1c6a039c71d84c524f636340068e1d098a13549ba83131fbe16f42df80731c95039e71a8edf098a49ec6d7800d1d664dd4aa480e7118220849b78d7481cf504c76c40d780220244607402ba712004200bc09d097e1a140e292b70bb63f8c90485990a4a0dda008cdfd172e005c008802b04560c5407c840d001a3284028809d206a3c5400d90fd01ce15e49b2865701ad03e6127840d1eba363416f800d02aa05cc0dc82db01f20f1409e8de107023a02127cf4b0819090e1ad87250cd508ae01582a11c1d071e6378d8519aa47cc69f41bd9b0606be09e8cce805700ac1ea40f986b614241ff402b802200ac07c8e0e834704f4670402b802200ac0d1800d05c6388a0d1c00d0d923ad20b9c3c5001a47cc6b6402b8022005c7078173276200ac0d182db1f8a0144171901d011206bc8d08815107a131c78781dd05be3a2c0de81b90f2a03146738fa31b9506f6263935f1e1d06be01a803319a9068e028901d077d05ce381805105be407424c9027086a3f141ad815502e61b2416f8e07034637bc68b81b9027a0e020d1cd771a2e47cc65740119c1e0b3c00841a18bce01ce228807326ea07f40ff873b0ead00460088e0e826311147454011802e004420683cf0262003475a800d0062131436682ab1d6d053e26a83131d6d04c60068eb5001a43da00acc2d28d22fb2008c011002e38d4a92801481670dbca564015813e126414c836328ee4d4c8b68649002a027c14c916d093251dc324864f26a60d8c294868909da0cbc2ec8f4d0ffd005634486f7181900461ea8017002a549471a85431c724bd433d801129d100561ea8017002a31fc6078e351c6e02cc364805d1f8a345c5998db081671b2405986d306fe3b8a059c4070da63b8c22885e70062381c1fe901b1aee06bc1274015802a02cc170832f05c230bc7e28299038e04c40448d1504563e1c6d740b385c23b4a00ace35080e00540d18e8b1bce3f1447a85bd0262068440f8f0b195a01740de814f0166114494681af28760774284878d0ea2519a0dec1a1026216f4018824f035e053a0d0d0c72552068466a41a385ba1264ab1867b0c52068c2848503037a1de43c0835b1ec20ec4121833114d10aae1558fdc802b0054617424f9046205c40f8f0b00ba093c8d042ab8b7a18a489e925f23ad090e869866c83b338fca088d8e802b4bd433d86290346005428485030ef20b520d1cad90cf506261dd8c2c829f35d46568d151e0a3b62098c3f51db103ee20980de802f37f45cb8e0f08d20f540d1801701f3126421b40179c1e11a40d183d508e2005a021c759055d005e36480170aae010c07c892103ba03ec6178daf1a2a085c6ba40fb89324d4c09894770c9e19ec07d84e905a2478429640fb893219ec3148b490ce103e600b855715e2076c26a8921040e) (ReplayFast.packedGroup 6 0x2d61c280b4865f453c7bc923486474254004431b8e3e2c7a162cfcb2469056633f865b0cc22bbc7d087490d3d04ae918812b06da0d940ac824a808b01148cd82c5048a4b6a18ad4db076612d2189c4cd08c2026441c867307410c36379910482331e9c2ee811885ef192c24e848f0d7e4c2c89c42c98f02178c2c482c924c50b6600487110f02178ca8a84730b190b4e33f809d05a612d216ac67f013a12d48cd82d38aea07a2167d037001109f613e84b4859316242c6931b09d6145a14ac549014212d419d8294816f134478588b905b202da0b8c0a127ae05c2162c49f223503ae2ee80ea826b116409a8afb0f4e177486885b90b6e13bc24590f885870c7c17941d783ae2f9450f429f83be061c84488e10281044614f8110858328cc1938a3a85673eb49ef817c855f175c2a19069275d0aaeaa98516822302842a481b501a640947b9920109760eaca1e85050222044ca6585e307b10a7e2eb80a1053d0a9604d8a0a8233046486b84b9116610cc2db40f3813a046c02880ad05be075401580f30543128ca26429f87ca04462a480a10a0a53f2079d51123f502c60d88f4b05d6466c14f80d3036201340798111269650f4058429f85d6119214cc05527fd05de27b909a816306c406981770162514a149d54121f50a368bc835b0e4e4d92091c0a102460332143c635105a49520b9d433095205ca142c4a9286909c630a83a3244503ce0d880f2825b0474096425989a20fea129c53d064506e621381b884a30acc0a7424f8972501a11fc36728fd08f62a8937883e3223400441e989be00220e3c4dd001100960bf80248077067c01d40f3814203ca0dcc1a50cc505e627e82a4825f13b43c54123824601e2042c1a904a100d60ee902502f100460088c0f043608640b4808503721524097816902ae37146fe8b97034600d20e0c4250651055e0e081c6810b08640b480851b8a058c0ab82eb032f1b2c71c415782c6046c420815682c7046c6fe408582d2058c04281cf05be33840f48197172d07a65d28d570192060441d89ad09ee426c7354197827a00d20abc2fd0d422ea40f88b72810b086c0aa94451c0e4214382821113fe055c5b480851a2607a485b8d1882af04f40cb8b73175e055c5da41639a72333c5c281df064a04f4064883b030220b441889ad09ee20f4427885f1bd60de40b1822f21360ee4a5a4219a87e05a2097c12f23b248042eb8b1307ba423a0f8c42503d70c640f54035806a017415491688383128c0e041eb876e086c0ef8a3515f629720e3c2df0236362a0e0c1c109c107162eb8b12802338d40088d8c838351342bf90fc82e7046c02282d30bfe4f72008c011181e425c7aa81c102e6071417182e9038e02420e2c23d297e3d740f581f10bce07120f8c1f10d8e088a0e2c1c508a2318c128952104323d5a11ec1c51eba1a8495b8fe30e3e145c37b86f90479071e42081c6847b027434484be801b003436f4231801a3a12115c00d0db5088e0068ec883ff003468641fd801a35220f9c00d1c5907c60068e3283cb003471841cb801a3aa20e3c00d1b8507060068ca6802300442549052834336340c4d09702d105ce0068b9482d30034714414f801a3b12048c00d1cc901ce0068da880db00346134011801a309c8218da8801b13542078011057a31fc03686b900e602bc048800c80e71b440a78dfc80db01cc036414f9e8201b60368e38826307b4896410d89fa069422340f989fa088a036c06d2a4900360068e0e80db004495c83d4801b003470e806d002100ae2a784b480232e5c008802b2935020e05e800f0a5500ae0158b9680eb2f7427e8c2a80e71354186402b8022135400486b480330ea418d4017813a079410394e11f9e479c0604015a4160cd2008cdfd002a0b8c0088019002e00540158f4b05be020c03980f91b1a003416480751d163b0c75e8d09032e10a4830934281f338e480e800f206a0a1a039c4d50022006400b801500563d2c23580730022006400b8015010640740e285e7001e318c81a81ff08a21d5c1cd9130810700ac7a5846b09aa407c039cd8d001a01ca03ac00d202d01ce255815507a22822015c2e3274642ac71d4015802e0064008803709aa00ac004807300ea003400a889501060b2426b88c11042228c23684f7079e46c49aa8ffd03360b8467b88b71ac1020e26a8009112a00340418c24802b01d4039801501f21354189810d09ca2302086d3431db903e604184c509aa0024218401580e601d426a8313186613540048c3d043600dc22f87810312135c46088bf1192228c430846d08de13dc306913d0ce64da40bf892103ba08c409e8bdd2832005203ac07309aa002403a8d8d112a03e40068405029d03e626a8d8d0626304c3c0828d0e7644c206bc30b257501d6039807509aa002418980d7021a36cc01b81fd05a24c4c9928fdf09ee208c2de88a522de03e2086c4c509863ba207cc09f28e61a6c8a984b50c9215ec432866a81af135400481a1010613142618db881070bdc2de8fde80eb13540048313182606845fb4073981e135400489991e6238ea015c02b1c71005e63f80d705c6005a00ecd311b5a0e646cd4017802e035c00c8011003a0b6c7a5805d297a00dc039813d273a47cc9b188150b7a228c23684f7251635fc1278d3c80e70174a5e8d21049e334a00ec01701ae))))) (q (q (q (ReplayFast.packedGroup 6 0x54c0ef80ef10a603140208b9681df2ecc9138de8819f05a40b180088163013404e81b101a6153c104802b08ca466c0bd868507ae043ca8582630245004e6078179019e36340b28009015e004c74d8e991d2e02c417581e70b86359c0c28e7c80270594004818f275a004c7408eb11d5e0adc6b640139c6e02bc38292211062217c0b4818f013a38e433f84b50a6a50fc00980ef1c69004e910882d206220d426680991d0e358c5d485c302da004c0c38fe7245e15ac28f85f8831f0bac71c40cf819e37f20bcc0cf181e37f471b8d8d02ca00240f394dd1c6a05de8f58e0682cb3d2c004415396e6489c69c40e58a3e0a9c22a40cf82d2002408d8c0e80d7117c03540c9a1163a3a05ac19b232501de33f895080eb06740f380a880db4ba46c6406b9f0622e47858a7b0ce60cc2022c1df099a046417d818f1ce1010602e8bf52441004e22f90ec8013383c036800900264254020806b008a01b4009856d197e00dc004867f198e4f3416781df26aa01dc68c910f104a34442e784ad10be03840a08cf905c233ba035c04500da004c2b68cbf0cfe00245ee809d08c6425425a8d11198e14d41718cef00d60bdc683406b830e077c266811905f6050468c404580da004c020805d008a0c8c2b693c3001219fc03b9147229a36aa022c06d0026002484a806d0082004c004867f00d601d404e84b50a6a011417b81531d5d01160228231160501ae2b6867f08c62fb48f98bf68027004c670401d8bf24622009c04100da004c03581651e0a451c33f80091ae2028425a801d05ee3aba035c0410026017403680090cfe0a249e191b1103e3c2c7839097015e1c1412c84af1ae5007633f83a1008a207c45080e52361004e0368009015e007484b8013185a30ac29b8231184a5114004401d8082017403680090cfe0074035809d096a14d405a83491b5502d605a92071da102d601b83ee80d701ac5fb401d815e01b4004867f05121c14108807b02aa02d406482d305d60b2422c801d027a1a6456040c9a31e2fda05ac67f05120b8470382e3185a0e645f640458cfe083a020cce1008201b402280b52a7601b4004867f2866451c4a88eae816b425c0044045808201b405780450027004c0e34045801250fc5a7404180da002433f80410ada01149e18077016a3d7ca1640b78b7a53e205ac56d1ffa207c41188251e0e20fc79d80b5176605e45b940b5816a451c00494331d5d02d67fe86fd103d01de0518a81285a07440bb404580da01042b6804500ea070c5be8bb316e6077c42640758ada30ac1678bed18660b1c5fb404580da4214004404180da0024020807500ee011405a8f5f1b5a36ac6d285372a064b6a05ac009008a028c33f8ffd032a207c4128f3b016a3b4475884fd23324b6c30685bd019d02d645c8f0b001219fc064833125b63aba03bc67f16fa2ed45d981e70b86066429b80b700ed01160228c2d016a2fda022c0451c3902d66158c25093e02d203ac04100da19fc1448075046a2df45da956116e508d66c6806d0cfe0a2495c81e39d6255846b64075972e01b416a92b918490106036804100ea078c8a38daa83c7018c5998165a28e3b4203ac06300ea2df45da8165176501d66c680630cfe01ac04e82e305d6466c25a81e902fe14d42de92d51da239a45e98e8680d730b403a91ff1855010603184cd008219fc05782890e0a01ac9e191a880d702bc33f82890e0a4884416884f03c6027416a84b516fa2dcc29a806a83c730b41268bf681933c2c2de867f03ce48fc05b82f90a6a48d425a80a11f2e265203bc4fd1142237c87083e70add01b67078e3919c201b48a380c880e74124734406d80da05a484a816903c601b42c78347015e08d403981530c96245424e8b4b271a123c00d80770b7a168436282b31a96094c6c64153a4063692039c0370d4201cc89d88a111563c2c189881d0a7a054a11ac169068e01b40f182351c3a12749bf90d11cd20a1636a8ed6846b163c35080731b19078e0368347019205a484a81e305b6480c6c182df021a381a0f1c4fd0aae01ec289828517ed063629e818d0ec210f20a9d2211e22468428d930e819301b41a38169212a42142c786a1288a36ac7578073899a00dc09e939d1e1e205440981e311463c2c456846f08da3c4499f93810c1e054a036cce100da451c03980c91da101b6039806d01920d741ad8e6b207e08d21adc347019201cc1ad8ed086bb3b4461682db05be37ac0868e8886b713f403d85131b5a0a160aa8562841f0e84107407380da03241a380371c6a13f429b8073207e137c2de828526f901ce1a380c900e638d21a4c2f71b4a08c6189870881230fdc703407380ae3632036c1ff00da01cc03294be80db07fc0f983a5019202440a783f704620b7c036407383e60d1c01b80728193032467042358daa3b72064c169068e032471b4181827a079ca0891b5046901ce1f780728193425c01b83ef1b1901ae064818103be01aa1a3c219172d0cc626881e70b8614dc52d923e858b2ccc71b42858ec238f213ec5bd09bd093e2128767079503e630a80f882cb13f48ff412ba86605a2022c04526f502d690a90fe80470534142401380120bac84b903f212a3d5404e867f09da34ac0b2827d21b606ac54482e3002602d40ba812b00460b120e3c0090cfe027425a9095207e093c0e386570d3d) (ReplayFast.packedGroup 6 0x134c143827b0006215485a4039a166113c46f4035a3f24b7a005c00b10a500ae0b4803919c2012c6a5802b043200d484a83470062017403984d30a9e034c6c6819d24f246a4413882503ba224442f8939256a1774703803b1c79012e0158219006a42540af8347006201cc04394c2805738d410c8b97043200d401580390062012c416882119c252dc14a8e072952352a025c219006a00ac039803919c20a5484a8084805701540258e6d0056412474d402b809600ac111803916823452030c4ed2871012e0b4804b00e619d40158219006a018481e850b0c1a475484d875f02fe4f8a030c05500f237f202ace3900e6134c17e8357063e02a2015c1690056086484a8034805701cc10c802b009602846c6805517662fac734405580e6086402a8bb7052639b202ac07300ea01cc33a819d09a6086401a80390132117c01e92e9104e207c41188911e1620e440b80610a6a02a402e910f21f63bb49c781dd016a0bfc97692b5073e381c031876700a902a603982190d962e92050c02b00f34124707405587960f34211812d1eee01fc4338269064100ae01c8ce10056501405182f080570d1c0158055092e11e403c93bf006201cc0558087903e3c2c042cd4b064a363203cc219006a00c403984d30d42034c2a793590c021a2404387590cba05f40bf81dd164900ae03986a100aa222c30e8219006a41c425184d90b7a11dc27b8085014200ac043854f00621974344817f0ea602ac7868078810f3a543444085806201cc9df93b30156207c4128f0b1e760214192926f1b5502163638d7880f3086401a80a10056153c069805500e6134c35080af1f6a3bb40ee82f925da298c2dd85b727ae05c409985dd00f20d9c1b580871839018e78181108043008406c915907c5013625c865c806b2e5c03986a1006a012c0268063010a2d040f9408589a600c402e80392036277c40f88231e16205c8d68f75261d018e02e8e992036207c78580b1228a07748128d66809b00d4707804d00e6012c71c803100ba1a8404c8add2036207c78580b103ba38dc8a291ad00c602146b881d91d5e252487940858cea026436394031d6e072c72f8d6d1b4a17a4228808480c7406c40f8f0b00ba38dc8d681691b1a125c067404d80e600d40258e0f0532558c93581f30396053c269809920360d5c40f88ad28061ac49cf403580e6134c0268dfd1c6e018c01a80731c6a14dc22f805d05c2381c0d391b1060a207a031c06300ca38e2031c0351c6e36341338e34806b00d471b404d85fa0d5a01ac30903ba07b40f3804d006a409484b81fc809b00e40ff9097198d012e670803980722e5c9b6804a807304ac01c804b8152363201cc16901520374026803901de03ac02d8063094a3ac45d781e7009641dc51e40ef80ba03ae1628039a6da05a4026803929ca2e5a01cce3501d6163c0398e1d007249dc40f8f0b1e220c0417f88ad09a6018c04c846100c220a49ae92ef0d6218fc45e85390a76148446a88dd11da03bc44440eb80e600e408c812324ee207c75888b91e16134c07541239d5e0466039806302322ccc76841198072018c269826b1c6d044633a8f26809b013470740ef827e13fc19b80ca809b01340fc8e5f03f201340318b331c0205a4853804d228e07e4734404d809a3ff440f8f0b12663872075c5c30a6e079c22786b3247d02a60548168819f31f43638e3c815302a426e40b5800239b46ab8e551cd2104473740b19f6a4fe42698eda8153128c84b90331c1d01dea1f8b9680eb1b2c72a4073804638ea035c46b01ba144c00080af063210bc71a404d88d6000471d401983ee0c1c50b81a9088a0064125404587b63f3c0e94041913205a2011c16911320002009c1b7233500361708e068013175c5a5400182d251147078e1d00263874011800d0002086c00480dd099a4c9440f8b971e1645247ba89de8047003400081690012241c0118dc48027003403b8e38801b00040048f55181d00060068001002605a470e8d8d0082011474b82b11acd011601e91ab1a95010603581df214e359a006c0010ada38e46c68e1d002605a40008e0f015e0024058854f01a600f4020800d264a011441381dd11224bb4531839f02fe38d41278e06801b00242a7803d0082018c266856d1c0e066c05591a9104e207c0ee88911e1622b49768f1f073e02d403987670796089449d800d25dd010603184cd256a077486f91a88003004c02080011b5e369403b8d9e8003004c02680a9015e1c14910882d10424c9474c8d6703060002026c041002605a400480af0162013403a803d00ee033a03ace9900ea3a5a067c063099a3b641358ed28163028408885490c5d01066c680af00821c14009806b0153078c749406ba44220b44108e0f26aa352a020c0411b1901367498eb100d63aba022c0a92442067441684e51d2d010600481690d1602bc08880131c6a0104749806b1d61010626680631c1e38dc01e826a802736340098c0f00123d2c0268041008a05a470e809d099a38e433f84b50a6a38d46a581df030e0bec0a081191c7901160b48009023639b472f82511aae0bac29e8187008a381a026c04100260024057856d016230ba020cd8d0026303c06780af001205a40588e1d00123d2c08d809d0d1602bc020813501d638f471a829f1a95010602681c905ca466c7078063099a)) (q (ReplayFast.packedGroup 6 0x164131802d01b200847d4873880cb0004037801b09be08fc1b88eef05c2019406f8085207e07dc225817d02ea12e42a88553048a3ea434f8f810f1e1c541ce4085800201bc11f83711dde0b8406f801b09be019409585ef1e9a0ccc05c817d0972154c2a88fa90d3e1d7c0ba817f0a6a16f415e8b971e820214048c031224d0216000806f047e0dc47778e3500cb000404f82e101be006c0959445070e137c11f82890a9249cc075817d0afe02e411e83330abe53b200cc001010a01946d7889929ee006474d8c2f228e3452032c065010a04ac6d688991b3e05445fb811b05be0244663406591320004a7b8c0f00ca383a042c0011b563b4ca7b88991856019474b4017913240dc00b8e350152036c0428d31198e360c6d78db31b3e09e40c64085a06e005c71a80a901b6383c05b80851c7902de68a80b71ae902160428dc501f2338201fca0714a20aa40d74017813e000405480db206e020400b83b703aa0b8c22c8315015a01a4007803e8153013c00080db0152244205bc0b709bd02163b08d31197e359c69c85cf033218545e6403f807e02141a940178002036c00b8081076e0754056800f0d3602f445a80ee826b22045624133940e0c9c500413181520002097cac315a20894565412b825604b6a2f8000825700042a78207003605f4a4580de82470b7c09c409f813e000208ccf19224904465a38f9904fd043637c86f10a2d040e2de84e081f751140b4408381f607dc0d480831c9104061798e49257a02fc05a40fb82924b4c0fb94d681ef1bbca0b404380860ed2079ca8f2776289a057c5e30f0202ba077c09f096903ae33f82ca81bf037c102841301810186030857280ab036c6c640078a86001c03180550a5e0abc1b687b481cf00dca388487216211b4237828b2a95036e84a8168819f1c543c540c99e7e36ca04cd2f1013102d622081bf028e02d42f48254816b11040df8147068606b412a811300563d247a39333232d02c61b7806f06b102be9928fb3104612e445281030d3d02a61038fcf29c203ec06040a1a9ba046c17740578f6a083402b409da76e3cf48c4409ba14a01b204cd2630b29024e29b8f2e810f01ec0aa408586ce0d6203ad20b01720cd41ac816b052e00b2039c41b04fd005600a8f4680d74a943dd805788360302028c35900de084c15d403f8cfe0bac17491f122f21a7a01dc03f055204f49128010807349248954033813e12fa000c00118fd00be37981f506a2036a015c01b001e043a011c4f909f62042009c20712710046019802e800f004c25a4001800e38d403980011bfa00ec0118007005602bc16d80111c750006365805100720994003802b015e004471d80511c7200ec16990fd000101460038e34807300e41bd803a807300ac60080391bda02740038de90ad2015a01cc02b180200e46f6806b00a201d480e82eb1bd6374c02b8d831bb20dd416982d50cfe109466782d905122e1415a81811af101d60038de880d7000402bc007005602bc6f480111bdd00e61718dec806b04bc2769416805f04f40764013931e01742d9400b8d160c7c10d85570f22116434c90a10191001e039800b043600ec0b485570026057c017811b000e47348cd40078026002c00380350aae00ec009815f0016086c01781690236247c68a809b10762eda01ac03b05c600be6fe800b005e109400982fd02be1a8405781ea805f00ec04080130016001c71c4013802637f401782e3007500be00980350016086c01d81690aae00e46f68e6d02360b7c68a802f1c0e0ce402b810102aa27f4501828d01ce0a9202bc6a10016086c01d817302d100e635080350016086c01d81690072374c16f8e070ece05cc01a81690076046c667800b0436155c5c2815500ae06bc6f58a11206e1e4201ccdfd0cea002c01d82df1c0e01ac01c8e3680d7002c0b4803b02361a8410d855701e640dc670810d0d8e3a7a009c19705fa0c7c35080350076155c0578075010a352c18c8b9700264eb47038ce100d60ce4707821d14b1021603a82fd001600ec87d82a9106621dc0e0808185d6381a03ac0351b89018e37b854d00ba22742d9405d8a9a1d4c25a40558df21a243ec403580760ba401d82db004638e471d86cb1bf900be0cf819919f1002e6c6800b007605a47aa803500a21a5415c94050946436c68a8e8b1bda136ca268d75067200fc76c84f7005d00d600580731c7200ec0b48f5505d20bac84a80351a96381c6e28ce11c1e38dc01f833909fa00ba01ac03b05d61a847aa80af03560b8c18c8dfd1c0e338417e81a51431002e03986cb0cea134c01d81691b1a3d5404c800b00aa381c3b38dfd05b6333ca2281a51bc242542308deb0a6e00d42598ddd09ee0a8202ac2df05ca374a005c03b1b1a002c02a8e0705be0ae472a40559b1a002c132867509a600ec0b48f550d16155c04c83b70ece015402e84f70a26057487e828d082a05fc03184b30a7a14dc6b984a309b5018e23089c706725114683405d8cea134c01d81691b1a3d5402e8193054233f4a228e93212a11840988e9880bb0a846b34055847200ea005c67509a600ec7aa809900aa381c3b3810d001609c429b853d01ee07ec6894055812600ea025c6af270100ee0158c0e805f07b4040802e806b14dc22f86750069002e22f88832a35001e01d800709a6002c01dc53d0cea) (ReplayFast.packedGroup 6 0xce0198000800f027c003401380260002031c09f00c5017604f805c830f0e1c0004045808a00020c2c09f0629060e04f831c83033924000417d866a00020a5c14b000105ee00686988287027c0a141798b3a00020bac00d17a905ce04f850482e3003457e416d963a00020b5c09f0ae50596969800082c71654000415daa4e00020adc00d1ce1055ea20800082ab0034a834127824e00020a9d477000105460069494829f082c0004149a15200020a3c439000105168f0800082834d4c000413fa9de000209cc00d2562000209aceab0001048e04f8532824353dc000411b801a4eea08cc09f09d904564908000817f02fc0004111a0fa0002061c0c3000101c60388000821300347354107813e12d207fc00d062d03e6188800081eb003422940f1801a1162077c00d08b5038600682ec81b3003416b406780ce0002060c0c1000102f605e800081af3d1c00040cd840e000205cc195046d02de0068e68816b35e46d98ed7042e30ca058c00d08b21ab40eb40ad8002003414191bd04ba0d62054c001001a02c204cc00100e20a447a34091801a0d9c1b5845a80e7027c000814500e60302041c00d05e501be312813d0706344a025c3d11b4900d6000800d013100a600680830001007e00682f0803337f4006c01f02d20064014800d01b640fc71e8e3704ae0182014c169001a425c71a400d801a363200cc00d00aa00346c6806f05c205a444c90970096024400c8ce319b6106400f4019800200640b4806f212e13740f8844b05a20ccc056903f006a08fc0a380291c6a05a444c801f1c1e02a40d38e068153007c991942d0c1a13dca8b866a8053000400c816900de425c26e81f108960b4419980ad113240fc01a84df003e05fc11d80bd0036003c05480290cd6183434e932302223862054c00102d2226426f85bd057a2e5c00f80310032045427b942d1d2e03c46a24091a2620002025c2dd00dd00360b4804b210a40dc000816900de137c2de82bd172e007c01880191a9638f471a853d01c20032025c169288a007c00c80791a964d5440f88ad1172012a03cc16900c32264707404b800205a403784df0b7a07c400c82bd172e352c71d8e371c3a0184267804b29b101be0b4889900f2007a030c001057a2e5c00f80310306046200fcc0f05c638e40b4889900c2007c01ac0d70001007e0b48061212e01bc06d801909ba02441b4844b1dde007c199811b05b60b7c0568035071e090a01ac09f02d2018484b84df0bd21a2c048801f05be00d474780190f22112c0218068806b027c345806102d2137c2f490970122007c16f87910032036c22580430242044200fc00102d2018426e90970122112c1b484df0bd21a2c03780db23a608fc00c8eef1866007c01a86f30df20c34344811101de45941cd8661163e02d459f401f813e000426f85e9212e036c7a484ed167e044400f9165073619840544035813e000426f85e9212e036c2aa80ef01ee00d434485110222180459f9165073602d600f80a9a68e02d417a409180020d54030406fa2ae0002030cc0f02d201bc08d801900d60184337406ba10a005a030c09f000200641db8315057a046c26e84df02aa0b6c3458b97015211ac030809103aa003c7a39035017a0cac196802d06a6360c2f781af015a01ac33087f3016e04d4567406b800219ac246845d00d61ff2056c0011b22181430480ee80c3027c000868b076e0af408d84df02aa0b6c5cb90b71be21d8c6c180b90b02018408380ac8173000404f8429035e02e456791d304fe1ebc7ac40b980020edc0d7842915ae2b3c3e38b1d08ae0e5456a40a981520b6c0f740a9876e137c16d811b003207542bf82a11bb901be03781688123046c00c812280df046c16f88991b1a383c6708001057a09bc5cb402d86d24742010c031007100660b480211c72024485b802100320004048806f005a08fc054830f1e9a4002054c8991c1e0544607800104360244095806f005a08fc15e811b05be0b6c0aa80a906e102de0c883c707920f0459a40a9889a0b443094091800204ac048830f018207dc0328001061e01bc11f802d06e20fe4060802102ae137426f82f52802195c43e4091805a04ac3dc80211132024405b8001025601bc01682bd09be1efc05485ef25a607dc122801b018205d4000823f229e38945a340a980020af403784df0f7e04ac016945d02aa3fcc0ad8f7306660e6c8a78110812302e444c802d02561ee40108091003202a410d85a90bde033476c84a11dbd024600080b901222264016812b0f72008415e8b9728ba055ca2280cd1db236bc76f8c2f1d661e649278a131a2a06d4518819b044e3a2c21f8a98819b1b1c61881511d3902e644c812b004202de76e8e9f1dc23b8c22f84cf0cea02dc0ab8151186502de000812b00420af45cb801901523b5c619853724f2025c8b940a9800253dc0324091800200b4037823f06e101be000806f040602f2042c5c11b5901962f784de809b1a6c0344021804200b6000830b040a0302010c001288a226416e8065017a080c969812b09be16f40f8823f057a2e5c1b88eef05c2037c17180210bde3d3439d8e07005a062c066804d073a03fc32e85350aa601ac04287fc809b0d2c084865d009a03d429a861b0d3e02163af8c0f1c6a069c048402d82aa184a010c09f05120a54340868301d6))) (q (q (ReplayFast.packedGroup 6 0x1461a3801902d206242ab804700a20edc0388a0d0bae01cc509807d140e10b4215808f14221d0404591650e62283a045c04702d201c450685d700e6284c0478a110e820d1c00c818900a201f4503842b085a0edc4fe85571406097c0748a0b0ae2022c083408f811e0d1c00c818902d2011c0288071141a175c0398a1300fa281c21683b713fa0fb4790857d1406283c50580e91509023e4fe8347031205a4023805100e228342eb8073142601f4503821f13fe006421583b7005a057c04783dd07da15f45028a031416438c43c833e811f05a40388a0d0bae27f41a38189008e01440398a1300fa281c10f89ff005a0a2444c942301160f5c1a183450555022e023816900e228342eb8073142628443a0834700320624028807d140e10ac210842d076e226400d855714061c2c12f894501ba1a8407b407d876e00640078025072a0f841f48a01141e280c50882a916a901c613e816880a303c40bd8a06808f42dc0b4403f8036013a019c125057d002e00581688053011c045401b803600a41db807c8037018c0a58033007e05a484283470032425c014878905ce062c00d807102da064402840718316016c05487bd210a01cc84b8b47013e4594333808f02a20fcc15f817f039a04cc13a82a9037900fe0b487bd210a01cc84b80290f120d9c0ae809101662d1ca4b9436806701e40b480af1c7900a60b48095043601c401f80ad006602ac01440ad80ee00a401f809504361a2c26e90b700e6034400c86610cb6199c0bd916501c2294454c8a6715222a4c13282a70e1e1a9c8aa403f812a086c26e82e91e9642dc078817b005201dc3338087007d02ae44c85d723aa071419d83df02ae074204ac1690296025484b80190d9e36c204fc4dd0cce03f204ac08d02d2178c84b8db280e305a403884de811b137c0b440298052018e26e8168805305a485b802909be018c038c69b02d5018e0a585d7212e03c404f8b4700c605ec6d9406395262a643538ee2805300a40b4849d02963bdc329807101ad00a63408169031e041a012c16d01dd003e0b681a48017425c000ce35005200040078d150016451c607400f801e00a41748419181d003e03b802900c600940008e3519c209f427e801901b6003c05e816503ba4b646ba8d730a6e080497c807d8102303a007c05b001e006489d915d29f222a4607889102422f840dc8d62804b000410d80db1bda37a46f58ccf0a6e170403e8067004a05bc040407d817a05940ee92d91a7100a60148f550436009403e40299c720006a228e1d011a1a2c014800b181e012480d8823114a00f444c914908de0a8c306800101590236670868b001640cc60740298d16023471a803d01560594033901b10462294071861508da00a404a40e382ca3fbc03340ab8156077405e80671fde02ac0ee80bd0032019c80d881f115a045406d86151a7237ac6f0914909924b3499b80e5270102ae71a803d01c62a94055881f1e0e039c30a8d39222a333a073c0e3154a4c8a071c07d24e23fba03ed00f00f902360058c0e80fb011c073808c804b00640718e3b00aa303c81f8073288a13740c3909709be48d40ac8aef05f218f432f865703024a6c19793251046205c40f88ad1fde4c4c3868373004a2aa455c8a5709c61ccc0bb892500fa047c7b491c90a45009600c93251046205c41388771fde4c4c0c18327021a2a341238241049204fc2208a25004a03820c1d0b106521f3c75b410d80320c9c0bb810d0812100c53b8241147105dea138e1c821b0064154811f06820a6c538813f1529038e81f86cf1c7902861518137281d01ae53580e31415013e0b4800b9c72043403b80190336013c050800500163d2c03582e50daa37c2035c087003203c40bd86d50305002e26f85ef00d6537400582848143006444c86d51d3d013e030819b00ee006481b8e39000a061490380a1009e38da050c0a1199d013e00c9207009e0b940bb8ce103c206c46a5419b821a36320c8c3d3037500fe01f8018830b42dc71a417782ee38da0c1c0c9140d043671c80190daa018e81f8e3c800f00cc2eb889900c6001c3448785032204348ea414d871609dc06c413187260afa056c053033609cc056408f86ce0d9407f4049809204c4807808e80f7019c02380bd01ae023c573808c80b301ec02c40d980f60362046c08d172d023e0478b968117022c5cb4131859a2e5a073c14d172d011e0238b96809301245cb406780ce2e5a000c00102d1034e8a580e6803b067400e40b1843602c2003c5d7000d011602281da813b067404e400d81a6003202ec05d030501ae098806a81bf037c0c240a1814205a20c8c19102d106ae2bb831a83531cf40b4408d80ce0232047c067011d022e033808a834f079444c8e9c834b0e4407740f781ee36f428b419b80a60a0c0ccc34d0105017602e80568247168c2d581230181007693c88251e76207c04b801d2805065e25c916322fd064e386805f09924e0424188390bee14fca6440178262005a0c8c1cd0f0a07120c7c4b91032137c0b5869e82c7058c0c5404380860fca0c6c6850c8104065168a85143503460b6839501e9003600d80d102f90006000800d0201027e8e9800080a30034028800080eb0034000809f00e9005600680150001010e04f804281bf037c000405780ae0002079c00d01e5062e00683590001) (ReplayFast.packedGroup 6 0xb040858074805b016400c40298012014c00b8049076e00e400180dd0436026406c873b06860e5c0308a85140608b41138221005204040168a3680c3005c024809901b20e5c001834300a60edc01c80dd0436283c1168227044200a45168a45005b17740d9802c803f012400194dd003d005e00b80028093000ca6e8049181d01661938a4c80af00641938a52809301240308003069a010ca228e1c808f001c7574043a64a208c45288170062509c8a4846d01423fba01fc053084a381a01ec09d0d22500a01dc0570012001c76b8009007a086c93b88231d6e205c4528037009100e60048e3c806f00c401f846f284e02842364029955629b40048a848007001c014807700062264029821b083e144c04380370bba33840d18c0f032a00e40978abf019a074a01cc00700a601840148037181e01dc670924f0006177444c841f02aa13f42128e871d5e1274021814102a61494294864f1c1100de003805300ee22642898061006e00a4607803b0072029c41188170346509c20b8007288a3aba01cc00700a601bc029821b010e00e400380531da6344405b82810d2606542128ad3157e0fc47434039806e014c974819d0072208c6708109102e20fc0768327244900ee030807700a6011c00c842519c2086c00c806d104620fc40b819d09fa508401d8e8905ce37aa023c0070052014c03b8047084a02da023c00711323444743924f05ce3abc02c849d00860522014c0530032109401440118efe1ca2001c00900a6056c21280470012014c0358edd0146000c03380bd025a077467080070012086c05a40038012015c029815b00ca1084212842b19c200240ad92e9104620fc40b819d007a13f48cc813d007600440658003018e1c3c03f833d054e3c5a035c05700a60194a10800919d5019600480071c89015e00480568003000474f405d80123a7a02bc8991d3d014e6c6800f82d2001c44c800e808f00a46074045800e363a01fc09b216100be1b5836501b100ae22f88ad0062025c927819308d9008693c8823114a008401884f92296007423740298102013a013c0070bdd00960038e108037001c71a401581d619aa004c00702d22264004800f8002383a006c04f0105002600381690f7a00340048045001e006c00a81190f1e1c5406a401582d2003c3de801b00322d1c26e8667002a0c9c3ed8a54801f001c0b487bd00c90026003800d0f7a002400785ef004e00640128a8e804f001c2d48085000e16a46d540258f7a05ec2138d9a801f04ac00387bd003202c402a4009801a003c0048019002a10b402a401582d21ef454b87c100362a62004c007001205a444c87bd07e20fb400a8fcd1e42044c01583671e9206ac0b180ce802b1ef4004800f01aa001c1f683f1029e00543a580570f1602fc3d8871f0e3a0dc400f8113072e009a00bd00f00f5003e004800f000e1ef42f7816911322d0c00b87151f9a459479083f107ba0da4089802b02fa554c288400f8f7a01ca004c00f0f7a00940048072804b003c3de8073000e0444094800702d222642898a1f144605542168278801f001c0b488990a261ef400783f107da00942f7811119c204a499e8a1f1462513c3e58a2c804b001c0b488990f7a00940aa8279085a2d0c50f8a8f1f9a08a45034025800e05a444c851315462a2c3e88a9e801f001c3de800f0bde005e00b8a99152e1f0c5474017802e2aec3ee8aae802f1f143e88aac801f001c0048111025228c450f87c5145d00360b487bd023605b40788025001e05c41f48395072600fc00b800d005e001c3de85ef005200640b0828f055216a46c1400d805e0034984404585d6013a017c00702d2226428987bd0bde473c14781050b5209e40358cc8802f001c3de8169007e00941ca80f107d2046c0888adb005e005c094402f800e1ef408d8169001e03c40128395072600fc088816d02e202440ba889929ba00ac089804717a2043c391802f008a096a023c7bd023605a407883e9004a0e541c9803f29ba05b40b8802b0122014c1308045817a16940b1801e807f01cc00dc05d0246137a00ac05d024607a2004c00701b60112003c347031205a4003817f00f2011c01f81cf039a303c8d88823102e0024a2280508013006436a8019034201e41a3800702fe00fc0e78c0f2362209442f8823102e073402381690312006c0448015284e172475980091db100fe00d8019007e0b0a038c4830cf25322028c0c9284e3ada021c64902a5005668a8daf01723b82003c015068e06240b48127057e0e341b28131010e3d2c00d8051003e267c02980070086426c00681168087143482e8107051215dc0214007868e06240b48127057e0e5c1b28367010e006c07f81390316051c06080071e360a24300830280a300541a38189010e3d2c00d8082802b006c02881a100e23d2c0418051034201c400a8f4b0312006c03e8543035205e40b9407d801a4ee400f407183460d1a00ac01b1e96020c7a5801b003e05a40c49485069a00ac842801480a305a400d80710232014450183ed0e4242dc3c6405193fa05a40c48051076e0f0c50390b701e1014603880510312366c023801907d2281c504807d141e199c099407d868e00640b488990312006c3f08da31b76001410a407180a205a450881c5216e06241a38073142601c4503807d01e101c60c487c51b65)) (q (ReplayFast.packedGroup 5 0x207c04b803d0009004607d8e1c801f0004345800c80070004345800d00061e9c00a8013031a01e4000868b009e303c80d8823114a00140078145005a16dc25c93851016486c0a184f7082e183432d834f0021005632680f90d89003e39d84428007016c0018c0f01f6000480d881f012e001400781a7006a024c019400f8002406c41188a5000a117c79b93131fde13e400780fb0002406c40f8097000a3ad40b38eb0801f002c002800f1b62007476d400f80321b2c00040078006303a002c0fb008e003c000868b009e303c00380010d16013c002924f19c20664021400580020064002801e800f002c00a8055000d0056000868b009e003c0058045001e0004264805f181e406c9279313103e208c405870d115a229430780710055000e000868b009d000671c80010036014c607807901020edc06f82e90436006401c8003011a018c6e282a904da008c306816d01a21fdc07a869f06ce0e4407d80148047006402b82a904da00fc30b86110cce026406c814d005e012c1b9804d00d21ccc08380bb0082249402480590e8e008a001c19f0436009c02e85c3000500e602d8038807700ec0b4400980120142001c00301e501760048edc808301040d5405ba06e05a202cc0031515015e0018a768097000c54a404980062a6201fc00314a1001e0038db4806b0104749403380823a62016c4e102d100a6020805c804b00246d340218012389a00fc0071bd1005e0048df0802717740b4400f80820092000c01b001238f40078d8d02d201e4000800f003201b441188a500260ab415482a70546209442f882908be00c4237938509f2005c24e8e1c802f05a400180090c1a067404b84e1020619c479982330ff21fcc3f6811d167a2cec204855d0bf23ddc45e890f0d5608aa009c003001e00640368823002e209c43b832905f2209442f881700260774061805b2025004e001800f1b4a0674119822f0b7a170c0258eb1014a004c6b6401782d2000c00c806d104e21dc19482f9104a217c09a81dd093a040ca868d8c8003001c004804102d2005c81f8000802f001c004801900be118401880a3012e38e400d8d8d24f2207c41188ad102e229403c914b249e509c069846f08da04dc09d84e30c1a1c3427b802119c23c0446c88d511ee18642fd85f710124e7c062880702be0a746f780351be1000e0b48003007e0062001c009002e0edc01c800301ba00a400f8783006600b454280570e6e0122019c0170052006400180530436107c1a183eb0e9e087c11382c1006604ca024d445007240dc0c3841f09ba014c00c80fd0006086c39d81590cc202a434f82bf032e04cc11382210e9e) (q (ReplayFast.packedGroup 2 0x607d80072036208c002800b0002205c0018008800b000c014400180021a2c0068003069a001401480fb000e000c0058043004900160018007069a03ec01d400380021a2c0278c0f00a601e4001821b0032000480d8823114a205c0188005001e0044913942708de068c0098deb069a00da009c0012036) (ReplayFast.packedGroup 0 0xd1c001802901f6000c0108003000e0064000914b002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31094 : (runProg 6 (evenMask 217) (s31094,get4 s31094 0) p31094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h56 h72 h85 h86 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u116 := (R (R (R (R (R Z7614 u21 21) u44 44) u52 52) u85 85) u108 108)
  have good : Claims4 f s31094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z759,(R (R Z4735 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1565 27),(R (R Z6952 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3572,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z929,(R (R Z4844 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1786 u36 36),(R (R Z7101 u21 21) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2732 101),(R (R Z7698 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z497,Z3789,Z497,Z497⟩,⟨Z1168,Z5136,Z1168,Z1168⟩,⟨(R Z2140 u44 44),Z7252,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z672,(R (R Z4032 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1401 27),(R (R Z6793 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z7390,Z2371,Z2371⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z783,(R (R (R Z4758 u8 8) u36 36) u72 72),Z783,Z783⟩,⟨Z1614,Z6990,Z1614,Z1614⟩,⟨Z2573,(R (R Z7600 u21 21) u85 85),Z2573,Z2573⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3632,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z985,(R (R Z4874 u8 8) u72 72),Z985,Z985⟩,⟨(R u116 Z1854 116),(R (R Z7138 u44 44) u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2806,Z7760,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),Z3849,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1206,Z5180,Z1206,Z1206⟩,⟨(R (R Z2193 u44 44) u59 59),Z7284,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2979 121)⟩,⟨⟨Z688,Z4156,Z688,Z688⟩,⟨Z1450,(R (R Z6817 u21 21) u85 85),Z1450,Z1450⟩,⟨Z2409,Z7447,Z2409,Z2409⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z813,(R (R Z4776 u8 8) u72 72),Z813,Z813⟩,⟨Z1644,Z7035,Z1644,Z1644⟩,⟨Z2613,(R (R Z7620 u21 21) u85 85),Z2613,Z2613⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3690,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u116 Z1025 116),Z4926,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1959 37),Z7182,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7790,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,⟨(R Z1331 u25 25),Z5724,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u37 Z2291 37),Z7318,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z710,Z4448,Z710,Z710⟩,⟨Z1510,Z6872,Z1510,Z1510⟩,⟨Z2438,(R (R Z7492 u21 21) u85 85),Z2438,Z2438⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3475,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u65 Z872 65),(R (R Z4817 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7075 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2687 116),Z7654,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z463,Z3743,Z463,Z463⟩,⟨(R u86 Z1136 86),Z5067,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u56 (R Z2885 u52 52) 56),(R (R Z7831 u44 44) u108 108),(R u56 (R Z2885 u52 52) 56),(R u56 (R Z2885 u52 52) 56)⟩⟩,⟨⟨Z621,(R (R Z4000 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1371 27),Z6747,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2342,Z7344,Z2342,Z2342⟩,Z3172⟩,⟨⟨Z728,Z4614,Z728,Z728⟩,⟨(R u86 Z1537 86),Z6915,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2471,(R (R Z7532 u44 44) u108 108),Z2471,Z2471⟩,(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z766,(R (R (R Z4741 u8 8) u36 36) u72 72),Z766,Z766⟩,⟨(R u27 Z1572 27),(R (R Z6961 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2532 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z187,Z3579,Z187,Z187⟩,⟨(R u27 Z941 27),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,(R (R Z7106 u21 21) u85 85),Z1791,Z1791⟩,⟨(R Z2748 u85 85),(R (R Z7713 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z502,Z3813,Z502,Z502⟩,⟨Z1181,(R Z5150 u36 36),Z1181,Z1181⟩,⟨Z2160,Z7262,Z2160,Z2160⟩,(R u57 Z2952 57)⟩,⟨⟨Z676,(R (R Z4044 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1421 91),Z6803,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2379 u102 102),(R (R Z7414 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,(R (R Z4762 u8 8) u72 72),Z790,Z790⟩,⟨Z1622,Z7010,Z1622,Z1622⟩,⟨(R u116 Z2579 116),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3639,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1001,(R (R Z4882 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u116 Z1863 116),(R (R Z7152 u44 44) u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u56 Z2813 56),(R (R Z7769 u44 44) u108 108),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3860,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5191,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2214,Z7292,Z2214,Z2214⟩,Z2998⟩,⟨⟨Z698,Z4180,Z698,Z698⟩,⟨Z1476,(R (R Z6832 u44 44) u108 108),Z1476,Z1476⟩,⟨Z2415,(R (R Z7461 u44 44) u108 108),Z2415,Z2415⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,(R (R Z4783 u8 8) u72 72),Z822,Z822⟩,⟨Z1648,Z7043,Z1648,Z1648⟩,⟨(R u116 Z2623 116),(R (R Z7625 u21 21) u85 85),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3696,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1029,Z4989,Z1029,Z1029⟩,⟨(R u37 Z1969 37),Z7196,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2862 56),(R (R Z7800 u44 44) u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z593,Z3884,Z593,Z593⟩,⟨Z1348,Z5751,Z1348,Z1348⟩,⟨(R u101 Z2311 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3124 57)⟩,⟨⟨Z714,Z4464,Z714,Z714⟩,⟨Z1519,Z6889,Z1519,Z1519⟩,⟨Z2445,(R (R Z7496 u21 21) u85 85),Z2445,Z2445⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3509,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z898,(R (R (R Z4828 u8 8) u36 36) u72 72),Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7088 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z7667 u44 44) u108 108),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨Z478,Z3749,Z478,Z478⟩,⟨(R u86 Z1140 86),Z5079,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u121 Z2093 121),(R (R Z7225 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),Z7848,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z643,(R (R Z4008 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1381 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),Z7356,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3179⟩,⟨⟨Z735,Z4668,Z735,Z735⟩,⟨(R u86 Z1541 86),Z6920,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2481,(R (R Z7546 u44 44) u108 108),Z2481,Z2481⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z772,(R (R Z4749 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1586 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2551,(R (R Z7591 u21 21) u85 85),Z2551,Z2551⟩⟩,⟨⟨Z191,Z3603,Z191,Z191⟩,⟨(R u91 Z967 91),(R (R Z4853 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u103 103),Z7115,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2758,Z7724,Z2758,Z2758⟩⟩,⟨⟨Z507,Z3828,Z507,Z507⟩,⟨Z1193,Z5162,Z1193,Z1193⟩,⟨(R Z2164 u108 108),(R (R Z7272 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z680,Z4072,Z680,Z680⟩,⟨(R u91 Z1425 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2383,(R (R Z7418 u21 21) u85 85),Z2383,Z2383⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z799 u8 8),(R (R Z4767 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1630,(R (R Z7020 u44 44) u108 108),Z1630,Z1630⟩,⟨(R u116 Z2583 116),(R (R Z7610 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3645,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1012 u52 52),(R (R Z4891 u8 8) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1885 37),(R (R Z7157 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2819,(R (R Z7777 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z557 91),Z3864,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u86 Z1238 86),Z5282,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7300 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z702,Z4220,Z702,Z702⟩,⟨(R Z1496 u89 89),(R (R Z6856 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2427,(R (R Z7472 u44 44) u108 108),Z2427,Z2427⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3445,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z827 u72 72),(R (R Z4788 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1652,Z7050,Z1652,Z1652⟩,⟨Z2632,(R (R Z7636 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z434 65),Z3715,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u116 Z1033 116),Z5022,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1973 37),Z7209,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2869 56),(R (R Z7818 u44 44) u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z605,(R (R Z3978 u8 8) u72 72),Z605,Z605⟩,⟨Z1353,Z6728,Z1353,Z1353⟩,⟨(R u101 Z2320 101),(R (R Z7329 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z718,Z4536,Z718,Z718⟩,⟨Z1527,Z6900,Z1527,Z1527⟩,⟨Z2455,Z7502,Z2455,Z2455⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z909 u22 22),(R (R Z4835 u8 8) u72 72),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1737 u38 38),Z7093,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z7672 u44 44) u108 108),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z484,Z3760,Z484,Z484⟩,⟨(R u86 (R Z1144 u85 85) 86),Z5113,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u121 Z2106 121),Z7232,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z650,(R (R Z4014 u8 8) u72 72),Z650,Z650⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6766 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2356,(R (R Z7377 u44 44) u108 108),Z2356,Z2356⟩,Z3184⟩,⟨⟨Z742,Z4692,Z742,Z742⟩,⟨(R u86 Z1546 86),Z6927,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2485,(R (R Z7551 u44 44) u108 108),Z2485,Z2485⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,(R (R Z4754 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1596 91),Z6977,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2563 u52 52),(R (R Z7596 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z977 91),(R (R Z4858 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1847 116),(R (R Z7130 u44 44) u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u86 Z2786 86),(R (R Z7749 u44 44) u108 108),(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨Z511,Z3835,Z511,Z511⟩,⟨(R Z1197 u85 85),Z5172,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2168,(R (R Z7277 u44 44) u108 108),Z2168,Z2168⟩,(R u121 Z2975 121)⟩,⟨⟨Z684,Z4128,Z684,Z684⟩,⟨(R u91 Z1429 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,Z7434,Z2392,Z2392⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3410,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z806,(R (R Z4772 u8 8) u72 72),Z806,Z806⟩,⟨Z1640,Z7026,Z1640,Z1640⟩,⟨Z2587,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z2587,Z2587⟩⟩,⟨⟨Z343,Z3666,Z343,Z343⟩,⟨Z1018,(R (R Z4902 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1901 101),Z7173,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2845,Z7782,Z2845,Z2845⟩⟩,⟨⟨Z567,Z3874,Z567,Z567⟩,⟨Z1324,(R Z5710 u36 36),Z1324,Z1324⟩,⟨(R u37 Z2281 37),(R (R Z7313 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u116 Z3093 116)⟩,⟨⟨Z706,Z4412,Z706,Z706⟩,⟨Z1501,(R (R Z6867 u44 44) u108 108),Z1501,Z1501⟩,⟨(R Z2433 u103 103),Z7481,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z87,Z3465,Z87,Z87⟩,⟨(R u1 Z833 1),(R (R Z4813 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1656,(R (R Z7061 u44 44) u108 108),Z1656,Z1656⟩,⟨(R u116 Z2677 116),Z7647,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3721,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1132 86),Z5061,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z7216 u21 21) u85 85),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2879 56),(R (R Z7824 u44 44) u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3986 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1357 u89 89),Z6742,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2330,Z7337,Z2330,Z2330⟩,(R u121 Z3149 121)⟩,⟨⟨Z722,(R Z4584 u36 36),Z722,Z722⟩,⟨Z1533,Z6906,Z1533,Z1533⟩,⟨Z2464,(R (R Z7515 u44 44) u108 108),Z2464,Z2464⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨Z139,Z3563,Z139,Z139⟩,⟨(R u86 Z922 86),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1761 u102 102),(R (R Z7097 u21 21) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 Z2708 37),Z7680,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z491,Z3780,Z491,Z491⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z2122,(R (R Z7241 u44 44) u108 108),Z2122,Z2122⟩,(R u121 Z2942 121)⟩,⟨⟨Z668,(R (R Z4022 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1397 27),Z6776,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2362,(R (R Z7382 u44 44) u108 108),Z2362,Z2362⟩,Z3192⟩,⟨⟨Z753,Z4724,Z753,Z753⟩,⟨(R u27 Z1558 27),Z6940,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),(R (R Z7568 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,(R (R Z4738 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1566 27),Z6956,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3574,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z933,(R (R Z4846 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1787 u36 36),(R (R Z7102 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2734 101),Z7699,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z498,Z3791,Z498,Z498⟩,⟨(R Z1170 u21 21),Z5137,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2148,Z7254,Z2148,Z2148⟩,(R u57 Z2949 57)⟩,⟨⟨Z673,(R (R Z4038 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1402 27),Z6794,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,(R (R Z7404 u44 44) u108 108),Z2374,Z2374⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z784,(R (R Z4759 u8 8) u72 72),Z784,Z784⟩,⟨Z1618,(R (R Z6994 u44 44) u108 108),Z1618,Z1618⟩,⟨Z2574,(R (R Z7602 u21 21) u85 85),Z2574,Z2574⟩⟩,⟨⟨Z247,Z3633,Z247,Z247⟩,⟨Z989,(R (R Z4875 u8 8) u72 72),Z989,Z989⟩,⟨(R u116 Z1856 116),Z7140,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u56 Z2807 56),Z7762,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u56 Z1208 56),Z5181,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7286,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2980 121)⟩,⟨⟨Z689,Z4160,Z689,Z689⟩,⟨Z1457,Z6819,Z1457,Z1457⟩,⟨Z2411,Z7452,Z2411,Z2411⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z815,(R (R Z4777 u8 8) u72 72),Z815,Z815⟩,⟨Z1645,Z7039,Z1645,Z1645⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7621 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R Z352 u103 103),Z3691,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1026,Z4928,Z1026,Z1026⟩,⟨(R u37 Z1960 37),Z7185,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7795,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z582,Z3881,Z582,Z582⟩,⟨Z1345,Z5735,Z1345,Z1345⟩,⟨(R u101 Z2304 101),(R (R Z7320 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z711,Z4452,Z711,Z711⟩,⟨Z1512,Z6873,Z1512,Z1512⟩,⟨Z2439,(R (R Z7493 u21 21) u85 85),Z2439,Z2439⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4824 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7076,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2688 116),Z7655,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z471,Z3745,Z471,Z471⟩,⟨(R u86 Z1137 86),Z5071,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u57 Z2067 57),(R (R Z7221 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2915 57),(R (R Z7832 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z639,(R (R Z4002 u8 8) u72 72),Z639,Z639⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6750,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2345,(R (R Z7346 u44 44) u108 108),Z2345,Z2345⟩,Z3173⟩,⟨⟨Z729,Z4616,Z729,Z729⟩,⟨Z1538,Z6916,Z1538,Z1538⟩,⟨Z2475,Z7534,Z2475,Z2475⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z768,(R (R Z4742 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1580 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,(R (R Z7586 u21 21) u85 85),Z2537,Z2537⟩⟩,⟨⟨(R Z188 u72 72),Z3589,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z945 27),(R (R Z4850 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,Z7108,Z1799,Z1799⟩,⟨Z2753,(R (R Z7715 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,⟨Z1182,(R Z5155 u36 36),Z1182,Z1182⟩,⟨Z2161,Z7264,Z2161,Z2161⟩,(R u57 Z2953 57)⟩,⟨⟨Z677,(R (R Z4046 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1422 91),Z6805,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2380 u102 102),(R (R Z7415 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z793,(R (R Z4763 u8 8) u72 72),Z793,Z793⟩,⟨Z1623,(R (R Z7016 u44 44) u108 108),Z1623,Z1623⟩,⟨(R u116 Z2580 116),(R (R Z7606 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3641,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1003,(R (R Z4886 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1866 u108 108),(R (R Z7153 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2814 56),Z7771,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u86 Z1228 86),Z5192,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7294 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3052⟩,⟨⟨Z699,Z4182,Z699,Z699⟩,⟨Z1483,Z6833,Z1483,Z1483⟩,⟨Z2418,(R (R Z7468 u44 44) u108 108),Z2418,Z2418⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z824 u72 72),(R (R Z4785 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,(R (R Z7046 u44 44) u108 108),Z1649,Z1649⟩,⟨(R u116 Z2626 116),(R (R Z7626 u21 21) u85 85),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3707,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u116 Z1030 116),Z5003,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1970 37),(R (R Z7202 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2863 56),(R (R Z7801 u44 44) u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z596,Z3886,Z596,Z596⟩,⟨Z1349,Z5816,Z1349,Z1349⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z715,Z4468,Z715,Z715⟩,⟨(R Z1524 u22 22),(R (R Z6894 u44 44) u108 108),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2449,(R (R Z7498 u21 21) u85 85),Z2449,Z2449⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z904 u22 22),(R (R Z4829 u8 8) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1712,Z7089,Z1712,Z1712⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7668 u44 44) u108 108),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z480,Z3750,Z480,Z480⟩,⟨(R u86 Z1141 86),Z5081,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u121 Z2096 121),(R (R Z7226 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2926 57)⟩,⟨⟨Z645,(R (R (R Z4009 u8 8) u36 36) u72 72),Z645,Z645⟩,⟨(R u91 Z1387 91),Z6759,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z7357,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3180⟩,⟨⟨Z738,Z4672,Z738,Z738⟩,⟨(R u86 Z1543 86),Z6921,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2482 u108 108),(R (R Z7547 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,(R (R Z4750 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1590 91),(R (R Z6970 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,(R (R Z7592 u21 21) u85 85),Z2558,Z2558⟩⟩,⟨⟨(R Z192 u72 72),Z3604,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z970 91),(R (R Z4854 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u103 103),(R (R Z7121 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2764 56),(R (R Z7734 u44 44) u108 108),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z508,Z3829,Z508,Z508⟩,⟨Z1194,Z5164,Z1194,Z1194⟩,⟨(R Z2165 u108 108),(R (R Z7273 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z2972⟩,⟨⟨Z681,Z4088,Z681,Z681⟩,⟨(R u91 Z1426 91),(R (R Z6809 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2386,(R (R Z7421 u21 21) u85 85),Z2386,Z2386⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z801 u8 8),(R (R Z4768 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1631,(R (R Z7021 u44 44) u108 108),Z1631,Z1631⟩,⟨Z2584,(R (R Z7611 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨(R Z322 u8 8),Z3651,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1014 u52 52),(R (R Z4892 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7160,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2821,(R (R Z7779 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z558 91),Z3866,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5354,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2222 u123 123),Z7301,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z703,Z4252,Z703,Z703⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6863 u44 44) u108 108),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2429 u103 103),(R (R Z7473 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z828 u72 72),(R (R Z4796 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1653,Z7052,Z1653,Z1653⟩,⟨(R Z2646 u123 123),Z7643,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u116 Z1034 116),Z5027,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1974 37),Z7210,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2873 56),(R (R Z7820 u44 44) u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z608,(R (R Z3980 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1354 u89 89),Z6730,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7330 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z719,Z4544,Z719,Z719⟩,⟨(R u86 Z1528 86),Z6901,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2458 u44 44),(R (R Z7505 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z914 86),(R (R Z4836 u8 8) u72 72),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1752,Z7094,Z1752,Z1752⟩,⟨Z2700,Z7673,Z2700,Z2700⟩⟩,⟨⟨Z485,Z3762,Z485,Z485⟩,⟨(R u86 (R Z1145 u85 85) 86),Z5115,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u121 Z2109 121),Z7235,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z660,(R (R Z4016 u8 8) u72 72),Z660,Z660⟩,⟨Z1394,(R (R Z6772 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2358,(R (R Z7378 u44 44) u108 108),Z2358,Z2358⟩,Z3186⟩,⟨⟨Z744,Z4700,Z744,Z744⟩,⟨Z1549,(R (R Z6933 u21 21) u85 85),Z1549,Z1549⟩,⟨(R Z2486 u108 108),Z7555,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,(R (R Z4755 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1597 91),Z6979,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2568 116),(R (R Z7597 u21 21) u85 85),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1848,Z7132,Z1848,Z1848⟩,⟨(R u86 Z2788 86),(R (R Z7751 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z512,Z3839,Z512,Z512⟩,⟨(R Z1198 u85 85),Z5175,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2169 u108 108),Z7278,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z685,Z4136,Z685,Z685⟩,⟨(R u91 Z1430 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,(R (R Z7437 u44 44) u108 108),Z2401,Z2401⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z807,(R (R Z4773 u8 8) u72 72),Z807,Z807⟩,⟨Z1641,Z7028,Z1641,Z1641⟩,⟨Z2592,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z2592,Z2592⟩⟩,⟨⟨(R Z347 u72 72),Z3668,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u116 Z1019 116),(R (R Z4903 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1902 101),(R (R Z7175 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2847,Z7786,Z2847,Z2847⟩⟩,⟨⟨Z570,Z3875,Z570,Z570⟩,⟨Z1327,(R Z5715 u36 36),Z1327,Z1327⟩,⟨(R u37 Z2284 37),Z7314,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u116 Z3096 116)⟩,⟨⟨Z707,Z4428,Z707,Z707⟩,⟨Z1503,(R (R Z6868 u44 44) u108 108),Z1503,Z1503⟩,⟨(R Z2434 u103 103),Z7487,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨(R u1 Z840 1),(R (R Z4814 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1657,Z7062,Z1657,Z1657⟩,⟨(R u116 Z2681 116),Z7649,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z455 u89 89),Z3722,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u86 Z1133 86),Z5064,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7217 u21 21) u85 85),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u56 (R Z2880 u52 52) 56),(R (R Z7825 u44 44) u108 108),(R u56 (R Z2880 u52 52) 56),(R u56 (R Z2880 u52 52) 56)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3988 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1358 u89 89),Z6743,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2332,Z7338,Z2332,Z2332⟩,(R u121 Z3150 121)⟩,⟨⟨Z723,(R Z4588 u36 36),Z723,Z723⟩,⟨(R u86 Z1534 86),Z6909,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2465,Z7520,Z2465,Z2465⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z924,(R (R Z4840 u8 8) u72 72),Z924,Z924⟩,⟨Z1762,(R (R Z7098 u21 21) u85 85),Z1762,Z1762⟩,⟨(R u37 Z2714 37),Z7688,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z492,Z3784,Z492,Z492⟩,⟨Z1154,Z5131,Z1154,Z1154⟩,⟨Z2134,Z7242,Z2134,Z2134⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z669,(R (R Z4024 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1398 27),Z6777,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,Z7383,Z2365,Z2365⟩,Z3195⟩,⟨⟨Z754,Z4728,Z754,Z754⟩,⟨(R u27 Z1559 27),Z6947,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),(R (R Z7569 u21 21) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z764,(R (R Z4739 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1570 27),Z6958,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z176,Z3575,Z176,Z176⟩,⟨Z936,(R (R Z4847 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1788 u36 36),(R (R Z7104 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2738 101),(R (R Z7705 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z499,Z3792,Z499,Z499⟩,⟨Z1173,Z5146,Z1173,Z1173⟩,⟨Z2150,Z7255,Z2150,Z2150⟩,(R u57 Z2950 57)⟩,⟨⟨Z674,(R (R Z4040 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1403 27),(R (R Z6799 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2376 u102 102),Z7408,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z787,(R (R Z4760 u8 8) u72 72),Z787,Z787⟩,⟨Z1620,(R (R Z7002 u44 44) u108 108),Z1620,Z1620⟩,⟨Z2577,(R (R Z7603 u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3635,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z992,(R (R Z4876 u8 8) u72 72),Z992,Z992⟩,⟨Z1857,Z7144,Z1857,Z1857⟩,⟨(R u56 Z2810 56),Z7766,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3858,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1210 56),Z5182,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2207,Z7290,Z2207,Z2207⟩,(R u121 Z2981 121)⟩,⟨⟨Z690,Z4162,Z690,Z690⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6822 u44 44) u108 108),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2412,(R (R Z7454 u44 44) u108 108),Z2412,Z2412⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z816,(R (R Z4781 u8 8) u72 72),Z816,Z816⟩,⟨Z1646,(R (R Z7040 u21 21) u85 85),Z1646,Z1646⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7622 u21 21) u85 85),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z406,Z3692,Z406,Z406⟩,⟨Z1027,Z4985,Z1027,Z1027⟩,⟨(R u37 Z1961 37),Z7191,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7797 u44 44) u108 108),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3882,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1346,Z5737,Z1346,Z1346⟩,⟨(R u101 Z2307 101),(R (R Z7322 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z712,Z4460,Z712,Z712⟩,⟨Z1513,Z6875,Z1513,Z1513⟩,⟨Z2443,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2443,Z2443⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,(R (R Z4826 u8 8) u72 72),Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7082 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2689 116),(R (R Z7660 u44 44) u108 108),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z472,Z3746,Z472,Z472⟩,⟨(R u86 Z1138 86),Z5072,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u57 Z2070 57),(R (R Z7222 u21 21) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2916 57),Z7836,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z640,(R (R Z4004 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1379 91),(R (R Z6751 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,Z7347,Z2348,Z2348⟩,Z3174⟩,⟨⟨Z732,Z4648,Z732,Z732⟩,⟨Z1539,Z6917,Z1539,Z1539⟩,⟨Z2476,(R (R Z7539 u44 44) u108 108),Z2476,Z2476⟩,(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z770,(R (R Z4744 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1584 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R (R Z7588 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨(R Z189 u72 72),Z3596,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z954 27),(R (R Z4851 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,Z7109,Z1811,Z1811⟩,⟨(R u56 Z2754 56),(R (R Z7716 u44 44) u108 108),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨Z1183,Z5158,Z1183,Z1183⟩,⟨Z2162,(R (R Z7265 u44 44) u108 108),Z2162,Z2162⟩,(R u57 Z2954 57)⟩,⟨⟨Z678,(R (R Z4048 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1423 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2381 u102 102),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z796,(R (R Z4765 u8 8) u72 72),Z796,Z796⟩,⟨Z1626,(R (R Z7017 u44 44) u108 108),Z1626,Z1626⟩,⟨(R u116 Z2581 116),(R (R Z7607 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3642,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1006,(R (R Z4887 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1879 37),(R (R Z7155 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2815 56),Z7774,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3862,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u86 Z1229 86),Z5199,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7296,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z700,Z4184,Z700,Z700⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6841 u44 44) u108 108),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2420,(R (R Z7469 u44 44) u108 108),Z2420,Z2420⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z825 u72 72),(R (R Z4786 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1650,Z7047,Z1650,Z1650⟩,⟨(R u116 Z2627 116),(R (R Z7631 u21 21) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3708,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u116 Z1031 116),Z5005,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1971 37),Z7205,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2867 56),(R (R Z7802 u44 44) u108 108),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z602,(R (R Z3974 u8 8) u72 72),Z602,Z602⟩,⟨Z1350,Z5851,Z1350,Z1350⟩,⟨(R u101 Z2316 101),(R (R Z7326 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z716,Z4512,Z716,Z716⟩,⟨(R Z1525 u22 22),Z6895,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2450,(R (R Z7499 u21 21) u85 85),Z2450,Z2450⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z906 u22 22),(R (R Z4831 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7090,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7670 u44 44) u108 108),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,⟨(R u86 (R Z1142 u85 85) 86),Z5106,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R u121 Z2100 121),Z7228,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z647,(R (R (R Z4010 u8 8) u36 36) u72 72),Z647,Z647⟩,⟨(R u91 Z1388 91),Z6761,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),(R (R Z7363 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3181⟩,⟨⟨Z739,Z4684,Z739,Z739⟩,⟨(R u86 Z1544 86),(R (R Z6925 u44 44) u108 108),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2483 u108 108),(R (R Z7549 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,(R (R Z4751 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1591 91),(R (R Z6975 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,(R (R Z7594 u21 21) u85 85),Z2560,Z2560⟩⟩,⟨⟨(R Z193 u72 72),Z3613,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z971 91),(R (R Z4856 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u103 103),Z7122,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7741 u44 44) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,⟨(R Z1195 u85 85),Z5165,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2166 u108 108),(R (R Z7275 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z682,Z4122,Z682,Z682⟩,⟨(R u91 Z1427 91),(R (R Z6810 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,(R (R Z7422 u21 21) u85 85),Z2388,Z2388⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z802 u8 8),(R (R Z4770 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1632,Z7022,Z1632,Z1632⟩,⟨Z2585,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z2585,Z2585⟩⟩,⟨⟨(R Z323 u8 8),Z3661,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1015 u52 52),(R (R Z4896 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1898 101),Z7165,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R (R Z7780 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨Z2276,(R (R Z7307 u21 21) u85 85),Z2276,Z2276⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨Z704,Z4308,Z704,Z704⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6864 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2430 u103 103),Z7474,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z829 u72 72),(R (R Z4797 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1654,(R (R Z7055 u21 21) u85 85),Z1654,Z1654⟩,⟨(R u116 Z2675 116),(R (R Z7645 u44 44) u108 108),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3718,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u116 Z1035 116),Z5054,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2011,Z7212,Z2011,Z2011⟩,⟨(R u56 Z2874 56),(R (R Z7821 u44 44) u108 108),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3982 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1355 u89 89),(R (R Z6735 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2325,Z7334,Z2325,Z2325⟩,(R u121 Z3143 121)⟩,⟨⟨Z720,Z4548,Z720,Z720⟩,⟨Z1530,Z6902,Z1530,Z1530⟩,⟨(R Z2461 u44 44),Z7506,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z918,(R (R Z4837 u8 8) u72 72),Z918,Z918⟩,⟨(R Z1759 u102 102),(R (R Z7095 u21 21) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 Z2703 37),Z7675,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z486,Z3763,Z486,Z486⟩,⟨(R u86 (R Z1146 u85 85) 86),Z5116,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨Z2112,Z7238,Z2112,Z2112⟩,(R u121 Z2939 121)⟩,⟨⟨Z665,(R (R Z4018 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1395 27),Z6773,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2359,(R (R Z7380 u44 44) u108 108),Z2359,Z2359⟩,Z3187⟩,⟨⟨Z747,Z4704,Z747,Z747⟩,⟨Z1553,Z6935,Z1553,Z1553⟩,⟨(R Z2487 u108 108),Z7558,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,(R (R Z4756 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1598 91),Z6982,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2570 116),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3619,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z980 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1850 116),Z7134,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u86 Z2797 86),(R (R Z7752 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u27 Z518 27),Z3840,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1199,Z5176,Z1199,Z1199⟩,⟨Z2170,Z7280,Z2170,Z2170⟩,(R u121 Z2977 121)⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,⟨Z1446,(R (R Z6815 u21 21) u85 85),Z1446,Z1446⟩,⟨Z2404,Z7438,Z2404,Z2404⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,(R (R (R Z4774 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨Z1642,Z7029,Z1642,Z1642⟩,⟨Z2594,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3670,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1021,Z4908,Z1021,Z1021⟩,⟨(R u101 Z1903 101),Z7177,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,Z7788,Z2850,Z2850⟩⟩,⟨⟨Z576,Z3876,Z576,Z576⟩,⟨(R Z1329 u25 25),(R Z5716 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u37 Z2285 37),Z7315,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z708,Z4436,Z708,Z708⟩,⟨Z1504,Z6869,Z1504,Z1504⟩,⟨Z2435,(R (R Z7490 u21 21) u85 85),Z2435,Z2435⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3470,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u65 Z859 65),(R (R Z4815 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1658,Z7067,Z1658,Z1658⟩,⟨(R u116 Z2682 116),Z7650,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,⟨(R u86 Z1134 86),Z5065,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z7218 u21 21) u85 85),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 (R Z2881 u52 52) 56),(R (R Z7826 u44 44) u108 108),(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z3994 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1363 27),Z6745,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2335,Z7340,Z2335,Z2335⟩,Z3155⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R u86 Z1535 86),(R (R Z6910 u44 44) u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2469,(R (R Z7524 u44 44) u108 108),Z2469,Z2469⟩,Z3280⟩⟩,⟨⟨⟨Z149,Z3568,Z149,Z149⟩,⟨(R u86 Z926 86),(R (R Z4842 u8 8) u72 72),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1763 u102 102),(R (R Z7099 u21 21) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2722 u21 21),(R (R Z7690 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z495,Z3786,Z495,Z495⟩,⟨Z1158,Z5132,Z1158,Z1158⟩,⟨Z2135,(R (R Z7250 u44 44) u108 108),Z2135,Z2135⟩,Z2946⟩,⟨⟨Z670,(R (R Z4028 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1399 27),(R (R Z6786 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,Z7386,Z2367,Z2367⟩,Z3196⟩,⟨⟨Z755,(R (R Z4733 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1560 27),Z6949,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2499 57),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3319,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z765,(R (R Z4740 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1571 27),(R (R Z6960 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z182,Z3578,Z182,Z182⟩,⟨(R u27 Z938 27),(R (R Z4848 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1789 u36 36),(R (R Z7105 u21 21) u85 85),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2740 101),(R (R Z7712 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,⟨Z1180,(R Z5148 u36 36),Z1180,Z1180⟩,⟨Z2152,(R (R Z7258 u44 44) u108 108),Z2152,Z2152⟩,(R u57 Z2951 57)⟩,⟨⟨Z675,(R (R Z4042 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1404 27),Z6801,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2377 u102 102),(R (R Z7413 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z789,(R (R Z4761 u8 8) u72 72),Z789,Z789⟩,⟨Z1621,(R (R Z7009 u44 44) u108 108),Z1621,Z1621⟩,⟨(R u116 Z2578 116),(R (R Z7604 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3637,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z995,(R (R Z4881 u8 8) u72 72),Z995,Z995⟩,⟨(R u116 Z1860 116),(R (R Z7145 u44 44) u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u56 Z2811 56),Z7767,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3859,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1219 56),Z5190,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2211,Z7291,Z2211,Z2211⟩,(R u121 Z2982 121)⟩,⟨⟨Z691,Z4164,Z691,Z691⟩,⟨(R Z1470 u25 25),Z6827,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2414,Z7460,Z2414,Z2414⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z819,(R (R Z4782 u8 8) u72 72),Z819,Z819⟩,⟨Z1647,Z7042,Z1647,Z1647⟩,⟨(R u116 Z2621 116),(R (R Z7624 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3694,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u116 Z1028 116),Z4988,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1962 37),(R (R Z7195 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2861 56),(R (R Z7798 u44 44) u108 108),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z592,Z3883,Z592,Z592⟩,⟨Z1347,Z5750,Z1347,Z1347⟩,⟨(R u101 Z2310 101),(R (R Z7323 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z713,Z4463,Z713,Z713⟩,⟨Z1516,Z6883,Z1516,Z1516⟩,⟨Z2444,(R (R Z7495 u21 21) u85 85),Z2444,Z2444⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3508,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z887,(R (R Z4827 u8 8) u72 72),Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7085,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2693 116),Z7665,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z475,Z3747,Z475,Z475⟩,⟨(R u86 Z1139 86),Z5076,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u57 Z2076 57),(R (R Z7224 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2923 57),Z7840,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z642,(R (R Z4006 u8 8) u72 72),Z642,Z642⟩,⟨(R u91 Z1380 91),Z6753,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),(R (R Z7355 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3178⟩,⟨⟨Z733,Z4664,Z733,Z733⟩,⟨(R u86 Z1540 86),(R (R Z6919 u21 21) u85 85),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2477,Z7543,Z2477,Z2477⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,(R (R Z4748 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1585 91),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2547,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z2547,Z2547⟩⟩,⟨⟨(R Z190 u72 72),Z3599,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z964 91),(R (R Z4852 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u103 103),(R (R Z7111 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2755 56),(R (R Z7717 u44 44) u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z506,Z3826,Z506,Z506⟩,⟨Z1184,Z5159,Z1184,Z1184⟩,⟨Z2163,Z7266,Z2163,Z2163⟩,(R u57 Z2955 57)⟩,⟨⟨Z679,Z4052,Z679,Z679⟩,⟨(R u91 Z1424 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R Z7417 u21 21) u85 85),Z2382,Z2382⟩,Z3207⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨(R Z798 u8 8),(R (R Z4766 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1628,(R (R Z7019 u44 44) u108 108),Z1628,Z1628⟩,⟨(R u116 Z2582 116),(R (R Z7609 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z300,Z3644,Z300,Z300⟩,⟨(R Z1011 u52 52),(R (R Z4888 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1881 37),(R (R Z7156 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2817,(R (R Z7776 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z555 91),Z3863,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z5261,Z1232,Z1232⟩,⟨(R (R Z2220 u108 108) u123 123),Z7297,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z701,Z4204,Z701,Z701⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6849 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2421,(R (R Z7471 u44 44) u108 108),Z2421,Z2421⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z826,(R (R Z4787 u8 8) u72 72),Z826,Z826⟩,⟨Z1651,Z7048,Z1651,Z1651⟩,⟨(R u116 Z2630 116),(R (R Z7632 u21 21) u85 85),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z429 u25 25),Z3713,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1032,Z5010,Z1032,Z1032⟩,⟨(R u37 Z1972 37),(R (R Z7208 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2868 56),Z7810,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z603,(R (R Z3976 u8 8) u72 72),Z603,Z603⟩,⟨Z1352,(R (R Z6724 u44 44) u108 108),Z1352,Z1352⟩,⟨(R u101 Z2317 101),(R (R Z7327 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z717,Z4532,Z717,Z717⟩,⟨(R Z1526 u22 22),Z6898,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2451,(R (R Z7500 u21 21) u85 85),Z2451,Z2451⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3514,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z908 u22 22),(R (R Z4833 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7092,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z7671 u44 44) u108 108),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨Z482,Z3757,Z482,Z482⟩,⟨(R u86 (R Z1143 u85 85) 86),Z5108,(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨(R u121 Z2102 121),(R (R Z7231 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z648,(R (R (R Z4012 u8 8) u36 36) u72 72),Z648,Z648⟩,⟨(R u91 Z1390 91),Z6765,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z7367,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3182⟩,⟨⟨Z740,Z4688,Z740,Z740⟩,⟨Z1545,Z6926,Z1545,Z1545⟩,⟨(R Z2484 u108 108),(R (R Z7550 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R (R Z4752 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1592 91),Z6976,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2561,(R (R Z7595 u21 21) u85 85),Z2561,Z2561⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3614,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),(R (R Z4857 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1845,Z7128,Z1845,Z1845⟩,⟨Z2784,(R (R Z7748 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z510,Z3833,Z510,Z510⟩,⟨(R Z1196 u85 85),Z5171,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2167 u108 108),(R (R Z7276 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z683,Z4124,Z683,Z683⟩,⟨(R u91 Z1428 91),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,(R (R Z7427 u44 44) u108 108),Z2389,Z2389⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3403,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z803 u8 8),(R (R Z4771 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1635,Z7024,Z1635,Z1635⟩,⟨Z2586,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z2586,Z2586⟩⟩,⟨⟨(R Z324 u8 8),Z3663,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1016,(R (R Z4901 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1899 101),Z7166,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2843,(R (R Z7781 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨Z1323,Z5677,Z1323,Z1323⟩,⟨(R u37 Z2278 37),Z7308,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u116 Z3089 116)⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨Z1500,(R (R Z6866 u44 44) u108 108),Z1500,Z1500⟩,⟨(R Z2432 u103 103),Z7480,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z830,(R (R Z4798 u8 8) u72 72),Z830,Z830⟩,⟨Z1655,Z7057,Z1655,Z1655⟩,⟨(R u116 Z2676 116),Z7646,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3719,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1036,Z5056,Z1036,Z1036⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7215 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2875 56),(R (R Z7822 u44 44) u108 108),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3984 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1356 u89 89),(R (R Z6741 u44 44) u108 108),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2329,(R (R Z7336 u44 44) u108 108),Z2329,Z2329⟩,(R u121 Z3144 121)⟩,⟨⟨Z721,(R Z4564 u36 36),Z721,Z721⟩,⟨(R u86 Z1531 86),Z6905,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2463,Z7509,Z2463,Z2463⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z920 86),(R (R Z4838 u8 8) u72 72),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R Z1760 u102 102),(R (R Z7096 u21 21) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2706 37),Z7676,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z488,Z3776,Z488,Z488⟩,⟨(R u86 Z1147 86),Z5125,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2117,Z7239,Z2117,Z2117⟩,(R u121 Z2940 121)⟩,⟨⟨Z666,(R (R Z4020 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1396 27),Z6774,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2361,(R (R Z7381 u44 44) u108 108),Z2361,Z2361⟩,Z3188⟩,⟨⟨Z752,Z4708,Z752,Z752⟩,⟨(R u27 Z1554 27),(R (R Z6939 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z7564,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,(R (R Z4757 u8 8) u72 72),Z780,Z780⟩,⟨Z1606,Z6986,Z1606,Z1606⟩,⟨(R u116 Z2571 116),(R (R Z7599 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3620,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z982 91),(R (R Z4869 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1851,Z7136,Z1851,Z1851⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7753 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3841,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,Z5177,Z1201,Z1201⟩,⟨Z2181,Z7281,Z2181,Z2181⟩,(R u121 Z2978 121)⟩,⟨⟨Z687,Z4154,Z687,Z687⟩,⟨Z1447,(R (R Z6816 u21 21) u85 85),Z1447,Z1447⟩,⟨Z2406,(R (R Z7446 u44 44) u108 108),Z2406,Z2406⟩,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,(R (R Z4775 u8 8) u72 72),Z810,Z810⟩,⟨Z1643,Z7030,Z1643,Z1643⟩,⟨Z2606,(R (R Z7618 u21 21) u85 85),Z2606,Z2606⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3689,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u116 Z1022 116),Z4912,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7181 u44 44) u108 108),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7789,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z577,Z3879,Z577,Z577⟩,⟨(R Z1330 u25 25),Z5723,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2290 37),Z7317,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3105⟩,⟨⟨Z709,Z4444,Z709,Z709⟩,⟨Z1507,Z6871,Z1507,Z1507⟩,⟨Z2437,(R (R Z7491 u21 21) u85 85),Z2437,Z2437⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3472,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u65 Z866 65),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7071,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2683 116),(R (R Z7653 u44 44) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z462,Z3742,Z462,Z462⟩,⟨(R u86 Z1135 86),Z5066,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z7219 u21 21) u85 85),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 (R Z2884 u52 52) 56),(R (R Z7830 u44 44) u108 108),(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨Z618,(R (R Z3996 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1364 27),Z6746,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2341,Z7343,Z2341,Z2341⟩,Z3158⟩,⟨⟨Z726,Z4612,Z726,Z726⟩,⟨Z1536,Z6911,Z1536,Z1536⟩,⟨Z2470,Z7528,Z2470,Z2470⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3570,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 Z927 86),(R (R Z4843 u8 8) u72 72),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1765,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1765,Z1765⟩,⟨(R u101 Z2729 101),Z7691,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z496,Z3787,Z496,Z496⟩,⟨Z1167,Z5135,Z1167,Z1167⟩,⟨Z2136,Z7251,Z2136,Z2136⟩,(R u57 Z2947 57)⟩,⟨⟨Z671,(R (R Z4030 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1400 27),Z6790,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,Z7389,Z2368,Z2368⟩,Z3197⟩,⟨⟨Z758,(R (R Z4734 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1564 27),Z6951,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R (R Z7572 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3314 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31094 ok31094)
