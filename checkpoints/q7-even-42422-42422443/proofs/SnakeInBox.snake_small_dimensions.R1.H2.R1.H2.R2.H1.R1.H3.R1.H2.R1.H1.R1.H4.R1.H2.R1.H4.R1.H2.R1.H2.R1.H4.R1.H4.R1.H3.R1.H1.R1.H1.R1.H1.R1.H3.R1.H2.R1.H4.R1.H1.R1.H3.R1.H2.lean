import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s34164 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1116999920575774750) (lf 9445795929609149972560) (lf 155655)) (node (lf 3910970977696465829898) (lf 1008916278163537948) (lf 3910970977696465829898) (lf 3910970977696465829898)) (node (lf 132506252353737) (lf 9372062987713613070400) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762365821102) (lf 8559928838321111941132) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10537246853) (lf 1144021520621748288) (lf 10537246853) (lf 10537246853)) (node (lf 1515699) (lf 9297933724652820332584) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 98415686270988) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956283625) (lf 9445777877827245113356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618172539877081226) (lf 774706007527227422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810909) (lf 8264925065921484406828) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 1112503470458011718) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 7674584209669826576410) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1017911383462019235) (lf 1035951069798908000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023109831) (lf 1026937274950778926) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474212521) (lf 8707556831907562078216) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375461) (lf 999902477677985834) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 878307491996762156) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1080989265364287516) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283858) (lf 131956832010342) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011597586640) (lf 7305649320498383061004) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9597722761) (lf 16107864203) (lf 9597722761) (lf 9597722761)) (node (lf 4362543157) (lf 1080962877890134056) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 1153019920293822476) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816747) (lf 6936714440123032567822) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241624093) (lf 131952670867496) (lf 6241624093) (lf 6241624093)) (node (lf 103915996946589) (lf 9150449846254446313516) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132901) (lf 1071971072536854608) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590881) (lf 9445624763136495632410) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125905692598437) (lf 6862945485923151052828) (lf 125905692598437) (lf 125905692598437)) (node (lf 127557309112456) (lf 8265006135112823734324) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906726115) (lf 990866690986557448) (lf 15906726115) (lf 15906726115)) (node (lf 3539325) (lf 1044957166320730154) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 1116999921649516590) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 6862963501421172195358) (lf 131403384938639) (lf 131403384938639)) (node (lf 983136) (lf 9298276029010826690656) (lf 983136) (lf 983136)) (node (lf 1859763) (lf 7305757406889440149516) (lf 1859763) (lf 1859763))) (node (node (lf 3489890322) (lf 1144037459983581280) (lf 3489890322) (lf 3489890322)) (node (lf 9150449853405299277976) (lf 1080969474959999016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1843297) (lf 98416625795098) (lf 1843297) (lf 1843297)) (node (lf 114852675792886373586534460) (lf 7674692289463813898254) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080595983) (lf 116559910731822) (lf 2080595983) (lf 2080595983)) (node (lf 8523341883) (lf 9150593961442522431532) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 5239505895649074839560) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224555201) (lf 891802890870800420) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11342766243) (lf 8264916049926136627228) (lf 11342766243) (lf 11342766243)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 8191246156226359771144) (lf 139104127639725) (lf 139104127639725)) (node (lf 14228676760) (lf 8560289152679581302844) (lf 14228676760) (lf 14228676760)))) (node (node (node (lf 11342651529) (lf 1135014320964337722) (lf 11342651529) (lf 11342651529)) (node (lf 483379) (lf 1080981568916996126) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 846775145363636232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547861) (lf 8191291194421656813580) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268885128) (lf 1144052856904466556) (lf 10268885128) (lf 10268885128)) (node (lf 35738222026781) (lf 1080987067146305576) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838173) (lf 1153057305299779620) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 8707800029585975410702) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140077751713934) (lf 116561118691392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575997) (lf 9150422825756193669166) (lf 8657575997) (lf 8657575997)) (node (lf 57731206381608) (lf 6936615357632695353352) (lf 57731206381608) (lf 57731206381608)) (node (lf 3522857) (lf 8560226089090658467876) (lf 3522857) (lf 3522857))) (node (node (lf 128104447402149) (lf 1080962877084827676) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 131955623985216) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 8560289124092278980616) (lf 140203907735787) (lf 140203907735787)) (node (lf 109964250284060) (lf 8781650087062056714310) (lf 109964250284060) (lf 109964250284060))))) (node (node (node (node (lf 1138821) (lf 109964250382376) (lf 9445777921807710224476) (lf 1138821)) (node (lf 3020251149) (lf 1135017067730141212) (lf 3020251149) (lf 3020251149)) (node (lf 1080987069898670280) (lf 139652205445246) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363565) (lf 6051225687487578062860) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 774704907278172292) (lf 123158725681248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2023609) (lf 900815594260381736) (lf 2023609) (lf 2023609)) (node (lf 1135028616763703452) (lf 891811141905858572) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445854497302812360888) (lf 6051225688587089690638) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4093878299) (lf 109961767223326) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187741) (lf 7084360466799689891884) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772442787) (lf 1044943977214443590) (lf 15772442787) (lf 15772442787)) (node (lf 9445881521099734106334) (lf 936833390257455130) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894308389) (lf 131956831617126) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 9298167915131978907694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 6936714436824497684488) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408231) (lf 990900775847247914) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074084997) (lf 1008900883859898412) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038389123694614) (lf 138554572865660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 8560027917512914272268) (lf 2056437) (lf 2056437))) (node (node (lf 9530605704) (lf 131955757768790) (lf 9530605704) (lf 9530605704)) (node (lf 8120705081) (lf 7084387486198430908456) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 98415820488718) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 8191093037137563779086) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 864785696656195628) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 1026930677746794540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229092) (lf 1153042462899437660) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304359002361) (lf 8707800036183045177370) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229502117) (lf 8412471988117571960860) (lf 125906229502117) (lf 125906229502117)) (node (lf 876635) (lf 9298023803242437673012) (lf 876635) (lf 876635)) (node (lf 1126030764565946594) (lf 1071931485487185928) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3539327) (lf 7674737350748855124028) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7305658333200028598407) (lf 109963243511860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853629116558) (lf 1080958479172468766) (lf 130853629116558) (lf 130853629116558)) (node (lf 8255152219) (lf 1117024664285020260) (lf 8255152219) (lf 8255152219)) (node (lf 8389599349) (lf 8560136003903971360780) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 1135032463510175844) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1008916278968844328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338141) (lf 936847139119169562) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180253) (lf 8707709957593427836942) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 864790094702706740) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 1117024660526923820) (lf 12953575599) (lf 12953575599)) (node (lf 127008828350631) (lf 6936606350433440595976) (lf 127008828350631) (lf 127008828350631)) (node (lf 141303419248833) (lf 1044925280483098660) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503515811) (lf 9371720694350722990108) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 1144024268998164538) (lf 5436465167) (lf 5436465167)) (node (lf 139104127590573) (lf 9445624753240890982408) (lf 139104127590573) (lf 139104127590573)) (node (lf 125357413040228) (lf 8117504250012521594950) (lf 125357413040228) (lf 125357413040228)))) (node (node (node (lf 7379454317793297612932) (lf 963877535526600768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466515) (lf 9150611968144450551838) (lf 1466515) (lf 1466515)) (node (lf 52782799994908) (lf 1112503466297262088) (lf 52782799994908) (lf 52782799994908)) (node (lf 991351) (lf 9445669791436188024844) (lf 991351) (lf 991351))) (node (node (lf 12349284488) (lf 783712107270357020) (lf 12349284488) (lf 12349284488)) (node (lf 68723570860085) (lf 1080989266169593896) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838161) (lf 114361222430762) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513899808129212) (lf 8560280120191559106574) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092317) (lf 14228717720) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 8486367060699206123566) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608659657) (lf 8559928836122088685576) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473717) (lf 8191345250811324891172) (lf 3473717) (lf 3473717))) (node (node (lf 128105521160329) (lf 900822190524940316) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714383) (lf 9150593972437638709312) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735759) (lf 8781695088973470040072) (lf 140203907735759) (lf 140203907735759)) (node (lf 131954482839580) (lf 8191345275000580702288) (lf 131954482839580) (lf 131954482839580))))) (node (node (node (node (lf 1138823) (lf 1026927928699289640) (lf 9445804952201567518828) (lf 1138823)) (node (lf 59926403964965) (lf 8265105201110486532124) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698602707) (lf 131956429357152) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363537) (lf 7674539165976971395084) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 351306061715726346) (lf 16107765955) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 1564839) (lf 9150368779262130241576) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 990890333708189708) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056315) (lf 7674539167076483022862) (lf 2056315) (lf 2056315))) (node (node (lf 6241361947) (lf 774711505085366312) (lf 6241361947) (lf 6241361947)) (node (lf 103916399599773) (lf 7084387488397454164012) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930430971941) (lf 1153057307581481030) (lf 59930430971941) (lf 59930430971941)) (node (lf 9408965512754617893054) (lf 7674692296060883664922) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 95119098552483) (lf 954849992890368028) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912455614601) (lf 9298194936729743179822) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 8191093033839028895752) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375481) (lf 999913472794427434) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1006706695) (lf 1116999921515298860) (lf 1006706695) (lf 1006706695)) (node (lf 129753983254668) (lf 9372062967922403770396) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951430) (lf 131956429455456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 891789696731267084) (lf 2056439) (lf 2056439))) (node (node (lf 13959790728) (lf 1026943873429831776) (lf 13959790728) (lf 13959790728)) (node (lf 12416622745) (lf 1080966176425066536) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 936847138313863182) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492541) (lf 846754799298101262) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719730829) (lf 1008900884732313644) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298010295745849426076) (lf 1144024268058640428) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008067021611172) (lf 1112519965414375528) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358969537) (lf 8560280126788628873242) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8412526040113757855906) (lf 9297915703657241051164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 8486511179185817124916) (lf 1925327) (lf 1925327)) (node (lf 59930498072620) (lf 8117414143935113560072) (lf 59930498072620) (lf 59930498072620)) (node (lf 107213659242536) (lf 8117504244514963456060) (lf 107213659242536) (lf 107213659242536)))) (node (node (node (lf 2684428294) (lf 131954483036212) (lf 2684428294) (lf 2684428294)) (node (lf 4362461229) (lf 7084360459103108497438) (lf 4362461229) (lf 4362461229)) (node (lf 14832853203) (lf 1144050660901109880) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 7674737324360576057356) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 136355549569144) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 1117002670025932840) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329681) (lf 891811143516471332) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 8117459183229922230286) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592731) (lf 109963646271546) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 9372062976718496792620) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 8190984947447971807240) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506746634698944) (lf 8117414159328276348964) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8486285992611741450374) (lf 954858788983521308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 9298185936127558189114) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930598572) (lf 8707800026287440527368) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 139651064201342) (lf 8781587036667273412678) (lf 139651064201342) (lf 139651064201342)))) (node (node (node (lf 352267) (lf 1035935129564659776) (lf 352267) (lf 352267)) (node (lf 103916265447589) (lf 6862963506918730334248) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890978005) (lf 1062947927477813256) (lf 123709890978005) (lf 123709890978005)) (node (lf 2040055) (lf 8781641047976964751372) (lf 2040055) (lf 2040055))) (node (node (lf 3320675157441081655306) (lf 109961633005596) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 35738221977645) (lf 1117024660258488360) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345474257) (lf 127555362160682) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023726687) (lf 8707863079980758712334) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52780853346332) (lf 16107765912) (lf 52780853346332) (lf 52780853346332)) (node (lf 140750441906360) (lf 1008916279371497518) (lf 140750441906360) (lf 140750441906360)) (node (lf 132506789404841) (lf 6051225685288554807304) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473719) (lf 8560289139485441769508) (lf 3473719) (lf 3473719))) (node (node (lf 1044936279962468488) (lf 9297996768450533867548) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 663630) (lf 9298185939426093072448) (lf 663630) (lf 663630)) (node (lf 131407411994799) (lf 5682236762817187397644) (lf 131407411994799) (lf 131407411994799)) (node (lf 878296495940796446) (lf 9445723872015111913552) (lf 878296495940796446) (lf 878296495940796446))))) (node (node (node (node (lf 1204363) (lf 878297596391964716) (lf 1204363) (lf 1204363)) (node (lf 7315234853) (lf 9150593952646429409308) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283858) (lf 1035953272043389028) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419314385) (lf 8707556834106585333772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11745353871) (lf 139651400097918) (lf 11745353871) (lf 11745353871)) (node (lf 2023591) (lf 7084360464600666636328) (lf 2023591) (lf 2023591)) (node (lf 3542202753600629358622) (lf 1112516660705427468) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 17114833147) (lf 8707556835206096961550) (lf 17114833147) (lf 17114833147))) (node (node (lf 499741) (lf 109962438311976) (lf 499741) (lf 499741)) (node (lf 139101174472885) (lf 900825490133614636) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132963) (lf 1112511167710609488) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841345) (lf 7674737332057157451802) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905692565667) (lf 9371657643955939688476) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362699792520) (lf 900822192135553076) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449976939) (lf 9445471630853560107016) (lf 7449976939) (lf 7449976939)) (node (lf 3539321) (lf 1153035862406725674) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10134560903) (lf 1008901983371526190) (lf 10134560903) (lf 10134560903)) (node (lf 3154468879) (lf 7084306415907579953182) (lf 3154468879) (lf 3154468879)) (node (lf 9076798001593970114710) (lf 1144046261109768278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 1044912086343565324) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 1117015862219309152) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 900825489865179176) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194654) (lf 1071955127135223822) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419772) (lf 999877188910399502) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282651873420) (lf 1144008873553674284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118798886) (lf 1112519965682810988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751841) (lf 8781650062872800903194) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855876) (lf 6862963500321660567580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925339) (lf 9298185932829023305780) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 8781496930589865377800) (lf 139104396091627) (lf 139104396091627)) (node (lf 107214867202106) (lf 8781587031169715273788) (lf 107214867202106) (lf 107214867202106)))) (node (node (node (lf 13490004103) (lf 109963646165050) (lf 13490004103) (lf 13490004103)) (node (lf 3087368232) (lf 9150449838557864919070) (lf 3087368232) (lf 3087368232)) (node (lf 16846151899) (lf 806222407751811080) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 8707754992490189996044) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 1135043454868357240) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 1008922876038610984) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 1112516662316040228) (lf 8657838173) (lf 8657838173)) (node (lf 141304224522429) (lf 9445624756539425865742) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999886538786652302) (lf 131953878827066) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 954862088726413358) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 9445363544462503018504) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 8560181053094384680996) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 7084360458003596869660) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 1117002671636545600) (lf 14966989007) (lf 14966989007)) (node (lf 499957839600140334) (lf 8560280116893024223240) (lf 499957839600140334) (lf 499957839600140334)) (node (lf 837755301926486044) (lf 8707854103567829532742) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1155085) (lf 1116999922857476160) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925874) (lf 8264916056523206393896) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103053766813) (lf 1112467182681440268) (lf 139103053766813) (lf 139103053766813)) (node (lf 2039929) (lf 8781650055176219508748) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 1026906487148806172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311917) (lf 9372080988917983051816) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564942032) (lf 1112510066856788028) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358985967) (lf 8781695092272004923406) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2885984291) (lf 123159530635360) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1117002670428586030) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 7674539163777948139528) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 8781695104366632828964) (lf 3440955) (lf 3440955))) (node (node (lf 2140029502325308801034) (lf 1080969474154692636) (lf 2140029502325308801034) (lf 2140029502325308801034)) (node (lf 14027448521) (lf 1117024661869101120) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 7305550241306580729868) (lf 140203773255855) (lf 140203773255855)) (node (lf 878307491057238046) (lf 9445732879214366670928) (lf 878307491057238046) (lf 878307491057238046)))))) (node (node (node (node (node (lf 286727) (lf 878296496611885096) (lf 9445804936808404729936) (lf 286727)) (node (lf 1417261) (lf 1026930676673052700) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 9372081002112122585152) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762097385646) (lf 8707502790911056789516) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11610988677) (lf 14228717707) (lf 11610988677) (lf 11610988677)) (node (lf 1564857) (lf 9371720700947792756776) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520916) (lf 135799081615372) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 136905641238713) (lf 8781713105571002810380) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 783713206781984798) (lf 1286173) (lf 1286173)) (node (lf 2361457992901419434012) (lf 8486285994806401679404) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 15369789603) (lf 990900781685899334) (lf 15369789603) (lf 15369789603)) (node (lf 140204578824415) (lf 8117306067439661121562) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1351717) (lf 131956428963936) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 131955623837742) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803273) (lf 8781343808202534502408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391845) (lf 1044938474622779434) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 109962706640940) (lf 1597603) (lf 1597603)) (node (lf 59926403915789) (lf 9150611967044938924060) (lf 59926403915789) (lf 59926403915789)) (node (lf 16376365269) (lf 1117019164847833190) (lf 16376365269) (lf 16376365269)) (node (lf 1007733) (lf 7674584201973245181964) (lf 1007733) (lf 1007733))) (node (node (lf 14026924173) (lf 16107864259) (lf 14026924173) (lf 14026924173)) (node (lf 3825639465) (lf 9150395800859894513704) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862871) (lf 1153057303689166860) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 7305649321597894688782) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878285) (lf 783720903363379244) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971885) (lf 9298023798844391161900) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644005) (lf 1112519963803762768) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590849) (lf 8117504225823265783834) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229469349) (lf 7084306414808068325404) (lf 125906229469349) (lf 125906229469349)) (node (lf 745551) (lf 8412580087702768582708) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 999873890375516168) (lf 16846266603) (lf 16846266603)) (node (lf 3359103) (lf 1071978764487606314) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355835527) (lf 1135014320159031342) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 7084324430306089467934) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 9372063005305799114848) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 7674692288364302270476) (lf 1728691) (lf 1728691))) (node (node (lf 229394) (lf 1144037463741677664) (lf 229394) (lf 229394)) (node (lf 1531963) (lf 9150449844055423057960) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 846775146571595802) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768237) (lf 8117414147233648443406) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6375596059) (lf 1008901984243941422) (lf 6375596059) (lf 6375596059)) (node (lf 4228243487) (lf 9298167914032467279916) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 5682227753418909384712) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956250849) (lf 936838887815594020) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11745435815) (lf 8412490002516081475612) (lf 11745435815) (lf 11745435815)) (node (lf 5436465223) (lf 9298023806540972556346) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 8560181037701221892104) (lf 139104396091621) (lf 139104396091621)) (node (lf 117660831645782) (lf 8707863105269526151228) (lf 117660831645782) (lf 117660831645782)))) (node (node (node (lf 13490135177) (lf 109964048818240) (lf 13490135177) (lf 13490135177)) (node (lf 1482931) (lf 8412724190796216795166) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 891811141637423112) (lf 1810525) (lf 1810525)) (node (lf 16443547829) (lf 8560226075896518934540) (lf 16443547829) (lf 16443547829))) (node (node (lf 12349284502) (lf 711654513232298012) (lf 12349284502) (lf 12349284502)) (node (lf 68723839311931) (lf 9150593959243499175976) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 103366105989162) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131228) (lf 8781587005880947834894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362330141) (lf 1008911879848591424) (lf 4362330141) (lf 4362330141)) (node (lf 1056833) (lf 9297996778346138517550) (lf 1056833) (lf 1056833)) (node (lf 65977744916520) (lf 7674485120582419595272) (lf 65977744916520) (lf 65977744916520)) (node (lf 3375413) (lf 8707800041680603316260) (lf 3375413) (lf 3375413))) (node (node (lf 101716168319113) (lf 9150395794262824747036) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 8412724209487914467392) (lf 13893165199) (lf 13893165199)) (node (lf 132507192090799) (lf 8707863076682223829000) (lf 132507192090799) (lf 132507192090799)) (node (lf 116558702665756) (lf 9445732873716808532038) (lf 116558702665756) (lf 116558702665756))))) (node (node (node (node (lf 1204357) (lf 116561320149032) (lf 8781713149551467921500) (lf 1204357)) (node (lf 7315234859) (lf 1144024266984898588) (lf 7315234859) (lf 7315234859)) (node (lf 14430150867) (lf 1008923977697722454) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 693631311247785996) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171471) (lf 125357748936804) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 8264925063722461151272) (lf 1564851) (lf 1564851)) (node (lf 1135030266232471708) (lf 1112497969007476748) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058410315284664) (lf 693632410759413774) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241361947) (lf 116558836989982) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472891) (lf 8264952087519248678956) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 1062958375723958342) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106302) (lf 1071941381091835930) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 136355549216888) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 7305649318299359805448) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457383) (lf 999907975236206634) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 1008913530458210348) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 1117024659453181980) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976631495) (lf 139654084493438) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 8707601870102859120652) (lf 2007267) (lf 2007267))) (node (node (lf 114358739894408) (lf 131955758227542) (lf 114358739894408) (lf 114358739894408)) (node (lf 8120639529) (lf 900822191330246696) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 846775145766289422) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 8560027918612425900046) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186381) (lf 109962706747436) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 1035937877001551916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1062977070778040484) (lf 1153057309057876060) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304359002353) (lf 8781587012478017601562) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125905692565637) (lf 8486258964412544385052) (lf 125905692565637) (lf 125905692565637)) (node (lf 58280156708874) (lf 9371810779537410097204) (lf 58280156708874) (lf 58280156708874)) (node (lf 1941613) (lf 1152996279987814408) (lf 1941613) (lf 1941613)) (node (lf 85772108652572) (lf 8117459208518689669180) (lf 85772108652572) (lf 85772108652572)))) (node (node (node (lf 1122313) (lf 109964250480692) (lf 1122313) (lf 1122313)) (node (lf 130854635823246) (lf 9371720695450234617886) (lf 130854635823246) (lf 130854635823246)) (node (lf 6241869851) (lf 1117024664419237990) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 8707709956493916209164) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563207) (lf 1117019164512288870) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559963) (lf 1026930677478359080) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338129) (lf 1112503467505221658) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180221) (lf 8781496933888400261134) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87421577519247) (lf 963869286505037876) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 1135039059036438572) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 7305541231908302716936) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171700960) (lf 1062939679261016100) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11745419399) (lf 6862972507520915324956) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 8486511182484352008250) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399416036) (lf 8117504215927661133832) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 16107724952) (lf 8191291226307494019142) (lf 16107724952) (lf 16107724952)))) (node (node (node (lf 106507) (lf 1008911878976176192) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 9150620975343705309214) (lf 1482805) (lf 1482805)) (node (lf 558499136593936412) (lf 990890333439754248) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 1040503) (lf 8191345237617185357836) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 810733705034629148) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 9150611973642008690728) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212113) (lf 135803645329450) (lf 123710025212113) (lf 123710025212113)) (node (lf 9335178535360133824700) (lf 8707854072781503954958) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4295213084) (lf 117661167190102) (lf 4295213084) (lf 4295213084)) (node (lf 1153027620231151800) (lf 1080969475362652206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608659625) (lf 8707502788712033533960) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522869) (lf 8560280132286187012132) (lf 3522869) (lf 3522869))) (node (node (lf 828755251310133384) (lf 8264979100320919928860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 9445777875628221857800) (lf 140203907735727) (lf 140203907735727)) (node (lf 1116999920441557020) (lf 8560280156475442823248) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 1204359) (lf 131954482937896) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 9371909845535072895004) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134419) (lf 1117015866312949856) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 8117261023746805940236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2877899257575230226438) (lf 136352865214584) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 1564823) (lf 9297942731852075089960) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1112510063635562508) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849851) (lf 8117261024846317568014) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025421) (lf 783718704340123688) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 8264979109117012951084) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258149) (lf 990906279244038224) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 8117414153830718210074) (lf 2105473) (lf 2105473))) (node (node (lf 99517145063587) (lf 7895918118056491204636) (lf 99517145063587) (lf 99517145063587)) (node (lf 128106595147913) (lf 1144046258425413678) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 8560027915313891016712) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408249) (lf 1044949469739221034) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4764803079) (lf 878307492130979886) (lf 4764803079) (lf 4764803079)) (node (lf 129754989961356) (lf 9372080982320913285148) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553951382) (lf 136355549708408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023651) (lf 936825693676060684) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1035951072684589152) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 9150422822457658785832) (lf 16711622837) (lf 16711622837)) (node (lf 140202699514015) (lf 990890333842407438) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889361469) (lf 891790796242894862) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 103364630364300) (lf 131952939302956) (lf 103364630364300) (lf 103364630364300)) (node (lf 9298023808193998979228) (lf 963886880033259564) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 1153049059969204328) (lf 1892455) (lf 1892455)) (node (lf 141304358904033) (lf 8781641055673546145818) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8412490009117514285188) (lf 9371702679952213475356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695883) (lf 9150593965840568942644) (lf 1695883) (lf 1695883)) (node (lf 68177036656684) (lf 8191201120230085984264) (lf 68177036656684) (lf 68177036656684)) (node (lf 107213927677996) (lf 8191291220809935880252) (lf 107213927677996) (lf 107213927677996)))) (node (node (node (lf 327689) (lf 1116999922052169780) (lf 327689) (lf 327689)) (node (lf 4362461225) (lf 7084387480700872769566) (lf 4362461225) (lf 4362461225)) (node (lf 16846135515) (lf 1144052859924365436) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 8117459182130410602508) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 138554572365948) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261234) (lf 1135017068535447592) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338129) (lf 936847139790258212) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719037) (lf 8191246159524894654478) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218043535) (lf 963872585039921210) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 8559919828922833928200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770504547611443392) (lf 8560136017098110894116) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1384489) (lf 8264925057125391384604) (lf 1384489) (lf 1384489)) (node (lf 6375989263) (lf 963880284305670208) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063399366828) (lf 8781587002582412951560) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 711654512359882780) (lf 9445669823322025230406) (lf 711654512359882780) (lf 711654512359882780)))) (node (node (node (lf 1155211) (lf 131954281373760) (lf 1155211) (lf 1155211)) (node (lf 134702859460773) (lf 7084324435803647606824) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218715) (lf 1071955126732570632) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089207) (lf 9445723834631716569100) (lf 2089207) (lf 2089207))) (node (node (lf 87421711769747) (lf 116558702772252) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738221977629) (lf 1135039058768003112) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942032) (lf 129754385449002) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634747966) (lf 8781650056275731136526) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6442975262) (lf 136352864862328) (lf 6442975262) (lf 6442975262)) (node (lf 1630403) (lf 1026930677881012270) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 693629112224530440) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522871) (lf 8707863092075386617892) (lf 3522871) (lf 3522871))) (node (node (lf 1044936279962452104) (lf 900825489059872796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6443114574) (lf 1080990367291850816) (lf 6443114574) (lf 6443114574)) (node (lf 140203773485231) (lf 6051171644292049518604) (lf 140203773485231) (lf 140203773485231)) (node (lf 783713205909569566) (lf 8560289163674697580624) (lf 783713205909569566) (lf 783713205909569566))))) (node (node (node (node (lf 1335435) (lf 878300894926897196) (lf 1335435) (lf 1335435)) (node (lf 4094009357) (lf 9298167905236374257692) (lf 4094009357) (lf 4094009357)) (node (lf 14765695186) (lf 131956697792612) (lf 14765695186) (lf 14765695186)) (node (lf 1085498367919587536) (lf 8781343810401557757964) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892837519) (lf 117661972848726) (lf 13892837519) (lf 13892837519)) (node (lf 2023575) (lf 900818892795314216) (lf 2023575) (lf 2023575)) (node (lf 4649011904371877330974) (lf 1062947927746248716) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 16980599019) (lf 8781343811501069385742) (lf 16980599019) (lf 16980599019))) (node (node (lf 761885) (lf 116559508078632) (lf 761885) (lf 761885)) (node (lf 106115557073053) (lf 7896071249239915102252) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425509) (lf 1044949474772582480) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808609) (lf 8117459189826991996954) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125906229436579) (lf 6346436651858344083484) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044949476249747592) (lf 8264979113515059462196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742763) (lf 846751500763217928) (lf 7315742763) (lf 7315742763)) (node (lf 3375485) (lf 999920069864292394) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208302727) (lf 1008913530592428078) (lf 11208302727) (lf 11208302727)) (node (lf 7449468971) (lf 8264898036627138740254) (lf 7449468971) (lf 7449468971)) (node (lf 8120967255) (lf 1117024664016584800) (lf 8120967255) (lf 8120967255)) (node (lf 2056403) (lf 1062926485121482764) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 1117015865977405536) (lf 14161207443) (lf 14161207443)) (node (lf 12416524441) (lf 954868685393625128) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161129118) (lf 1153019920428040206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 1044913185855193102) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282651873420) (lf 837765198403551278) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 8412724198492798189612) (lf 8523358271) (lf 8523358271)) (node (lf 108203214755541699262988326) (lf 1153051258992459884) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224751809) (lf 9445777885523826507802) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154452519) (lf 7084324429206577840156) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 9371972909123995729972) (lf 1794187) (lf 1794187)) (node (lf 132507057873069) (lf 9445579717244617195528) (lf 132507057873069) (lf 132507057873069)) (node (lf 105563317952576) (lf 9445669817824467091516) (lf 105563317952576) (lf 105563317952576)))) (node (node (node (lf 10268778629) (lf 131953878720570) (lf 10268778629) (lf 10268778629)) (node (lf 4295344172) (lf 963880282023968798) (lf 4295344172) (lf 4295344172)) (node (lf 14967070875) (lf 806229004821676040) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 8781541968785162420236) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 1135043458626453624) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 131955623788584) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 1062947929356861476) (lf 794717) (lf 794717)) (node (lf 139104664527069) (lf 8117504219226196017166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552459926) (lf 1116994972370796602) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 9150395804158429397038) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 5682236760618164142088) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375401) (lf 9445624768634053771300) (lf 3375401) (lf 3375401))) (node (node (lf 7046766601) (lf 900818891990007836) (lf 7046766601) (lf 7046766601)) (node (lf 16040730831) (lf 1135017070146060352) (lf 16040730831) (lf 16040730831)) (node (lf 567514583058202670) (lf 8707854069482969071624) (lf 567514583058202670) (lf 567514583058202670)) (node (lf 864776899690758172) (lf 8781641079862801956934) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1879154698) (lf 1135012668542779456) (lf 1879154698) (lf 1879154698)) (node (lf 1098979476296319140) (lf 8412490009113151242280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218709) (lf 806229005090111500) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131113) (lf 9445732841830971326476) (lf 8121131113) (lf 8121131113))) (node (node (lf 8043492070650799079562) (lf 131951865561116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311901) (lf 7084333445201925619756) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668560) (lf 1044938479656304700) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358985951) (lf 8781713106670514438158) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11208532131) (lf 16107864216) (lf 11208532131) (lf 11208532131)) (node (lf 47284235067398) (lf 1135017068938100782) (lf 47284235067398) (lf 47284235067398)) (node (lf 132506789388457) (lf 8117261021547782684680) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 9445777891021384646692) (lf 3522875) (lf 3522875))) (node (node (lf 3910916933401425756170) (lf 9298023790048298139676) (lf 3910916933401425756170) (lf 3910916933401425756170)) (node (lf 132506252353743) (lf 1135039060378615872) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 7674485122781442850828) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 109961767116830) (lf 8707908152260916215888) (lf 109961767116830) (lf 109961767116830)))))) (node (node (node (node (node (lf 286739) (lf 878300894658461736) (lf 8781650099156684619868) (lf 286739)) (node (lf 3020251173) (lf 131954818383900) (lf 3020251173) (lf 3020251173)) (node (lf 16174948553) (lf 123159531028576) (lf 16174948553) (lf 16174948553)) (node (lf 9372022478413690945710) (lf 8781289767206029213708) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11611119757) (lf 14228717763) (lf 11611119757) (lf 11611119757)) (node (lf 1515687) (lf 6641611585233067819048) (lf 1515687) (lf 1515687)) (node (lf 1008927827197329564) (lf 846775145632071692) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141303956185273) (lf 9445795892225754628108) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 237595) (lf 810734804546256926) (lf 237595) (lf 237595)) (node (lf 106115557187765) (lf 1080959579623637036) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772475619) (lf 1112510067527876678) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824383) (lf 8191093043734633545754) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078370853) (lf 1117015863091724384) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 1080987067548958766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803241) (lf 9445426594857286320136) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457381) (lf 1062952873400696874) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 109964250415148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 9298185919634883772444) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 1144040762612105318) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 8117306059743079727116) (lf 1007715) (lf 1007715))) (node (node (lf 14026924169) (lf 136353670520952) (lf 14026924169) (lf 14026924169)) (node (lf 8120639541) (lf 9297969753449839362088) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 806229005224329230) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 7674584203072756809742) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361933) (lf 810742501127651372) (lf 6241361933) (lf 6241361933)) (node (lf 139100905971869) (lf 9371810775139363586092) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079461) (lf 1153035865829670992) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889394241) (lf 8191291202118238208026) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905424130181) (lf 900812294920142876) (lf 125905424130181) (lf 125905424130181)) (node (lf 876623) (lf 1080969475765305396) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 1044909887320309768) (lf 16040943843) (lf 16040943843)) (node (lf 3383707) (lf 1153043558988234794) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 878304193998700596) (lf 13355901063) (lf 13355901063)) (node (lf 104465350049934) (lf 7895981169550786134046) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376104027) (lf 9372081019704308629600) (lf 6376104027) (lf 6376104027)) (node (lf 9224480056518695862450) (lf 8117414146134136815628) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3489890322) (lf 131956697751652) (lf 3489890322) (lf 3489890322)) (node (lf 33539064422427) (lf 9298023796645367906344) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051153) (lf 891811142845382682) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768221) (lf 8191201123528620867598) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4228112399) (lf 131953073520686) (lf 4228112399) (lf 4228112399)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 6051162634893771505672) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956250817) (lf 990882084149346340) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15503532199) (lf 1080958479038251036) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 9371810782835944980538) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823917) (lf 8707754990291166740488) (lf 132507057823917) (lf 132507057823917)) (node (lf 123155503997024) (lf 8781650081564498575420) (lf 123155503997024) (lf 123155503997024)))) (node (node (node (lf 13490266249) (lf 109964250579008) (lf 13490266249) (lf 13490266249)) (node (lf 1532083) (lf 1080987066475216926) (lf 1532083) (lf 1532083)) (node (lf 68725987057693) (lf 1112497968739041288) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 8707800028486463782924) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165338640520) (lf 756690509506084892) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504365) (lf 9298167911833444024360) (lf 33539064504365) (lf 33539064504365)) (node (lf 794705) (lf 108863664209962) (lf 794705) (lf 794705)) (node (lf 9445872513900345131196) (lf 9445669792535699652622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509813789) (lf 131954281480256) (lf 6509813789) (lf 6509813789)) (node (lf 141300197728441) (lf 900825490267832366) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404901) (lf 8117206978352254140424) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391797) (lf 8781587017975575740452) (lf 3391797) (lf 3391797))) (node (node (lf 128105521160357) (lf 9297969746852769595420) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040845519) (lf 8486511185782886891584) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 8781650052977196253192) (lf 140203907735783) (lf 140203907735783)) (node (lf 1026927927893983260) (lf 9445777909713082318918) (lf 1026927927893983260) (lf 1026927927893983260))))) (node (node (node (node (lf 1335429) (lf 1008898684836642856) (lf 8781713150650979549278) (lf 1335429)) (node (lf 33538124898341) (lf 1008922875233304604) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698586323) (lf 131955758268502) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363561) (lf 6936669403027247153164) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 351297264616030214) (lf 126457260564582) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 1466535) (lf 8412499016312405999656) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 936847138179645452) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 6936669404126758780942) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946378253) (lf 963857191877132318) (lf 1946378253) (lf 1946378253)) (node (lf 103916399665325) (lf 9150395803058917769260) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 1071965574978715718) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 1153006175592464410) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 234211372563734562) (lf 6420178592157042720796) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 8486466157489704943750) (lf 1080990366083891246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 7674584199774221926408) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539303) (lf 1153030364848504874) (lf 3539303) (lf 3539303)))) (node (node (node (lf 90169349832837) (lf 1026927928967725100) (lf 90169349832837) (lf 90169349832837)) (node (lf 103365704188044) (lf 1135039057962696732) (lf 103365704188044) (lf 103365704188044)) (node (lf 118211661586583) (lf 1144050658216755320) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 9445471633052583362572) (lf 2007251) (lf 2007251))) (node (node (lf 13959807116) (lf 1117010368419266646) (lf 13959807116) (lf 13959807116)) (node (lf 12953526453) (lf 8264979106917989695528) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 891811142040076302) (lf 122610245099679) (lf 122610245099679)) (node (lf 2072701) (lf 8781388847497343172622) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 116559776514092) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697948) (lf 131954818514988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099005867797004452) (lf 1062977067421630568) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304359002337) (lf 9445669799132769419290) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436549) (lf 1080956280014962716) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695939) (lf 1135017069340753972) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 7305757404690416893960) (lf 68726792429613) (lf 68726792429613)) (node (lf 107212853936156) (lf 8191246184813662093372) (lf 107212853936156) (lf 107212853936156)))) (node (node (node (lf 2684428294) (lf 1008913530995081268) (lf 2684428294) (lf 2684428294)) (node (lf 1071961176664227982) (lf 8486285987109820284958) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376087579) (lf 1144046262183510118) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 8781496932788888633356) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 1135033563021803622) (lf 5838725143) (lf 5838725143)) (node (lf 138001528627387) (lf 1035937876733116456) (lf 138001528627387) (lf 138001528627387)) (node (lf 8657838175) (lf 98417296883748) (lf 8657838175) (lf 8657838175)) (node (lf 139105067049149) (lf 9445579720543152078862) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 105014032031887) (lf 131953476173876) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 1144046258291195948) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 7674476113383164837896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171700928) (lf 7305757420083579682852) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 9150593969139103825978) (lf 7449731143) (lf 7449731143)) (node (lf 1080994218402152620) (lf 8191291192222633558024) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 136352529318008) (lf 8560226107782356140102) (lf 136352529318008) (lf 136352529318008)))) (node (node (node (lf 122891) (lf 1008913531800387648) (lf 122891) (lf 122891)) (node (lf 4094074917) (lf 6420241649148895789096) (lf 4094074917) (lf 4094074917)) (node (lf 68175962783772) (lf 1044933528968298504) (lf 68175962783772) (lf 68175962783772)) (node (lf 974951) (lf 8560280119092047478796) (lf 974951) (lf 974951))) (node (node (lf 3320549056651515281418) (lf 837755302798901276) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 68723570860077) (lf 9371972902526925963304) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490653) (lf 120958292295722) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872510601273245884) (lf 8781641049076476379150) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6442696732) (lf 123158725328992) (lf 6442696732) (lf 6442696732)) (node (lf 140750441922748) (lf 9298023799943902789678) (lf 140750441922748) (lf 140750441922748)) (node (lf 136905372803303) (lf 8781289765007005958152) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 8781641061171104284708) (lf 3359031) (lf 3359031))) (node (node (lf 1044936279962468516) (lf 8486340029205837201436) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6443114574) (lf 9371954901322555981888) (lf 6443114574) (lf 6443114574)) (node (lf 132507191861423) (lf 9445795890026731372552) (lf 132507191861423) (lf 132507191861423)) (node (lf 1135014318951071772) (lf 8707854109065387671632) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1335431) (lf 1116999921246863400) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 8412724189696705167388) (lf 4094009381) (lf 4094009381)) (node (lf 14698569875) (lf 1135030264822464608) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 8191048000041778364428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671480967) (lf 138551888011388) (lf 10671480967) (lf 10671480967)) (node (lf 2023615) (lf 9371729708147047514152) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 999897532962947084) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615675) (lf 8191048001141289992206) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 837761899868667944) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138605) (lf 9150422824656682041388) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315693605) (lf 1112510068198965328) (lf 7315693605) (lf 7315693605)) (node (lf 70927023841401) (lf 8191201130125690634266) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125905424130211) (lf 8264852999531353325596) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035209) (lf 9298276001523035996206) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 8707601867903835865096) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3449251) (lf 1062963868517138474) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 109962840858670) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 6641584558137745408030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108003719927611542) (lf 138554572963964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023635) (lf 990868890009813004) (lf 2023635) (lf 2023635))) (node (node (lf 188435) (lf 131956428857440) (lf 188435) (lf 188435)) (node (lf 12953526441) (lf 9297996775047603634216) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194702) (lf 1044933529370951694) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 936826793187688462) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120956816408716) (lf 1116987275789402156) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592315) (lf 1008922876307046444) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 1153057309863182440) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358904001) (lf 8560289133987883630618) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8412526037914533249156) (lf 6420241642551826022428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794243) (lf 9298167918430513791028) (lf 1794243) (lf 1794243)) (node (lf 68177036607532) (lf 8560136001704948105224) (lf 68177036607532) (lf 68177036607532)) (node (lf 107214464548916) (lf 8560226102284798001212) (lf 107214464548916) (lf 107214464548916)))) (node (node (node (lf 10268778631) (lf 1135014320561684532) (lf 10268778631) (lf 10268778631)) (node (lf 4362444841) (lf 900822190659158046) (lf 4362444841) (lf 4362444841)) (node (lf 14832853147) (lf 806221308240166920) (lf 14832853147) (lf 14832853147)) (node (lf 16712114405) (lf 8191246158425383026700) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 138554572824700) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 1144024267790204968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838175) (lf 990890335318802468) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653533) (lf 8560181040999756775438) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592719) (lf 1008908581313708090) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 6862999539014284247086) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8707493781512778776584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482761497348356702400) (lf 7674737337554715590692) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 2751766537) (lf 1080959578549895196) (lf 2751766537) (lf 2751766537)) (node (lf 7449731087) (lf 1008916280579457088) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 9445669789237164769288) (lf 1957999) (lf 1957999)) (node (lf 878294296783290396) (lf 8191345269503022563398) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 1171595) (lf 131954483134528) (lf 1171595) (lf 1171595)) (node (lf 846777897163571364) (lf 900814494748737576) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709890977949) (lf 1153019920025387016) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023655) (lf 8560289126291302236172) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 963856092365504540) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 9298275998224501112872) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095056) (lf 130853897093162) (lf 123709958095056) (lf 123709958095056)) (node (lf 115457138711704186634616894) (lf 9445732842930482954254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6442975260) (lf 139651399745662) (lf 6442975260) (lf 6442975260)) (node (lf 1728707) (lf 1035937877135769646) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 6936669400828223897608) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359035) (lf 9445732855025110859812) (lf 3359035) (lf 3359035))) (node (node (lf 32438747504683) (lf 954868684588318748) (lf 32438747504683) (lf 32438747504683)) (node (lf 6443114574) (lf 9298194946625347829824) (lf 6443114574) (lf 6443114574)) (node (lf 140203773452495) (lf 639588115719241740) (lf 140203773452495) (lf 140203773452495)) (node (lf 878297595452440606) (lf 8707863116264642429008) (lf 878297595452440606) (lf 878297595452440606))))) (node (node (node (node (lf 1597579) (lf 878304193461829676) (lf 1597579) (lf 1597579)) (node (lf 7315365933) (lf 9371954881531346681884) (lf 7315365933) (lf 7315365933)) (node (lf 134155184283858) (lf 1117018065336205412) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011731837136) (lf 9445426597056309575692) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13892968591) (lf 123159530987616) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361316282518) (lf 8264952085320225423400) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 4649011904371608895518) (lf 1112518859728715788) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 16980599003) (lf 9445426598155821203470) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878285) (lf 1008898685709058088) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472877) (lf 8265006130714777223212) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681061) (lf 1112516665268830288) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808577) (lf 8191246166121964421146) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517413531813) (lf 6420223628153316507676) (lf 99517413531813) (lf 99517413531813)) (node (lf 127556839325832) (lf 9297996781644673400884) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960491) (lf 891787497708011528) (lf 7449960491) (lf 7449960491)) (node (lf 3391869) (lf 1071977664975962154) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355786375) (lf 131953073414190) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 9150341752166807830558) (lf 7449468943) (lf 7449468943)) (node (lf 786518) (lf 1135039062526099552) (lf 786518) (lf 786518)) (node (lf 2056371) (lf 1071933684510441484) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 1135030260728823904) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 8265006128515753967656) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918370892693662) (lf 1153057303823384590) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672121417788) (lf 1071934784022069262) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120958896808076) (lf 864786796167823406) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228341807) (lf 8486511174787770613804) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777123) (lf 1153052358504087662) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224686305) (lf 8781713113267584204826) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6912548903) (lf 900814493943431196) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 8265006138411358617658) (lf 1925259) (lf 1925259)) (node (lf 139104127639781) (lf 7674737322161552801800) (lf 139104127639781) (lf 139104127639781)) (node (lf 107215269855296) (lf 8191345264005464424508) (lf 107215269855296) (lf 107215269855296)))) (node (node (node (lf 11342520453) (lf 131954483085370) (lf 11342520453) (lf 11342520453)) (node (lf 4295327784) (lf 1008916278297755678) (lf 4295327784) (lf 4295327784)) (node (lf 14698569883) (lf 806234502379896840) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 9445624755439914237964) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 1144050654123114616) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 1117009267095699496) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 1071955128611618852) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527037) (lf 8191291195521168441358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459918) (lf 1135009370880311354) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532541) (lf 9297969756748374245422) (lf 532541) (lf 532541)) (node (lf 66527500754985) (lf 6051171642093026263048) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408169) (lf 8117504231320823922724) (lf 3408169) (lf 3408169))) (node (node (lf 89464347826474012186542088) (lf 7896017197248293535772) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14027448463) (lf 1144024269400817728) (lf 14027448463) (lf 14027448463)) (node (lf 4649079464414407147566) (lf 8781641045777941495816) (lf 4649079464414407147566) (lf 4649079464414407147566)) (node (lf 878307490923020316) (lf 9445723866517553774662) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 2952896522) (lf 1135014321366990912) (lf 2952896522) (lf 2952896522)) (node (lf 1098981675319574692) (lf 1080958479843557416) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709890928797) (lf 1112473779751305228) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034793) (lf 8707908114877520871436) (lf 8658034793) (lf 8658034793))) (node (node (lf 8043618172539944263818) (lf 1116978479696379932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33538661785629) (lf 900815594528817196) (lf 33538661785629) (lf 33538661785629)) (node (lf 140752589652176) (lf 1071960077420576828) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304358887647) (lf 9445795893325266255886) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15235063971) (lf 136353670168696) (lf 15235063971) (lf 15235063971)) (node (lf 56080328089606) (lf 1144024268192858158) (lf 56080328089606) (lf 56080328089606)) (node (lf 136904835899593) (lf 8191047997842755108872) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 891816085010481194) (lf 3547567) (lf 3547567))) (node (node (lf 3910970977696533012490) (lf 116561655595036) (lf 3910970977696533012490) (lf 3910970977696533012490)) (node (lf 15101206735) (lf 1144046259633373248) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762366017710) (lf 8117206980551277395980) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 109964250300446) (lf 9445777915210640457808) (lf 109964250300446) (lf 109964250300446)))))) (node (node (node (node (node (lf 1106053) (lf 878307491728326696) (lf 9445732885811436437596) (lf 1106053)) (node (lf 4094009387) (lf 1117002669220626460) (lf 4094009387) (lf 4094009387)) (node (lf 16175079633) (lf 16107864264) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 9445372553860781031436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293049477) (lf 117661167542358) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515671) (lf 7084333443002902364200) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520860) (lf 1112492471449255948) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153058410315284712) (lf 9445804899425009385484) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378253) (lf 864778000074801182) (lf 1946378253) (lf 1946378253)) (node (lf 106115557187757) (lf 6862999537914772619308) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504007331) (lf 1112511167039520838) (lf 15504007331) (lf 15504007331)) (node (lf 140203773386943) (lf 8560027925209495666714) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528357437477) (lf 131956697399396) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 9150593962542034059310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789159081) (lf 738665108498317320) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359079) (lf 936857579513495594) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 116561320181804) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 1080990364875931676) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054855) (lf 136355549610104) (lf 6376054855) (lf 6376054855)) (node (lf 2023669) (lf 8191093036038052151308) (lf 2023669) (lf 2023669))) (node (node (lf 14026907785) (lf 138552693776508) (lf 14026907785) (lf 14026907785)) (node (lf 4362543145) (lf 9371756729744811786280) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 806234502782550030) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846250171) (lf 8117306060842591354894) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241624093) (lf 837764098891923500) (lf 6241624093) (lf 6241624093)) (node (lf 139100905906333) (lf 1008916279237279788) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008067021611234) (lf 1153057308252569680) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 8560226083593100328986) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 99517413499013) (lf 8264898035527627112476) (lf 99517413499013) (lf 99517413499013)) (node (lf 647179) (lf 9150449850652492824628) (lf 647179) (lf 647179)) (node (lf 16846282987) (lf 1062924286098227208) (lf 16846282987) (lf 16846282987)) (node (lf 3408255) (lf 1153049056546455594) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13356032135) (lf 878307492533633076) (lf 13356032135) (lf 13356032135)) (node (lf 130854635823270) (lf 8264916051025648255006) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869907) (lf 1080990369707769956) (lf 6241869907) (lf 6241869907)) (node (lf 2007157) (lf 8191201122429109239820) (lf 2007157) (lf 2007157))) (node (node (lf 426012) (lf 1117018065000661092) (lf 426012) (lf 426012)) (node (lf 94905178124558541550665770) (lf 9371810772940340330536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329693) (lf 1112497969947000858) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768189) (lf 8560136005003482988558) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6375596047) (lf 837768496938434612) (lf 6375596047) (lf 6375596047)) (node (lf 12953575611) (lf 1080989266438029356) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 630578717441228808) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956119745) (lf 999889283538305060) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11745419427) (lf 9150359765465805717532) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 1135017069743407162) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091565) (lf 8781541966586139164680) (lf 139104396091565) (lf 139104396091565)) (node (lf 123158389784672) (lf 8781695117560772362300) (lf 123158389784672) (lf 123158389784672)))) (node (node (node (lf 110512261243017) (lf 116561320345664) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466531) (lf 1080989265498505246) (lf 1466531) (lf 1466531)) (node (lf 68176164135002) (lf 936847137911209992) (lf 68176164135002) (lf 68176164135002)) (node (lf 9298276040562678857908) (lf 8781587004781436207116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101165338640520) (lf 774704908015599644) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504349) (lf 9371954888128416448552) (lf 33539064504349) (lf 33539064504349)) (node (lf 1056865) (lf 135802974158890) (lf 1056865) (lf 1056865)) (node (lf 9445872513900345000124) (lf 8191345238716696985614) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6510092319) (lf 1135012669415194688) (lf 6510092319) (lf 6510092319)) (node (lf 106115624304824) (lf 8265006131814288850990) (lf 106115624304824) (lf 106115624304824)) (node (lf 136904835916005) (lf 8190993954647226564616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 9445669804630327558180) (lf 3424565) (lf 3424565))) (node (node (lf 128104447385737) (lf 7084387479601361141788) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972559) (lf 1080987068756918336) (lf 14966972559) (lf 14966972559)) (node (lf 132507192058031) (lf 8707908112678497615880) (lf 132507192058031) (lf 132507192058031)) (node (lf 131951865454620) (lf 9445795924111591833670) (lf 131951865454620) (lf 131951865454620))))) (node (node (node (node (lf 1597573) (lf 1008913530189774888) (lf 9445804944504986124382) (lf 1597573)) (node (lf 24741897609229) (lf 1135023664799907868) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1144031966519083094) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 7305604284502109274124) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 351306060709052422) (lf 16107765899) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 1466519) (lf 8486285992607378423848) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 1112503466565697548) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315186360) (lf 7305604285601620901902) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4093878299) (lf 1008893188150919198) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665309) (lf 9297969755648862617644) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315726437) (lf 1153030368271532102) (lf 7315726437) (lf 7315726437)) (node (lf 9445881518900173848766) (lf 7305757414586021543962) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 450384154677518370) (lf 7084261378811794538524) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 128107132035271) (lf 9150620984139798331438) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 8117306057544056471560) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3482023) (lf 990906273405468714) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 131954482970668) (lf 1105927) (lf 1105927)) (node (lf 129754989961380) (lf 9298275991627431346204) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976533143) (lf 1144052857240010876) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 846753699786473484) (lf 2007219) (lf 2007219))) (node (node (lf 13959807112) (lf 1135024766928781398) (lf 13959807112) (lf 13959807112)) (node (lf 12416622761) (lf 8412553059507934543912) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 1112497969141694478) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492573) (lf 9445471634152094990350) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730843) (lf 963864888458526764) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 1117002670294368300) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008066820260004) (lf 1071984266676387944) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002305) (lf 8191345245313766752282) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6641602578041397330052) (lf 9150341751067296202780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 1144024268595511348) (lf 1794255) (lf 1794255)) (node (lf 68177036656740) (lf 7674692286165279014920) (lf 68177036656740) (lf 68177036656740)) (node (lf 86871620280350) (lf 8560181066288524214332) (lf 86871620280350) (lf 86871620280350)))) (node (node (node (lf 73734) (lf 1026927929504596020) (lf 73734) (lf 73734)) (node (lf 3154485289) (lf 1080959578684112926) (lf 3154485289) (lf 3154485289)) (node (lf 14967087323) (lf 1135043461646352504) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 9445579719443640451084) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893331) (lf 136355549110392) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 131954818482216) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 846775147242684452) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 7674737325460087685134) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218076303) (lf 864793393237590074) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 9298276000423524368428) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 8117197971152999383048) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171569856) (lf 7674692301558441803812) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15503515783) (lf 900815593455075356) (lf 15503515783) (lf 15503515783)) (node (lf 5302181903) (lf 9298167921729048674362) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399415980) (lf 8560226073697495678984) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 138551552573564) (lf 8707800060372300988486) (lf 138551552573564) (lf 138551552573564)))) (node (node (node (lf 221195) (lf 1026927930309902400) (lf 221195) (lf 221195)) (node (lf 93091568025198314593337380) (lf 6641602578033813061672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68176164134940) (lf 1112516660436992008) (lf 68176164134940) (lf 68176164134940)) (node (lf 974935) (lf 8707854071681992327180) (lf 974935) (lf 974935))) (node (node (lf 3320675158540660465674) (lf 864776900563173404) (lf 3320675158540660465674) (lf 3320675158540660465674)) (node (lf 68723570860061) (lf 1080990365681238056) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490641) (lf 122057803939882) (lf 141302345490641) (lf 141302345490641)) (node (lf 2089087) (lf 9445723835731228196878) (lf 2089087) (lf 2089087))) (node (node (lf 52780853346332) (lf 125357748584548) (lf 52780853346332) (lf 52780853346332)) (node (lf 140750441922744) (lf 116561655742510) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789404873) (lf 9445372551661757775880) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 9445723847825856102436) (lf 3424567) (lf 3424567))) (node (node (lf 1044928033423917192) (lf 1080966175619760156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6443114574) (lf 1080989267780206656) (lf 6443114574) (lf 6443114574)) (node (lf 140203773485287) (lf 9445804897225986129928) (lf 140203773485287) (lf 140203773485287)) (node (lf 878294296917508126) (lf 8781641085360360095824) (lf 878294296917508126) (lf 878294296917508126))))) (node (node (node (node (lf 1597575) (lf 1135014319756378152) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 1080987066340999196) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 1144037464077221984) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347153) (lf 8559982881516640485388) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745222791) (lf 138551888470140) (lf 11745222791) (lf 11745222791)) (node (lf 1368215) (lf 6862999535715749363752) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1044933529236733964) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833403) (lf 8559982882616152113166) (lf 8523833403) (lf 8523833403))) (node (node (lf 237581) (lf 864783497632940072) (lf 237581) (lf 237581)) (node (lf 106115557138589) (lf 9297996777246626889772) (lf 106115557138589) (lf 106115557138589)) (node (lf 107598678076773038304280612) (lf 999913478498795600) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841377) (lf 8560136011600552755226) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 99517413499043) (lf 1080950782456741916) (lf 99517413499043) (lf 99517413499043)) (node (lf 127557309112518) (lf 7084387492795500675124) (lf 127557309112518) (lf 127557309112518)) (node (lf 1925227) (lf 8781388844198808289288) (lf 1925227) (lf 1925227)) (node (lf 3473785) (lf 1071971067906097194) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9597689991) (lf 109964250431534) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 6862945487022662680606) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 1080987070233313366) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023603) (lf 999876089398771724) (lf 2023603) (lf 2023603))) (node (node (lf 221203) (lf 131956429316192) (lf 221203) (lf 221203)) (node (lf 12953526425) (lf 9371783751342576058408) (lf 12953526425) (lf 12953526425)) (node (lf 8265145767599913156766) (lf 1062947927880466446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419804) (lf 990869989521440782) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120958896808090) (lf 1135001674298916908) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592303) (lf 8265105209906579554348) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798918) (lf 1071986465699643500) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304224751857) (lf 8707863086577828479002) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925315) (lf 9150611980239078457396) (lf 1925315) (lf 1925315)) (node (lf 132507057873125) (lf 8707709954294892953608) (lf 132507057873125) (lf 132507057873125)) (node (lf 102264783069242) (lf 8707800054874742849596) (lf 102264783069242) (lf 102264783069242)))) (node (node (node (lf 11342520455) (lf 878307492936286266) (lf 11342520455) (lf 11342520455)) (node (lf 35187459457064) (lf 8412553054010376405022) (lf 35187459457064) (lf 35187459457064)) (node (lf 14967070931) (lf 1112466082901360648) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 8560181039900245147660) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 139654084452478) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 963886879764824104) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321745) (lf 1044933530847346724) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653501) (lf 8707754993589701623822) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771350710796430) (lf 1035930179077980218) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 7084360467899201519662) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8781280757807751200776) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 8117459195324550135844) (lf 3547567) (lf 3547567))) (node (node (lf 7046766629) (lf 6862999529118679597084) (lf 7046766629) (lf 7046766629)) (node (lf 14027448519) (lf 131954818678848) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291503) (lf 8191345235418162102280) (lf 69826438291503) (lf 69826438291503)) (node (lf 878300893853155356) (lf 8560280150977884684358) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759972) (lf 954857690277183528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766869) (lf 806222408020246540) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023639) (lf 8707863078881247084556) (lf 2023639) (lf 2023639))) (node (node (lf 120407194837147) (lf 1008892088639291420) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221912093) (lf 9372062974519473537064) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589668572) (lf 891816092325429308) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457101795695841518534718) (lf 8707908115977032499214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1335331) (lf 117661972496470) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 131954818531374) (lf 1859779) (lf 1859779)) (node (lf 136905372803301) (lf 7305604282303086018568) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 8707908128071660404772) (lf 3391803) (lf 3391803))) (node (node (lf 58827831877675) (lf 8265006121918684200988) (lf 58827831877675) (lf 58827831877675)) (node (lf 786513) (lf 9371981922920320254016) (lf 786513) (lf 786513)) (node (lf 140203773452463) (lf 6936615359831718608908) (lf 140203773452463) (lf 140203773452463)) (node (lf 864777999202385950) (lf 8781650092559614853200) (lf 864777999202385950) (lf 864777999202385950))))) (node (node (node (node (lf 1335443) (lf 864785695783780396) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 8486529180390187106332) (lf 7315234829) (lf 7315234829)) (node (lf 16376307922) (lf 1144039663100477540) (lf 16376307922) (lf 16376307922)) (node (lf 1153054011731804368) (lf 738667307521572876) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7600842271574514024582) (lf 125358554243172) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515577) (lf 8412526037910170271784) (lf 1515577) (lf 1515577)) (node (lf 123710025195735) (lf 1071955127001006092) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980598971) (lf 738668407033200654) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361933) (lf 1026913084218572840) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472861) (lf 1080969475228434476) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081112293) (lf 1062963873282097232) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 8560181047596826542106) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 95119098552453) (lf 6641584557038233780252) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044949476249747592) (lf 7896071253637961613364) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 936823494652805128) (lf 16040960235) (lf 16040960235)) (node (lf 3416479) (lf 1153042459476590634) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 131954482987054) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 6420241643651337650206) (lf 61026049810447) (lf 61026049810447)) (node (lf 983126) (lf 1144046261780856928) (lf 983126) (lf 983126)) (node (lf 1859795) (lf 1152998479011069964) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618670227) (lf 1135030264486920288) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622809) (lf 8412580081105698816040) (lf 16711622809) (lf 16711622809)) (node (lf 9371950412022486253726) (lf 806234503587856410) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852565098911132447113276) (lf 7305757407988951777294) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 109962840965166) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 1080987067414741036) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643271) (lf 1153057310265835630) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224686273) (lf 9445804907121590779930) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6912598055) (lf 954857689471877148) (lf 6912598055) (lf 6912598055)) (node (lf 1053962173398139018) (lf 1080969476167958586) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 130307900350637) (lf 8117459179931387346952) (lf 130307900350637) (lf 130307900350637)) (node (lf 13423370392) (lf 8560280145480326545468) (lf 13423370392) (lf 13423370392)))) (node (node (node (lf 13490004101) (lf 1116999922454822970) (lf 13490004101) (lf 13490004101)) (node (lf 434227) (lf 1144024267119116318) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 98415417835528) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 8117504218126684389388) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 1144050657881211000) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026797) (lf 8412724196293774934056) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321745) (lf 1153019921904435236) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 8560226076996030562318) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581552427150) (lf 109964048924736) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8657575997) (lf 7084387489496965791790) (lf 8657575997) (lf 8657575997)) (node (lf 66527500738601) (lf 639585916695986184) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457321) (lf 8191291207615796346916) (lf 3457321) (lf 3457321))) (node (node (lf 92919941079177) (lf 8264952078723155656732) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 1008922877649223744) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 9445723832432693313544) (lf 132507192090855) (lf 132507192090855)) (node (lf 109961632899100) (lf 8560289158177139441734) (lf 109961632899100) (lf 109961632899100)))) (node (node (node (lf 24191134965770) (lf 1144019867797536832) (lf 24191134965770) (lf 24191134965770)) (node (lf 93696104730989123072213014) (lf 9150359772062875484200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 806234502648332300) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 8781695091172493295628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 1134992878205894684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 954858790057263148) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 936857586157355078) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 9445804900524521013262) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15235080355) (lf 1026943870544150624) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 1008922876441264174) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 8559982879317617229832) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408215) (lf 936852081955274794) (lf 3408215) (lf 3408215))) (node (node (lf 3910970976596954202122) (lf 963880281889751068) (lf 3910970976596954202122) (lf 3910970976596954202122)) (node (lf 16174948559) (lf 9298276011418640646208) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 8190993956846249820172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 131954482855966) (lf 8781713142954398154832) (lf 131954482855966) (lf 131954482855966)))))))
set_option maxRecDepth 524288 in
private def p34164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df43b9515d856a0d9a8adc5950b2614042aa51598d021d528abc0e111dd45560708928a2a700a40f381b8a2a321d48a7c40510c93c4e7898e0d02163912789c107023e3c4a8a3c21f228d45360d081eea2970dd41df4f85843e08247c251498066013a8a3c20b1c5d40861329020a28b21b4440871b10f1450e1d1846ca283113c242513f8d461c3289ecaf515ca1c6c57c513b8506091a89cc6ff04861802897c34b225e057a16ac26506a20b5289bc11d021204847095135900620841298818a267439425c513184ca0b52897c28706cd44b635886b51ddd44ae02580a8886b19dc1ba8434a2530a14123512786ba096a892c0a11b5d448e0ed9030a24304240908f22a23f00540d9511d8212384288dc4db08d14466203840317ad445e267816ca22b0d8c2738174a227005c1df5111a0320adc887c29306cd0e9e1d38487020601fa886c4cf1639442e0708932a213133c4c150998cee4262883c7510e960ae41b351058c1e10224a7c4b50cee036c21a494992920ba44a751038386091a880c1db00a50b4e13282d2a1ff186420450978cee425a870c07521c143f61ae81709fa33f847e883d11f953f861e383c51fc1030605b80c0a1f700841df50f98e0e12ea87bc61121eb1bf430050f38d3e0b4a878c3770c8943be55a82dd154943b615b8366a1d7131c23550e9856a0da2873c3eb0161439633b8434a1c713941fb50e1813e437e01b80b0a1b7113c37e90daa1bb113c86dc4ed0975436626e83f6a1af197437250d589c60fda869c0851645434633b8673097d433e33b867309691b4e14686410a9d1b1e36386d30c8943361228604a19709a41338024a18f431c864d0c90996135c80350c9a18e3fc42618ff8a18f133427184d91fd1006600c800b011107061b99023053a0e241c581c107660f7c012841308654316035811700f5430e0de819ea183137c1fb44bd8576039a25cc4bd075e12e285fc3b1077212da85ec5e90bc20efa46cc0d908651db633983530ed91c36339870c91a70c4c34f86e49173098c158827885a30994168487791a6233a0aec87702ba236445c42d186a20b42345c6710d15414e33890528d1f19c415c85830d1d42ee338868ea17309140e685faa05b19c4816508580e601d484250b7857e40b285ac3b3081201cc03a806301511f1603b80750696036c0ab47af8f8a1ebc3dd50b38b0a428a858c34d0e6a0dba857c0d101c5420603a834921010b2613080eb059142b613082c8a15701dc03a90a9850e0a0c0ab47a58506038a3d1c7a50f45429e03990a580ea02b2850c6710cae1a2c15f90a090ef057443b50a38ce20af434450a18012004432b86870d160e5415e8068a13f11340a480eca13b0a4c1b7509b8cae4192829c58920a5426606d9097881610d284ac29702ad1d9e3ca87668eeb1e943ba47af82ce1eba849c355048942462b8908f838a1542846c5190c8941b633882bd20d9422e338857f0d1141f6338906c91bb19c415e86530b0a1a2245ac63b0dcd21fe1ab85fe90e722d4467872710e51dae46e907d10fd1d5e3ab876aa11319cc34c8708a10f01d403980a8a10b101c056508384c60c64156865f04f1234e469872310e51d7e3c7875ea1030dbc14282449183099435282d890ff21fc39388c0a0ff196c373427d84c609f283ec71b0e3a21aa83dc579080a188283cc263055a09e245ec5c5036921ee3b2879282bb057445e872310d50576390872710f505660ac829302b91b8e32d85c30a4e18e437150778cbe1b9a3c5c78f0f1541d6338865520e20a1434450738ce219641598688a0e314042a847658f3e1d923b6c6a50e191d663ac876d04fd1e1e3d28786a0df07342f38552a0db194c344506b8cc609ea834c2650ce61a94322427784c609da13dc26304f50cf619e81f520cf1a54163c261058d236639288d884971a64385424984920a4412541d182f60742832c40b083d1bb622a80fa84eb098c13a46e98dda18a4374506393462a641738aa8a0c3099434f82d6a0bf19dc06a840b086514c6338865512f914ae13282d086e319d40e485070a9d03a6295862b0a610386074828701c10db61b8828306d941765638abd0e362b0a627cbf9189e1c64628505b8cc2149a82cc29106d1415e15c868e87130dcc1c450558ce2414e15e868e91bb237445c871f10ed07ce0f982930e1d108e33b85e1077e104425586a308660a4c386441b883618b421150518c5218ec20c504f85760354073504d8dfa13bc30083b9096907ce33984330c761c220f7c1ef050a07ca4bec2bd0d1925de4bb897c95bb0afc3474ad795ba2b6421d8ad692ef25e421d8976a0970734280854ea0931954343504781b612c41ac84330c761c32822c21700f907ee03881faa087143c2d850418b3e0efa81fc4570c8940f6305903b8b3e173281cc23d011d40de22d83be80fb01ac03e50358c2a1732819c1d5206300cc028502f8b3a08ec0fd502d8ca61a2a047c06d011d40ae0eb8513031d40a615b836ea04f09fc3b187a50ed9409601a808ea04719d40e2829ca0430d4c35282d4a03f0fa404f501d832a069401240678576035421a901301ca0f7c01e80670711406e15b80e2a0330adc07350178ce617dc625c1cd0aa92bc6625855b15e140560e2854e846b021411a501381aa10ca0cfc4ff0a7106460c8819f0049) (ReplayFast.packedGroup 6 0x3fa93bc1431319491e10c9246a4eb082c92052738a021912938c59b041616c2937c035079e01ea936c3a9223549ae14b815ea4d306a413b52678dfa17ea931c2390121497e12489d0a49b08f404852238b36082c0fd52078b3607ea8b9c0ff240e03ea87bc1e7036943ce721925f01423b0487b8fa924c643cc7d891a11f66116c1ef84db018611bc220843d000210940b68175027e1c8c81c8fbb244612fa879d1731f660f4c0a390f2a2e7497c7218027025a0224101845521ee3ea41b9807322e60efc2cb8f7f018608e400281faa0730f5481c50f79c86497c87b924ca4cb0a9433f5263a4323c42930c297048d48ee101923aa45f0534917525f9b5e496e92d80c2a4bb121c242865d0d36191292dc001009d492e02183e3249603f292cc0b701d9495e352835386a61c2a92ac45502be0d4407f52538f061ae2928c13f06b605ba8c5c0352315493e82885a8a49b0284760524b8d4e48f404f52498392141c0c052478a2a490a922c0db086d490e2cc85b0a483166c8214e43a18a390a91fc3d1075512662268143093148f61a782d2a4771e747bf415382a6055414e52398826439291bc25314f148d637e813f097d48ce1f383bea4630efc07f922f8d4e0b4a916c44f090548ae0cd8024a4530a0c0ad40ed8286113407652278b3a07ea912c03f00820a728c5c3cd2315458e0a69162a4471bf47dc522188960504076521f8166030a90ec015036948061b99200a437011c14e521787a6485a90cc0b70185485e0a3807aa42b0d44169521386ee4772908c08b0159483e01a83cf241b050403d520b847e0242904c59f206f01dc81b520786a21e52902c1d9206144e61f09138a40708a40158088a403167c8b551e98cb247a28ffc3d3029202428fec5a323f7168432251f98b9e0efc35691f7888611b28fac66304f947ce0d781b30a4a09e28f8c37d046e14cc2ff51ef884e0dea8cac59d02f246528f6d1610c8a168c1df51e380ea0fa4303859f0a42478a8f5c63f086546162cf83e10c0e46128eac3d323a947a6159868aa3cf007c0d951e5856609e28f1c51b23b947862de83bea3bf117432251dd8b96476e36d914b8d9245848a58644a3b30d3c3ca51d7824a01aa8eac14900f5474e3678644a3a31b542e551cf8006023a8e6c7110ea1472e3aa87530d321c428e4c3530d4a1c42846c51f2119471e280854ea38b08e481251c38e521b9a8e0c3b10b9946fe356846ca37b102c219519987aa46628ddc59f0c0e17328dcc1db00a146de33288b8a36b112c07840df885e037a8d0c445234146ce1a79130a363197437351af881e02fa8d6c6fd096946ae05b91a9822203b28d3c17903f546962a08384a347112c1d551a1898611a281bc3e5206d467e01e8024a33b1abc2d9519b8472023a8ccc0312071465e1dc85fa8a3705f428d5195847e07ea3d4c17b00491dee3bd87a8a32716cc1d4846aa323049403f518f8896463605b80f0a31714d41be51898062013a8c3c42721f146162a085fea30700c403d5181843e01f28bfc3e1070d146e28d853d0a1545f6018808ea2f70f8c021809ea2f3018c1c350f3a1e602428bbc59b047207f28bac6a506a60b4a8b9c3e507be3ee47d49171847a40927f0c1491fc245be000807aa28f166411e85daa27315041c450f9806a0dea87bd02521e708e47bf44238bd2108a033c40b00cd436e1e183f0a18708748a3504d87ca413285bc3e92271427e1f290f6a05f0f9487c4fe180de427a7e8c66d21851e7e332841e83e719cc0f941f980e207e20ffc07103fd067e336819e8a7719b429d45378cda14da29cc66d0a710806038820083fb01c40fe479d80e240ba214c66f085119fe334867e8deb19ac37a46f78cd61bda379c66b0de503c603780f081df01bc077426f8ab2309a076c06f01d9024603680908127097c137408d80da024a03dc06d011901ae035807a80ff01ac03f479584ca43ca3c7cfd107863f823bec3e521b51dee3be877a8ec31df43b0476f8f2a1dba3c2c78f0f091e0e3cf879c8eef1e7c3c147718f3e1dda13fc77104fd1dbe3b7827ea12301dc03a8158a04b0f3c0369024a11f19c485b468f8e8a1a3a845c675211d41d633a909091b3104c46c424b8ce6092a838c2bd211541be33a906e8acf159c83a50578cea41c2376c0770dd9411e339904695bb19c456e50498ce24122825c67120ad25f6338897ca03f19d482540fd80ee03f207cc07701f103fe03b80fe820301dc080438d86e60e321c2c3730709405603a901e813f01d404f47098ce61c2216cc26505b10b5e13282d68e2319cc388470b8ce61c2a07dc07701f5105e1ba8416811301cc044468d8ce21a32344c6710d111a1e33886868e1f19cc38740bf84d202fa13cc26304f1154633a8550989719d462545558cea15522a6c6750a99404e33a90148a9f19d42a745538cea154a1c5c37307150e1e1b983868a170ddc285418184ce0602369c677202510c633b8430887319dc21c44338cee10ca21bc677086d18de31b86d291bb1cdc46e45318afe14c28b6c06b021a01fa8b5c3e1077d45862299160a2d30ebc24251678de2176a01cc03900760a728b2c5990bb506e626d81748363079414e400d837200340d8516382960a728b0c4510c890136001804ca2bf133c87e4fd19fa20f2c1e68ff6a23b047488e477384fe)) (q (ReplayFast.packedGroup 6 0x40b29e0c77521594efe3298686a77b1c6437ac6930de94eee1a782d8a7730d3c30053b7803600248f4905503694d860859360a76b05243f940f183fa07e41d4800501e14ece35d93b18f061e4a9d7c66520c94eb61578663034609ea89cc38f22714eae32c93aa8f5f42443d753ab85661a329d4c2b30cb209da8f8c3cf23e14e9e0bc818ca74b199483c53a38f461d6a9d0c34f0a554e7e37085cea73b1ca4816539b880e2dc29ccc1c503d94e5e18d836ca72b00a413881e3035d4e4e12c82a704b54e4610a9126a71f04c49ba538d825a02229c5c1790f394e2602580b0a70f1b7c322537d889e0f649be538588ae12d29c1c4e106c605d29c0c04300494dfe13881e5035d4df627584baa6f7043c9bcc14106ba05aa9bac02b26e94dde1ae812103714dd61128088a6e70a5c0f55371856209d29b7c18100494db62ce85d8a6d71c7c5ec511f800e447a9b4c01506e20e229b3c3d707224d9601e8388a6c714042a649dd884e27729b0c14102e14d7e1578274a6bb048487e535b808644e29acc1df02f606ba9abc5250a3a19129aac4c525b94d4e1d083d707390986130833f0ee54d460de84ff0a754d3e18e86e8a69b0fa40218547071143ee03b845f059e43ea87cc3cf21f14d2e292851d22c14d26104807ca68f167c945913f077d4d162908229237547c601a91f1011d4d0e0d9800d02fa09cc322534186ba09728d4c44b235143e601a90f900f61094960533f877216e4244533d80660df299dc0e112e14ce63508c22a66f102c99ac0db08654cce3158420a66314842e9532f817a105a996c4ef0c2e1022995c6d70ba54ca622784ed1efd486e022921aa49704b492544bd80c212f2993c14f02014c961628b10936f09b410a89b6a6470b144f543f589c60fd2725d0c51c954c8603180e0a63f27ac4fb82dd13bd4c76042823286d70d341b5516b86e645aa98dc26d11d54c66083806aa62f010c1f18386a34b0f848d2436b856e0daa98ac0d521c94c4e149828301cd0ff61c383fd07be13ea87dd0fb01fd4c4602580e0a61f001c90e530d81fe485407d530b803e06d2984c3cf21f14c1e1ae88eea60b0f241f753038dc21b7c293530189520d6438752ff880e02b41b684fd25fb04c404452fb886625da01dc17b076a0eec014803b00490bae17b82fd05d62e5a4dcc9b922b226dc16e89baa2b326e417082e7161129560a482c514a92c1e2a085ff048a010c219838c937326e458382f316212c5e3689158961f4bec5918b0f05ba2c5a97dd2fb16220ba458452fb85c60bd45834f1f9daa052478f40d381a6033c01252f98792023a97bcca70062317297ad29318b14bce0eb8ae89fc30f4c7f052f18c124a42977c51922c14bb606c8024a5d7151c1c652e987720ebc973c6750ce61812972c66504f54b8e71485151cf94b86368866109154a76349929d0d761e0c3d352df92d625b421d8972811b00d41e7808c978f0c041738bc68997132c96ec3c507e94b6e0ed81d71b294b661dc92d78c12172a932c64d24c94b563ab87a0944f157451352d38eea1e6a968c3b9075e4b3e33a86730bf54b360188050a59701141c452c9807201a2963cacf1836157c61352c587b6184420443f387460fca961c1251ed54b0609f84b6a57f0d5412352bd841608e412d40c5a31e0314174846ca357112c8d552bb8796109c24c517d806245f41278050a57300cc1bd52b7820a486295ac0070026115409680ff0dda0224243835106261e52959c1bd0ab60772958c1af036615dc83952af8e1e1c2414186290d1525f62c4897ca55b179c955c1cd0a9d4aa614b8550a54f116c07e41c7804a432c0e3829c8d371a6c34e83be868b0d1437952a58ab2067a951c007002a06da950c393007a44e294fc34722614a7634986f2a5371cac1ab85eb04954a66314862d094610cc149870ca52f17943874c23a17a1c2a60ec3251171306632f88b8959b30645688acd0ab22b2a60ccc1d0abe157460c4c1d9846156c60e5295874a0fc2949c3c907e14a462cf85cea51f1a64386528d8c2a1022875c44521d54a2e227928987ca0efa943c3c707e14a161ac8710a5070ec485f84b506b21c2a940c59f0b95484e2cf9213077d1d7e3af8768a4ff113c788527d87721732925c455090948ee36a8754a3f713b487951ad88aa03fa879c3e523593ee62e985cd0d3647ea7dbc2830f293ed61dc85ca9f6718fc2d44fb189be0fba7d4c20f00f93dfe36a84829e9f05e40c74f1187ce12da760c4ed090d390e11c90390006488a6d7c003242d08be7bf8fa91c863ecc6d7802721e6040c039810502363c447d88455011208bc7db920324023d3c7dc8179247508be7bf8e431f6636bc8798103004e046c7d880a11d8208e40448203020a3c447d4803d0b56166c11790431f6a0e4c89c81e71f7201a41ea85b10a1a492c376813f0121492e00f80b9036a449615880e29f5344949258fa8a4f7116c0af51259c863ecc892524b9efe47147605177841645da917c59f0c013ece93d927d07c60dcc879811b1f6204147888fb308aa390c03983bf21e6040c005922f0dd93ece7bf90f3020a3c4493d927d02363ec422a810306e6390c03983e3077e0224925814f1f6604fc1018597009e000c26781fb02e6094c029527da2923ea293dd1891d8149a63319268a4f301340c7522fa45e) (ReplayFast.packedGroup 6 0x5326a65841b299208949ea8f8f041624b2a65d38f2993528411754c78ad20e32a62c5150432075493c50dd80e24374a61cf632983075402950dd80e20f9c95b8f29029e03849ea8fed271e04b4a27822f22ea0d7408c90dd06da23baa35c2051f2901c66e880711ba651ac6e584db2746464c225822f1af204aca5fc0e10836046c479546b9b3e1664a288d8d271e52941175463884e221a038c3e900e20e8ca318dcd0796133c6de8043296a52baa31d3a328c6372a9d1c11b223501c69d1946b1b9a133c6cf80710b360eac2228dcb271e52f611794bb86ba51529d1cd8d0a2a4e8aa35c3e91b3e01c42cd820b0756110ca318dcb09b6112c8ce8d791baa053c37e94b5097d518e6cf820b256e35e40a7946328d64052a5cc34d0e1d52de081925aa96b109421e54b3823611baa58c6a705ad52be1c3838d0a820e82a56c54b071903be16280eea95705f428554a9871a14cc2b054a78b36082c2d9523f80e248faa52c23b28e1528e162810913cd528608c925a9d83113c760549f843a1ad4a4ec5990b65526e2768482a327087435a81212325525638186aaa92308ec103825aa91f17dc1c6546982ee02c2a2dd3cb0f2f1e2c3cb47818f0e1e020bbc0a102ed176e1e6949082ef438ca2d90e3291e176c71992751cc60e4c0bb45dba1c63944a4d90e3291e51a47338e51079a12340c1804b0bb551a6871948f292a4a84a345495a1c63944a4a949b9cc252662678427087951ae11b946aa92b523c8718e330416525411b9497029e51ae2cd81fb03fa0014161946aa92f438ca495495a1c600dc80a814f29274adc7085469a8d2398aa2dce23291e1454a2d54918a6a143c2cc85b10ac2093c2ec548fa1c60284732526185264982a46c34b06360d9a89dc2852275522e17a887a87db0f0c1f6548984c6099c0da5487833a0abc1908274a90b14d4a25548384c6099c31786410a4e06d2a40c297050a038aa3fc29102b551f61cb8068a8f7078c0ef829ca8f309541288a8aa8ef034414e5127843a449aa3ac23b16ed4a5628a8219252a16c2a39c34f048d51c61039126a8971674a25546f803e06ba87ec10921f905560aa946d848645eaa1bc3e3286d4e8e9388d9ea727042c90c45db9c661664105823b248616cc2ed85d904b2096c9c993bd27464acaa35c0c302064a9aa34d2751c6551962259464a8cf08ec2ed5465821611a2a31c013025a0254376546181a202e4376545f8486055480a545d8b365142a2dd2711c6551661b184d502e107468b1809903a106c60f081b0a8af04b422a8488a8ab04640ba45438a860742913c23b0416489aa29c35d058a2d7aa27c12d0f3b115407e4177a6b60f8c0508e6700860e242a28533070e0dcc719820b0476514c730842f085605dc9138e2282ef02847338e33041600a40f3806902ee43843d2824682ef00a403a944f004a05dc3ce5453847616641e885d8a8a3145410c85b0a89f053c05f544d825e03f2a25c23b0bb151261a58366a88f0d8c12e544580ea00dc01490caa88700dc021839ca45706b491551e78016479aa20c26304ce06daa1fd42701fe02f48fe543d829e4054a1dc013020150e61dc85cea86f19d433b804307194cfe2e9933f0ba10fd61e383f4a86b048c03f543387860f146e054318cea0e32913c179244d50be08f91a0a85b172c1dc8482a47f11142ce923ea857112c2228f2481df11340a180eea853098c1328330a84f09a413280fea00f134c2749006a84b198420f5423880e121a8efc45f23bd50861dc85d0a83f048c035541d8dc21222a0dc65f04f150661d08388a82f003c01181aea82b0f9c04f541384e20032a08c3b10ba109de3318276a81f18a431c852ca81b0e341ce540b89f6121aa04c1350651501e33b80db053903d619580f50665501636b928ea2cf0f448b34c4d8a6a1bc462653cd8cb614b2910c10b2441456684493cc85d70bac8ac540387863ec28c6c10d231903b608580ec80cf19dc033487b854a21ea9dbd049276d461e1e7918681bf011406f504d8c2241329acc02926b14ef619d93bca6a3156c9a8532d87b24cb2975c3e125d5463e088918e9fa3156c7e8540187ce05541ab809ea7ff0c5c9d253fd8e72423a972c2b125c9307632f8c1ca7f7035484b451b8b4a146a46cc67711b141c632a9070a7f30ec42e753f784f200329fac373077d4fce22a916aa7e30d8c12d53ef869209329f6c02903ce148430a928d00d2165427584f10da60afc316868aa7d71b849f2487f90fe17ea9f4c4c107dd4f9e0138088a7cb115409784889c9f046c8d04dbb9b76393a9f1c62b0caa3eee2aa858e9d9b0afc3454dbb9f7636ec0508ecd014e4a4c11753e187ae0e1a9efc3df077d4f7623983bea7b711142354fbb9f76393e8628e4ea7b30efc878c37521e144161ed91049f77438c7dd80a323123b3292cc10524b14f5e11485d0a7ab046c92d53d38cae1a1a9e8c5ff0bfa0d642d384a90e1947be01991eea79f075496653c7881610c2189c31323b11dee1ef83e50a99180e1a08697058e1dec37945fd8c060ec42fe487ba78e21ec93247a986e6011c3d451ef879647ba9e6c70f0eda0d3419745f98be617e41df51378d2a1aea789d1371e254f2e325855f21730aac33f43b3877a0ecc03a90b904914f262c29054a78f193404953c58cbe09da9e1c73b0572))) (q (q (ReplayFast.packedGroup 6 0x149a40cc80b01420a3414582451016318c102958900e6509cac782391986021440c4cc385160a041b3826504c649ec661835d16be2d5c17389cc998733dc9078cc2ab1f0a2c140820518c6202ca13836719560d74ac6808504ca49eca518ca4ab1b01cc58c88212b05509e146828b048a202c0399595045655e4a138ca51966562e26f9464a84f08e440cc8192b062bf2631c3eb00e24a549498cb69017567c03983eb05160a0413280af1016020c0428c63284e316c038822b06ce3184ace958ea84f0facacf80af10160214039808318c6509c1018281051a07ac14581d52b3208ac1b3958f2b1a330c1ae958aab1f0a2c140836719c60d74ac7558d87d6567c057880b010a01cc0418c63284e07541018281051a07ac145826704d20d9cacd81050faa5634012559b84ca098c162958b13420bcc54b542785160a041328cbf00e208ac1b38ccf2b3a3332631c26504d203e4a138095076a432a405c3eb015e567c039826704d2566c044880b004a010c631902ba1b63342631c07304ce09a4044880b004a00bc0218c6303aa0142631d0db18c5202e140828d2b3e07ac145828f04c6202c62e8c5f02f208148158803104a31b4aad8579105d202ead1880b2b4e33341038cceab4f08541028ce2901718bc32192fd02561084ad381d51015568e40181d52b464bf409595a799aa4e4c65f55a385160a041b38ccf2b430d74410559b87d602bcacd959f01025694ad08c5d18be0814ad155a585160a04132826306520cc436b836eab470a2c140826504c60d9c4dc8c60ab43567c145828104ca098c02981d5199a4f5466a957906ce333c10389b8ab3f0fac146828104ce098c01580af2b3e06dc0d781f10a42566aacfc22900e156761ae94a2ab370fac038559987d6565e03880ae931b02144c65595825649ea4b1c96302ca23baac9c085139933068cd807b02823302ac8cc7303aa3372ac7cccd042a0a3414081eb18be0754ac5558d8086436c67b558b84ca098c539808520c55626039958899df04fc080845b19dd5626013919ea4f70a2c147826504d203e493d9426aaab4adcaaa519f84ce09a41b9919eab0f04b4abd49fb93f60ba44f35585825e55eaac1c05900be432aac0c64f226d55fe1158088aafb02dc910557b88aa509aabcc1310dc208aca145577810a04f2a74cfb90db6174a9b7c04307c60dcc03a94e9071223642a2936eaaeb147c8f64fb38c763ecaab9c4e7130555c6282854eaadf0d648bd52ef8a3e4bbaab6d2b71ae955ae0a7809e9e23116c0a78f10aad31b54a1655678daa174aa4dc44f293555960a784beaa7754ec245543ba876027aab1c45b029e03eaab0c65f04f9557e2cc83cd0bb155768fe9520893b0f3437884cd084e1272510ca21135a06244f0555b90360624416555981aa10da108c2111e9d555e95b8f00aaab31f463d829c9907320c640829ca79b0ddc1db85cf279a1732aa9c41f12ed55461fa8e80aa9f0424724554d8b9e174c2d0852ca577133c95d4d399a6e34e414e420f841e3d241098f52916b18b445a554b88f21742aa4c5a30e15539e22784ed29cd551e068815aaa8b107c97d55438dc2538aa73c6d529cd27fe4ff8a0708762802aa0c4a508654e1e36c94e28d9b1b349c3500789be401aa9fc9f714361c6450e553d8c5616a2a95d52b045d54ee22a8132823f047c66a5539984e30842ae8aceaa6f18fc296553588b612d2a99d05b0c7e107aa98d27b01fd46a633e84e7088145be0a0916f2351460e09f918284430c24080420f841e08847c153e1807a0e449f0552f817a107a0e3c1c703960a72a96d4392a4a121a9fac4f9164d4d4e9a993f5073953e61ec84eb29f154ae2748dba825304a435990eaaa53050c7484caf995a32bc32255278d6611baa92c10300d545062759140aa471b0c32255218dc21742a8fc34d0c0154761a8815eaa370afc85745938cea19c42c9551984c6099c0d7551788fa106aa8ad1d71eb9544e1ea8090a95f04fca57551181fe02f4322550fa05a1a2c32b8488a99b098ca66550d825e1bb22a1c0410a85542e39c91e8aa131c5443d550788c20efaa82c541234a4b2c2fd887f086618ec3864c6f807a0e2a636cc6f18da0a72a81d21b085e0e32a80c4dd28c916be2cc85aea9ff048c11754fd824636eaa7dc26304ca0ca2a7cc44f21f153de38a8bd8a9eb0dfc4bb54f38ce219cc3a954f1a3be0402a77c79522ea1d42a76c28501c953ae27892c4a9d3010c1c35459820e050ca2c54e7890e040c03f54e592e2101c4b654e388aa04bc24350ff89e243faa70d4371a0948b6275922ca9bf3d849508f54a7b713249ed40f1858a03c2a1ec45b287901c68628070a9bb166482154dba2c645eaa6cc37702fa0092a6bc133091553562af8a20a9a7115408054d18cb614baa67c27105815336156829ca997085c1048f4aa99317ac2fb858ca98716642ec44c5898a5192a57c425097d51a633b86730971512e93a8d86a447144c86ec2051e9d05de1a4824680e305dc871807128d10306084826d018101c686e807124465314a618f5f2292133c21e804f1eaa109401783e3295e0e347b285331e860f44a2554c381c25322911d2231fe903be08480eea447133c7278fed297608bc9c794c2a1bb437403892b7298a0f9c07094c91e02053c0278003005e027c7a182372445) (ReplayFast.packedGroup 6 0x3d847bd8f5306ba13940ba4f7b82063de408c8f529ef3113c3708f59890e13041fb4f07841e3c1c8eb8e289e0f3d84783822b1ef13c1e7ac8f7b02563c1c05b93d51b2602849108eaa9ef73d847bccf5309be52ea7acd3d50112009c6c9420f841e38a466cc0a71b26028c8c48eaa99af0a14ab8420f80fa01ac08192c3089e13ac24386e1041d25b632b868c8797053c25d43c388ae11641dc83e50dfa182497885cd0bf61b3c93943a7845606e636b92f082e30e9c0b88eab07923d841e98f7107aa3de40dc83c71ef60f3c7ac837307820d8c054803d070e0f0c7bb859f0c1640dc2048f07093e129425181412402180484087f687870e9c8c08e28874f05c475583c91ec20f547bc81b9074e3dac1e98f71078e3dec1e78f5906e60e9427083631e920f0c7bb859f206e4d8478343c789de4b121e1c20b23390e9e03981b902e23aac1e78f5906e60f547bc83d31ee20f247b094eb197e3dec7bb8f4906c64af20dcc1711d560f3c7ac83c91ec20e448c48d9282e306e40b880708373028c0dc417180ea0f0466c8cd702e23d641e583c3079a55ec7b88f611ef238a430591d71ed6113c65f84eb24264f342e48203074d05c60b88f71078a3d841e88f7900ea48040518e2924b23c1c22a91d71ed505c60b881b9a18a38a20b8d57900860dcc03a83c119b2335c1e38f790b3e480465f903708b2115c7b58f0709be042c050817112da127c9758645291e3d4c1ae81b8a91f08ac36e929082e301d41b983c71ef232fc7b5859f206e3c1c08584df00860f043048f7b06c6523c2f3809f027e05c2a47c3eb00860f04a0c496d8086560c8bd896d0956523a4b6c4b90bf60dfc070896cab0702642578600aaf70f0cabcc0a31ec155560959374a82b00dca0a45078392141c2a85525840a4e2aa76c7450aee1a22a46c2b90caa1d1c345548b8e46522a3afc0930ebe0772a13c5772091279e20285ce9373190c317841885d726e417589e713ae0b7c4ec49e785e20b944f342fd85fa277a9f8d0c51c8d0bf617282fd13d54e062d0850aa35f0a5ca7640f381ae03cc8d75099889e43cc84c877ca4f7046c08b8e6ca43b00a490e8068858f1a5c16344a7894e12841df52338daa4bc2911c41301b202fa889c6570d1543de1049190a1cf010c1f183889d830a341408d031d8214840f850df80ea0fa48899014a0570f9487a4ec184ce098c1149203010206da694c1d72445340e1338263005608a40d74cf7821e268266ac20919e1330603a826704d20dcc9c04cbf8b3e4a2a64ac26704c6148487b4c91847233ca405c2170412333202dc3eb00b601c44054c858416320a637cc9b041233ca526ccf7047608f4654405b9a06016a405c3eb101602b241ec3a32235047e86f901480b7202c02d90d51941016e405811f07d6293402d880b190a20f4ac28c7b149a0a2c140828f051a320c08f8239047631dc64f859f07d2180437e9259192920f6526828b05020a3c405828d1906047c1f58c9100b608e411d8c77193e167c1f486010dfa4d5464a405b907a20fc05880ad006e432c02d8944949b202c3048c9f078e29347d88c90949b0a2c140828f190a202c1468c830c12327c11d811f19820facac284e50c26325c3048637193e293422784ed160220ec41c85bb246602b2526cc7b05160a3c64a815b0286190c1478a4d0fe61fd429a80b12b0610cc6378c88823f330411b93f1190a047c37086d71982202c65091911a51047e1468c850516091c405828104ca098c08f860906de0cac1138cbf19be41146504cbf846e33049f8411f9d82047c6428cc1101632fc1138cd4997f325c11b8c7f03ae096208fcc8519820994131807f208a040c0838331044e047cabd8cbe9d830a3414582472056439c7608c8505163304140826504c60dbc196810300fe08dc660880b22a74fc4650502b851a0a2c122807510160fac140902b0e260d8c1b788750162560c5eb502b9982202c815807d194140ae146828b048e167c12283e91982202c815807d28063222873ccc1101601f46484ec1990a1b5c2cf8cc110160a049cf807d0996325437e877d09da3b04a468750a0570a341458643051e40aa67bccb9047233d2642cc85101633dc116828b05020d9c1f590e722a602b2873c80b21cd454e1ae826704ca098c0149445108e215c174887d0b9206d40328864990b202c6424cf7901633dc642cd03190940ae2a09267160d340e660807c99ef0fac4058cc105160a041b3835d214a20840589583163133064058cc119df33bc104821b19c533be146828b05020a3c6418207190933061018cc119ab202c1458281051e0a34ad28cd5192204bcaaa4cd5ab4a040c662c4df1f62330e1d184689983080ca9295a49033089c29091529017202cac4881919ca33040508ca899830f0c01a826504d2485c03d8cef1981206640588190142330c67b9579051a0a2c12295891a060f2411c8cc51f623352681c6410c7a18bc3218caf280632ca67bccc3051a0a2c405881901420914140836719ee08e46538cab0452081c1ae958c99ef01cc6628ccf06ba20ccac18b64998b009c039826704c608a40d7805700ca20dc8654cc390162064050958905160a048158c6306ce436c146828b048a09946568cf7079208e4a298fb1198a561c6814c63804e1904317826704c608940db81af03ce)) (q (ReplayFast.packedGroup 6 0xe9413282630b66467412d86ad0d62344c1ad822f02620cb2509c6070c1e347c30695f514264a84a2955f9996208e46745453a8a646046465453a1b6318e03e8c888b6b1ac42da4a1384ce00a413181e7035e0a341458281051e09941348c6301420da4122808500b6284c6588ce9045e332411c9452abeb181c307805b2be957de646904519a557d668f8cd328ba33a2af9c4ab227d57c661e8715187d57be1048f9eabdb0dd42438420aa9b553407455eb852207b2af4c34906dd579e20084faabcb0d3438655e3869a1cc41b755e1822e046c0828e12abbf1a8c81f55c38052570aaeec0a500e1387e10c8e1ea8d751ac7b155db80e202b2111c223232157661ef839a9c3f082c70f55d787760ed401255d5956e07d454a529d8e2a4a72ae9c45508a202faae8c02725f9573ea76836eab87077cae14055815a015404f410d822204347394af1877a174250fc3b70ba126ae6ef84e31b950cfea08942109750b2619f82c8935326a45788a229353287c4d485591355287e2ae855f143d573603080e683bb0aac0dd81dcab971c8438b8a30ab9336dc1038e3a9893155c2a88acc940731245014a15943228542af89a684df09bc60d417d82fa1912ae3c127045d28ce38d8a32ab8b286450d8715143952b602383e12959570e0bd81b2aa9f0ed424253b18cb24fdc9d44f17a7621ada08ed11d045d041e083954f1c2d041e083811d1e2d570633886730e9556fe29085949e633cc478b810b1f7d3cc609081091e6156f63d4854e944f28ac51389acab770d2c61055b98972264c6d954cd8ce60d34a664c219426055a137c26f184156de0319018a9a704f4a698132aa631c545734c49934a157c5034af19452156c4d74aef9362157c5174a13aa6203e2508caef15e231224cccacf0ab630824cac34705a5264e4c989951422125c50e4995892612445094993932a264c2478998ab6b0dfc87252bf83864afa9b9c2bb097a01849b942c78d2e1dd43d182c704760d1285fc5eb048d17ce1dc84bf217e17cc1ab84ef0e1556ce2d383bea58301b41d5807b08864b02ad8c87f251d56be22a8f34ab5b1a1c82486530b9556ae5b28b710e3e2df2ad4c14724990fbe1e4926f261212441f746bd833a1af2281c5030049569623d841aab471a84384559f8c161022a91c6132a45410603a83e92081035e3b6835902b2057c89f80d701fd566e15c950e8dd311fc18f86e8ab03193493292530f25548ea9191fd0d9e147c2e955238b9a173c28f85192a454a1e5f592871b1d2fae0eb81d51bb12ed65da82dd17d5541e31f863908c1142601181810c7e18e42849506aaeb12a40ad4f3586e655d2623c14702823cd2577cc4715d215645774c478abe1574623557587ae0efa1c1c8d9004a0e0c06e8436aabf012c0735547831205c2a76c291050607aaa47c3c922dd4f6636485b90db64f629f9c6010bf607342a853f1820e3f829f6d3132a8d4e063509220a5a7051c88b50ad89d60f642044f778cba4192629c24320292e7e207840d01fd2e5e34a86b925a642b2360c55f0312522a35ec2af2789154e1bf8553052e425a311c6bd0c461b0259cc263055e0a7259bc34b02bd2946394908885ff2eac5cf849714a10bb617f82ed172d292e1ee8408948b291459b8a47092e2d12522cb39148a123c5254b398922124c59c4b9d85be0be41788b9c989f3ddc6278c5317f9497692e934383aa4a1e0ed8170a4bb36d40eb8d88a47314540b84f8584363e127bbc6ef1eed3d8638e8f608a870ba4ac041e183c2150a918c07727e5451e1ea9146a34f14749c04fc5857253b2163c341058d32560148c949f83036ca474fbd81b248e268fc05b1a3d2c1e1f08b069f5b0e549f64f8180ee48c20e0d21b03813c56a4493429d930ee492e4ec58d420efa725c5e50969391e11c91a69b6f392c7238ec51b6d391e72380a7045d3b16723822f2312028c7644e4787d601c49498ec886fb00d437e83e50bf614cc1be4db3a7e2391c1178f81014236cc7d68fbd06e6557c762807507c63f041df84551e293f0e28c95749f833f047e18e47045e167c9438fc49f7b36cc9ea8fbca70305f42a39380ab07022c0574fc19c8e08bc2d580711f034a4c7624e479f02391cac18fc10146029c7628db303b64b32accc2290b99560e7c08e47014e36ccac18fc50146466476255839f02391cac18fad071e4d6c8c48ec4ab1f21fc122558d8a824804ac2c5fb10fe44faac1c0a71b6555ee1b18dba9f033e0403e53338c7e4cca7d6d1491f593e061048f80aaf30e3c882524d87aa4932aafd1891b653c5695b8f14a997011405c838701b61bb2a47c4a523794f7e1418244a5d70a4c12252e3843e532a961d2751c6149ce29a955ea44317ac840c3570e153c7e78f8fde9eef313c7bb8c538e3a314a7bbc71517f5314e3918c529ee31c5c5f44f618e2a1c6c5f54e29851e190c2194cd9a5c6143c2898e2a82e34314714817119b23d820a4c14923553d262f881cd2ae105c60b884cb1ee13aae2228468841f50e424341719eee38a410781711d56364e051807082e305c48408f491eee38a40b880a71b2600c48cd4f77841e46047bb521380e202aa840c3f11ec13dee1c884089ed704f49534f5388b601dc783c37327bd083e1078f071ed643147a98e289ef308ac97e4f539ec23d4c0988f789ea7) (q (ReplayFast.packedGroup 6 0x88c145863d0e160a341268a4d0b63101cad542ab855616c41119367011e1a5c11186150f32150c65b4799844618549b3879919a233949138d0a8f33023c52690248b63023c69781712a4a33c2155c22300961bac0478029058e54642e285b12906060c146828b049a18f4317828104ca098c30c857706d21b941558799150e2d5c5af8b6916da0a8c327899e8f3309941318799054e26c45ae8b63172a2e4416e864d123526c6153826504c626c45c78b6116b606f4171864f0ebd26c613282630e46522c6dd82e316a91e665428a9129162a4a155c2ab04a62a7c67e823d19550aae145863d0e160994131879918022eac6018bc517ee2b1c1558649133f0ba448dc1bd0ebd1e6648d879917ea2ffc20385d71ec234f23ccc1bb04ca098c0ee8ba717820a8c32782e90ebd077632481dd0e2a1d843cc90b8923709941318a9915522b0c56282e92a1116c637582c7005254642e2850d044a023c48d8cb9196e32a42ce85b09237023c48d8cf5248633ca48dc08f00fa327c7218c9a917b2dd457e8b790b8a15645b946f580fa327a375c08f149a074c12c46bb8e2a1c5c5c34697997234348e28cf48b6b01940f84223811e016c11181d31a42096411d8ce88a87491c65342c780525222111c05b058e023c690822318ce0754669854300e2340c576454398ce46646584223811e0b1c2a18223196216d40384223811e0b1c2a18d21051a0a2c1338263011609341118d130b6a347c34b8cd3005206d428692428d2f08f4045828b05020a3c0c195f72b0e038c66481570282240a2dac08f1a423254669938b19d1088e146828b011e022c1268d21047a0b1c2a1862f0c86098c2318223192a10846698aff16b217140c48b808447347c2da8027005232341118cd28b6b347c2cc85b10a1a1454a448cd28a87186c45e8d1a858f016c163835d045e0d6c2da826504c6150c19686d90e7a344c26d811b134d150e08186970262150a34bc62f0502190c14780e3083a246a2a1c07f19190b1e0478a7b0c3616d437582c70b061d1455c42c78aae1a5c11787130c5e190c1328263058e2a645548ac324ca1e4c3c1854308c6107455d42c78e260a3c132826304d21cd43a486f514de2a5c54e8aa3154e0c6c34a8649133e11940b286bb146a1e6cadd8099058e2a1237ac28f04ca09a432786f514fe2acc5718af706361a544d7846502ca1aec51e879b2b7602641638a908deb193c93287910f261e8c3c186f514e22adc556831b0d26268423286ba8deb150c08d89b106362a0c37a8a789363269c4d986f589920d0437a4697845e1c4c1328263157e317439a873f15f22ad45528a8115ea1a5c1a0831b24ca26c43c881052781317655f822f0e2609941318a7315322aa45628ac30db20c9c39592651a26268c563879102221a5c1a093c0957f1d1439b8ac48dd729ec55f82db0c7a18bc132826318ba418c56286eb09022aea62ec2db05162bae1408366957f0b6c145828106ce09941318a9905d22aa253dc08f1a4216d43098d1b14f633a254fc26504c643bc132826305c60bd454b4a7b811e184c31b862f051a0a2c140823b048e29b454785c5151a15643468a908b6b023c146828b0502187402d8d211a4a091c674823b2a4a29b4669822706d229ec117408f811e2bac80a85b50b56182c02d8c5d1d82346c6698a9f240a33fa54fc5b50c1616ac02d8aeb202a3b04669808f142618246928281051a07c462e8a9f279e32c254fc28b05023304041836f06c629ca2dad01515d6023c14682810b6a347c62e8d2d0c2207c48ce81db1a162a7c66d8d1f01464f3c65b4a9f9a760a34145828104ce098c01581af198233cc1128245196e08e41b48db714f70d7c54345b5811e16d453d805b1a3529ee2da9015011e2bac140828d03e233ec140828d03e2284c31786410a522a7c039839b0a1e0dcc53d80832196330401791b925ea319a54fc50f159516d6140828d202a023c0f88aeb0baa1904317828b04ca098c30886890b6a101c202836f1a66284c2948acd0bca143c55f8a9f155e0b7493a86029a670a0414681f119f700aca4145b58c22023c6998281051a40540f88aeb0516099c131836f06c6484c0158985035e143411285b519f5484e320862f142614a40b88515157d46761468379050218bc34481f10c820a342a8862f080a149c566501595d640548ce808b2b12016c67f95f9204946760538aeaa02b2bac02d80a7014232c25e8c05b19192bae5e88aeb00fa32349498c7698930d8c55f4bd18c16023c56f8bd124e201f46404bf1851a0a2c140828f0a1e31b25e8c50f2302325a575caeb0c16016c576c07d191922f602d826704c6074c0eb8cd3005222f40d74aeb80e22b7c04786410c5e0a3414582810c221a242938aeb014a07c4a418a13046229ec53f84070a1e29e41b78d330e4e29ca575c0a5001e001c317808f0c82149c14086110d120fa403a828d03e22bac2028c49159a4c5c2ef85e7077e40542568e2895d7023c03e8c9695bf01f464d460395d62b7c576871b0c052ee631e862f05160a04132826305b61ac41b486e517e22ee416e8bd098bb016c633860b18e1284e9a1828d05160a041478c6d03ae31724c2c02b29110e964b984011309023e02d86070c1e01c4509860f18ce32c4afc8031011e183cafc8a130c1a349430392131a3e) (ReplayFast.packedGroup 6 0x2afea76915c818b02dc22580c4956f1a6c86b4ab585220a0c0f84ab38b9e1ab42354aad840601f2553c4ad26692a960df85d7033d2a8e2cf860b2b590fce1f98466953f116c07d4a9d807a0e4c0344a9987424d3254bc4110956118254ac09901512a4e1ec83be87db43e426083ec952304bc8d64a8f88560e32546c3d908ae0efa1fdc3fb090d2a2e30a851f14de173a543c41126ad28c65438a310e3e2862543c71d0e4e2872018c03125f12a16039802707052a0e023854b07112a06305860081a7034c0714a7f83b24b322b1c67d0ac529ee1d0931694df1b2c3224a4d8b3e13d427e8a3587ca182487a433984be0ce481388bc94270d5c34c928f04961b9c65f86e493671ca494749b185721a223a3c2b90e8e444a4cfc34d227d261665f9549094d015602a80b092370d54a3b48bd8c9e0bd4049480b85664ec23ccc32520ed1bd615d937300c212f40c1829710f6155c0f846eb8cb2479234bc659056609ea06ec0dd25d9180ead190890b9d083e11581310dc2083a155c3d71ef5099e132826908b64c9a0f6c40312ed023e0f6808f0556016c133820519e2185467442678556016c13381ed02e2185466942ab84ce023c15582190b63082c66642ab84ce023c34b8cda84cf023c30182671d82016c1558615191a082467442ab83da023c66a8c9684cf023c13380790555099e30185b1011e080c146828b0502099c14782630dea15ec37581b68deb023c101828d05160a04133828f04c606bc375c02b190a326a2d8c08f04060a3414081f10b61180e0478203005254640f381ed011e016c66a8d1b014e325a0f6c08f0aae07b4301805b041233a4305863719ea1bac9b380a519ca462c65446eb811e080c30181ed101601e46778557051a0a0413181f1001a170c03581032851180e0f68079011e0aae10f8c6e83db155c146828b05020a3c0f682ab0c06320c375805b19d11bae0478203051a0a0405381f10b623332301c6030416023a301c08f04060a341408d1f19b6326c2d880a703e10aae0f682ab0c06333464080a71d81180e2ab81ed0556182c31b8603193e1bac9b380a51912462c63b46eb8aae07b4155860b0c06327c11d8c7f0c2e3284140862f0d120a2c31e870b011e080c146824704ca098c0f88c55001a076c2e195d515221c5454946038aae0a0431786170d120a2c305828d048e029c0f88ec119ba337c509823b0cfa2a42155c05b011e080c317828d0516190c6468ce919a6081c0158d031d8208bc97e80a100ca108412295f916dd07b6047805b055607b41028ce88557569c04741ed8502180c30b828b011e080c132826306de0cac2e185570c06182c31b8281051a060c0f6862f0c2e1a241554603811e180c34bc20519e5180e10c808e8b63190431782630a4e0032294c04307c65062111c55b2a8d08462038c16811f088c10880a50b62023c34b82230a52185469786171a7a0a043178689051618f43858637051a31cc0f881db0c06100433e8a7f15ee2b8c2e387172279180e3018acc8b63023c11185290c2a18dc2d882108d2f0a2c11185290c2a08441468281051e029434b8d09229231b234bc281051a088c2948615042202940f884050516185c1b7862f0d12023c31b826504c62b342e285c306562c3c1238ce3047622f2301c5c514e9150e82e913d0e321c8c3928c428a5314a42a18ade8b63101487345438a520844111808f051a0a2c140828f048e02942029181193e320c11d85430c32454a2a1cc55051a0a040f88603192d14a611180a304210aae2028acc84230a34145808f049a088c3178281051e08441558557149a14a42a186971a71150e11182110556150c9b385b10dd6462c63146eb8446029c2a14529811e1bac10882ab0a862934a6e828d0516093429482c70a1a49c467a45298b56155c320862f0a5233740eb8511151916c611182110a864d9c15586eb051a0a2c047824d195a29340478cb90a6a2a3c58181d7194e0b1c2e29273196d150e10882ab0aae1bac146828b011e0934111863d0c5e0a042a185b1196e316430b81db0e161a2465d8a4d152a22f454884010e362a2a2d8c54304220aac2ab828d0516023c12682230c5e0a0414786f5006240e469c86170d1229342d846f58a8608441558557051a0a2c047824d044618bc1408c7318e208f434bc6170d1216c620288bc8a8708441558557011e150c2d8869718e62fc49214697806240e437a454384220aac2ab808f0b561bac146828b049a190431785430a4e2612301c1db1511150e04785430c06144466e92f72071180e04785ab0aae18bc3208529142629345464543a9ba32e2108c6eb011e088c31b85650c2a084465c8cb70b6226142a145b180fa31da108c223011e0a3432085550c6e185429982112b1216c469b8c9107aa4db467945b1811e16c437a42118446023c31b86150a6608446398c710b6308f41ea94c28423023c11186eb23321bd431b86191a7a0a2c30a828f051a0a0469c863d0e1615942b68265130a564466e851517722abc10884070c050aae111808f051a0a2c140828f055616c430c86968b63088c202828b011e0aac1468281051e16c434bcd2f196a466463645b18d2e088c30a828b011e0a341268a4d0b6231cc6388e4318bd16c68cc825b06b60a2c31e808f0e1616c469e469785160a041b78cbb011e))))) (q (q (q (ReplayFast.packedGroup 6 0xaec3b042f781320912033cbdd00ce2ebc4ba82f716620c3416d8313185e0bec1718a0b179222e4a43862915aa094c91e8b7c8627307435e8a0b15aa0b843b4430d85ee2cc40338baf12ea0c3419191b718110c3617b8b31185a019c5d783130f261e0c5ee8c170e4e30bc3a786491b760c341908bc91416119489b42f792ea30b40338baf06261e4c3c187910eea2f7460b872705ee1b04617874f0c9236ec3118a0b061e2f2419a869520ce082c35c462388ca188c12a85ad15aa4eb460f46c1983a1bd217bc2f905ee30bc60e8a0a862725d45ee8c170e4e0c4c56a878904aa2cc2189c43b0626303a033c06718110c4e030904e80cf30b45ee8c1712ea1c9c189843b181e035493287970c9a0aa403387570f4205a426d8a0b0d8212f4617874f15aa44dc6dd825517920c4459840678aae2264049818303ae2b5415d939900cd0c4e5ee8c1706261bd60b48a0a862730b4154864d0f2e1e4c3b28093030625d413587270dea2b5418981851856307c59885c5010a08c23cbc2f305ea282c61786c1981210ec240865d0d811e269e58c09183e06a497246bd86461af23c2c19d26bd1a4606480d10d221d62360c41d0816303a29dc74518550c4e5d78189185a157c3608c2f062621ec3898727182e30ac29d8253184a2df42f382551662171c203861c86271b0461782dd05e22f24598831304a62df218ac2ad062a0d9a3b4c25317920c4c5be476181a25732348c34314bd194632a8fc48a770a9c27f81bd0312194404987630ed21e1c3c28fd10a76145c12983cd22c9178622784868967486c1c644359d8a308a1ffc1171c250986912809e819712cc1a687352052252c18e831b060e2fc4339808f06de0ad43488073045608941ff861d0196130413080fd217a13ec27e8703091243c433083f72aae1ee421a8515020a3ca221ac84f0faa2042130c4a1133d032e39a894b0d2208ac1a68bf106360984259822501060ffc310861d0bd217842f585e50baa01cc1b782b9056a0a7c143902905b61e5c2bc84350f620ed44cf928b0ec202bc04f802f009e032c4d584d709b237523b0c5570096032c3c4876102ca1edc5344789887624140b2890c819726043c4897f019624723c4ca630f1228ea3dbca3d0f1229aa3d8c5e9069a1cd41b782b9050e40a425b90bd2bca0dd43149544886b1784af990bd22d610d23cbc7350c3a17842f58073069a0dbc15a90290f2e57cc85e90df002e01a405747978e6a0d341b782b920524b7a1ffc073069a1cd41b782b9050e40a4202840707fe1edc3d8870b0c761a8c3508797096d1ec61a6873520520dbc14382b5057201cc20284070f6e1ec425592de8f63183c2f28405217a03a456681710f6a1ec43eac1890f911ee63ea87d703121f923dbc735133e5794a5c863b0d4245ac21c92de8d230d3439a836f056a12cc8148691080a1edc3dc899f2bca52e435085eb217a437c00b800f00d202a23dcc34d0e6a40a4259836f050e0ad415c8691080a1edc3dc84ab080e4b7a3dcc7b9076e4ce23dcc40707fe12dc54983750f2d1ede008800900d2421a3cbcf3521c91a461a6873506de0a1425980b1015a1a44a5c824728291a462f5811e8967252c18d83070e6a0d341b78287215612cc3488c21166e008425790bc8d2312cc2f5834d0e6a0dbc85582872052252c18e831b060e1a4438684af095250f485e84870f5a57841158d928ec328a44d78a230ec2278c3afc65103121d7a348c5e90bc21c0c87d815a89670d3439a836f057240a44a5831d063652e43859301096612bc25886292bda25da312c9550876254a259c6a10d460d3439a836f215652e425983be8a730ae485842618e6a252c183834d205209844ad868f12a109861a687352052098438592210e1a252c18e831b060e0b6c5f8836f053e0ad42f285d5128e1ee4476895d0f6e24ec4ab891503761574348895517ee1c8431292650f2e14e2348c5e1094d09864a58307069a1cd45f88261054a251a130c94b060e0d3439a8261080e42143dc84fd09f62614381861c84c31a8435186910c72252c18e831b060e0b6c1a6873517e21edc1b78285056a09845fa8bf7187a27b25fbcbf712ad30f6348894b063a0c6c18382db069a1cd45f88bf511da2fde48a894712ba1574326872108ca4ecc33f4bf592960c1c4aa494b8e6a0db2482c8f5087623da3b0c1bd037e2672130c5e5252e3c1c2aa40cb837a19b47e8878d04c2032c066894b1fa21e343b08189009e4aca3c4cfd10f121d9448286510312024c17388e297e30ab418a8368977319d40e6829c972b10042bc8396972342a4a244b8f8bf607343004b878a0e15441bb80249703167c30385fa96eb1384a934b738c26559a5b7c6130d86172a5b6c50f24712d465a892e31c7608147154b51a5c6387a5a7cb4f16a12da62cf83e9259e43c48b0904096c72d548204b61844e174a5afc2272ab92d7661d8c3d0e462f9a5adc60725210eae2cc83aa8ac3144c2b043858cee19d41c24b598c2a0f5c1c7840896af310c622872317d92d4e36b86130ba5057e143828302bd2d3e5a78b230e2a2c825a7c71d0e322d3a5a8cb53164a1c8c5a84b5588a20eec1d78fc29607113c276909909052be622e935695eb0ab415a81b495db0edc1158ac50b9d2b7e36186cf21e12b1636586dd21e12b0e1ae84df13ed) (ReplayFast.packedGroup 6 0x49ec03544918922124c60746bd9caa39e48c58dfe8beb1cec4d843898702170c1c443c188ae4d5a1c5c45926ad0e2620d8c068703170c0d285f50dfe0e04a9c86750a3a196c01585210f6e0e2c3b49161001216f400783bf0ef624141c4438b88120f5c1ed93628713170c0d285f50dfe0e04a9c86750f6e00a401580090a3a14842de865b0ed245841c4916b0f110e261e0855087031af42fa80290056170c1c090ad01550e061c486750f6e17d4015800f001214742de865b0b860e041df84090ed245821c0c38b07121bfc3db85f5005214841c083e10f13471c1e0d1af25bd0e2e1c486bd03ee00a4015851d0a4216f42e1855126c62e3c1ed80aa87131bfc3db86bd0bea1b2436a86e103ee00ac00780090a4216f42e485c307120e2c1df84090bf611443b487a126ad0e2e1e0802900560e2c03594fd0f121ee48a4917d1da90e2e6a991491cad0e263db86bd0bea1b2436a80290056001c290838907160ebc1eb86770ed24d5c205848502061f5c0358e011cea3a0426693048faf3b7c8c48dce8f73354c10d8db48f6f1b5429085bd0b8656b42e185210a3a069436a85f5001e00242de93dd0f6e1ee43eb847b08e61b24a9c86750056002c28e8521120a105c3b49356920b0e0495484368f731dec82495388f6f11fc2fa86e1005614842e187b900161eda421c47308fe45ca3ebc47f001e00242de93dd0bea1b5437081a50056002c29085c307ae0f6c9b190492a721edc3dcc10714091ede23f84730dc245ca35ec5f5001e00242de85c30d7a292c1ee93dc8d7b1b5429090490bea1b243708029034a00ac32d85c30fae0f041f483e707c64d8c3b495390f6e419423d86bd13fe045c72b8e75084e1ee23ebc6d50a4241242fa86c9034a00ac00780090a3a16f432d85c3077e1da45b491610cea54e43d0476980b61da23eac21b1b751ede2908029075e0f04015800b0f424d5c20b84250f6e1ee672b92b91aa51ede1e0806b020653fc9f491688f43347469a83f51a6117d62e1865b0b9216f42908009005600a42fa80070a3a4d4c1d7876522c219d4a06478996922d3438d8b3e8eeb0f741f1839a8dff1b5429085bd0b8656b22fac6d50dc20994140828b0bea1e24677836918c231d462f8c5b06be4c922fac45526a507de29085bd0b92196c2e181f70bea1b5419445f585161a6400780090e1a092c65f8329805200ac3c48c5518be43dc63541f78bea1a6433981ad00520694015800f0012147429085bd0b92196c2e193570eea1bfc38084430eca117420681f7133e45843b686e7065200ac09a4797805200ac2908d4f0f2639b20fbc6ad0dae1b54397813b204201be1758db31e2601ac7228e0d1c5e450c559806f231e468c8d581f709222cca380c3bf22d60f6c1cd46ff8d3219cc015800b0f724224942871123921b5c36a872f29e21bfc09d8f1305d6289c3808e488eeb19ccaef8a8d2bb20efa380c6d50dae1a64339802b00164a148e494f11e2601aa2fac6990ce606b40d2802b0016147429085c90cb6170c38087970dae1b54396872f0e5217d48e5928523920a2c37f94f12a7204ec17587a08beb1e5c396802b0b7a17242e192c50eea1c0434c8673035a069428e85210b7a172432d85c30be91e5e38086990ce606b40d2851d0a4216f42e4865b0b861c3414585f58bea4d5a380c6990056003c004851d0b7a172432d85c3094e1c041f287070dfa567c3cb877580b61dd464647018b7a003c00486990ce600a40d2802b000e1474290865b0b861edc3dc95390e02092c145940126ae2a3405547b98e5241f4141824a8f6f19cc00780090c6e1decaef83be8e031c0439786d50dae16f40078009094e00ac29085c30f4253bc0d6802b0b9204f417547a19f7e475c72445f58d3219cc015800b030617d45289089250a1c448e487130dae1b5439794f10dfe04ec78995390fad17d6014802b001e00243d087b70f721c4c36b86d50e5e1ca43ea85f5077e117409d87e59e2628123eac1832a721f542fc845d0276408478987d7940e0bac43d89da8fab17fc1f480aa8f731a64003879706b2314c05547b7801e00241ed959f077e1cb489f87b18522154443f47a18012001c1f08387082248023cbd28f001e0024339870b2bbe4a223c9c5c303b606942de85c9273e106c56d47898096190c140828d1d8207c43ba8c9703b629f4677939f08422b6a3bac07d041233bc9cf91d719d91da6646934919d11d9633b869d150d1d8633e84e71825140e1bb85028eaf266460d46ff85221bfc2a746f5807a073c2a846c18d32194c39486e48d7b12048d84691856a42c2336c6612a65196642187231081188e08b811b1c890f2e22d83e70795161620684188a77035406884be88cb19848324335857214ec34586590caa2ebc60f825f12ea0afc19a8bdd08ca2b5415181890b0a2b74615856d184a19b40de95e916fa038c070869100961d6c9594585866a14ec5ee446588ca25d219ac9750caa307c32c8baf0ca630bc1508335117a062456a84658c46038219ac975066a2b742328ad50b0a30aa232c7630f0e119452f8975066a2b743298c2f0cb22ebc1508655183e18b40c48c2b0ada30943369351037a0de419c9315019a303a311c06112e91196a8d8974866b25d415f8335215e297a19ac33502ce305a19ac74318550c4e06d9540861b)) (q (ReplayFast.packedGroup 6 0x1e5e44883eb00e202bc03187ca8f270f24098812b1fba45bc79047759b760db41ae88748ecb0edc290959887df0edc1d6876487db0dcc72e83b5075a0fbc1f68e7a8ecb4b3c69f470186e60e5a37fcdc91ade37ac8c58dee8d7b21f442a82dd10c1043e2138403110d031608780c48d3b2274452849d86ea0dcc21d87c1262a226a1fac65b0a4d069e1f3807508b256ca0cbc197034e00921c4c28721390dee8c38e52847f08fc71a426993f60b7417a89f081cb0a3c14080e483f301dc22a920081af035c9c98e1681af118c64c8c970836393c73a845b01ae0f9c0a781f904d202340b8859f1cfe09aea928e3884d30f9c22d80771ea60efc562888513ce0e5a0fcc0770b7e0efc01080fb0622040206bce751c02035c2df8f531c72471472b40d79c02116c03b808d02e2326464b80d7158a1b5c8f092091d020f6434e8e7e81af38e40bc80d7058608e410281f881af116c231927b0186136c06380b304d60404928832a811b14841348e75011a393c736408d8a4209a473a851d011a089c98180d71cfe4a4430583f481af14841c4808d0a3a148498182691cea326464b852501ae4d5c0fb9543025e4f9471c86ed081604fc1bd8e8109e20fd62658e6286f70fd473186bd093a395c201931684d3148464c8c970a4a147404680d721e24adc70b807704d239b4aa18cbf09d613b473f95511cc509a629092b71c2e023464c85250a3a035c0fb8c9721e24d5c380837b1c72046c41e86ff08c601dc22b814f04d10dee71c80770586115c09f8a9f020604bc736911b07460ea43ba8e0104d309a40528a8d1aa61d9472b803306f610943bdc41b082d1dd611c91cf04011c06290870107111d961f3842b0be645ea380c5211c72326464b85250a3a023406b90f103ee53c409f814f0dff1af49048e7e8d7b38041c0c23f2a25035e64c8c970b461b2c71c838101ae39b47278e7508b21aac37d87031d020fe470b927b09c211a41d186bd243e53c235ece7f027e053c9058e0087f31364a3240d787021b2c2d182271932325c8b0939f0d560fe473a92591c2e550c09787330f3a43ec8ac83e901ad0fe637d87031d0239fc1fc869d87ea398a1fcc6cb0c76107c9164381859e0e221b0c59f07b62a020b7c1f7261902362908e4902320234356816f070239b436a86c91d020d841c4d2b71c2d0d862908c99192e14948788e6306c248241fa8e7e86c3398c2658e7482df14841c48e01011a16f472481190a3a14941fc8e6d0daa3a041b0869d07b239d426a816e8d3b1b2472481191932325c8a580771c72385c09982d7058a1f621fcc6ad0a42046464c8c9708da110c222844b1cea385c5ba83d900ee3a0456f91e0871302342de86ad0a42392408c8c99192e1474292807507120f748a58e6d027a11b4221844b23c2385c010917287131ab473183811cda1b5486a8e808703450c134408d8a42392408c851d0a4a023473183f9070239b426f8cc304d10e067318e491932325c2658e7507121304276838087130f9c8b084830712121a1fcc5211cc64a4c70042699f62398a046c5211c9204640468e6d1c9e2dd473a8e8107b2185c27780c527aa385c6a9845b014a0aac134408d8a42392404684c109e20e06740836128a905be0a3816e811b148464c851d0a4a325c8b08483090e04cc03b838107b20e24700808d1cae0dcc9008f3523da39fc2db840b07aa0aac25b91831aa50e2609980771e220f2c0a7840b20d247b401094d2811b0f6464c8c9722c2121c099848320ca107c25b8375027e482471c8e7f047e02321c0c521193214742928c9722c2120c72481191cea149483284cf0a4210f42138e5727c2496c6a94329a0e24ac2134ce0121f2395a0fbc269017a4d5a0d6c4331ea64392037c02b070207dc36b813d03ee01bc39d86bd0d3a1b5c1c081a50056170c0d686751926321c0938a26835b07dc037873b0b86196c2e485bd0a420e041c483290012003c3eb83f9077e1d9420186c326ae1034990897680df170c32d85c90b7a14841c083890652002400787d707f20efc3b28443080607dc36186d7035a00ac35694f326ae1dec48a840d0276418403742fd85fa270235ed1d700d6170c32d85c90b7a14841c0832903ee1b0c36b802b0016048c67c87b926ad1a760fb86d70702148434e86bd283e3efa35ed1d70d3b07dc36186d7070200ac00780090a4216f43568c971cda32647249357024e11b42228e75151a1f5a0fbc3810056148435681f70d3a325c7368c991d02252c73a877b0fad1a760fb83810056148437f41f7a18a1f5c48683810056003c00485210b7a172432d85c3065207dc1ec877b077e51a4649845b027e46ac63e41f78cb60e040fb869d0dce1e5c0fb83af001e00242de85c90b861e4c8fc41f792761f5c1c4838103ee00a4015800f001214842de85c30d5a0efc3808f350eea4d8c4a887930d7925467358e71189a394a35ed0eb0d791e4e49d802900561ab4093894b1aa21e4c6d9494b888a131c233493b8fae0e0401586ad127632846518e730ef639ec4a3c4450986119a3bdc00f001216f43bd493b870201f48eb95ee922b1a7457c490d871200a429083a108060e22482c7a10a991f5e1c480290a420e823dcc1031e2611748b947b7827a2814311c1190c451e861ed8789971e415c2fd477b951a0f6434d93568dff) (q (ReplayFast.packedGroup 6 0x201a0cfc37308060e5a064c0c923d2043c391819f114a0a861ba86650841067e08183b506ea29aa064c2fb0206043c391835b076a0ddc1ba8373113a118c2448ab30f2626ac429825f0542193c4bf93fb115a107c33786290cc248844638659066e094c4039075057620f40df80c90eb21dcc3b1879b0f1a22f428a85130d7e067c34a85d506a6217a064c0c901c52276087872515f2106c451889d14c6221257cc72308362292576c9af110221f438b886c94d329a443a4acd86c62582559c3b506ea287c2444a8791aa1c9445b46978d2e4dd437548bb91764512540c375083d09ee157827a92bb0ed401080ff12ba03ea4d5c9ab0e461c744704a6b8f3e122246fc65d06ea1062468c3770caa15dc29348c3916e1c9c46848bb91be230c38e88ba91bf1c9c38f88de94d3235c38f88b694c70dcc2c18a5188020e5a4aac37506e6255251ec3570bd6440a514c6630a5d288e32b84188aff0ddc293852f0afe505a3f6c10f076a0dd43f684890e461fac50fc657083d282e46888d70e2a2352503c71b11a120ee1a4951e905720ac407824f10752576254876c905f0ddc1b9895c8b5b20bc46285ad11a927fe32e841e93f70a141b749f1869244a4af449ed93da27c44618715117d27c638d872111c127b646d88df0e2e22ea4f3c28b06dd213e1bb83730bce312a0c3d55b030a061c42749e3855a09ea4d7c9af11c21c7c45f49af8e4a1c6446149819302236c39388be9357237c38c88da93330944418424b86b2092a4c2c10f13021c8c38c930111bd26063918725117525fe3e687230f7925762f2854c92af0a1482c4955894610c24a9c6730d3243c245ec2a1117925461db83ad12771a4415a95e90c0924561b98065073520ce44988970e2a226232cc6591065201e4038816921b0ddc011800f25621954296489b9116156444948718caa172a41ec83d1199201e4038723102920f6465872310e120b643288930e46225a40dc813031221423c9c8d511a21c8c43a43ef916e235439088d08433235c38c88d4821f20b440d8219021e45246f6410f907a08641f7889b0f2620f41db810f0b9a14842e7904500fa337c6708ac50fa91e4e41e882d021e0fbc1db8ca119463a1448685cd0b9e14845628e2d1b7638fc1068792921b08641f7882d1d0a20f444dc615016120f610c83ef107a35647409123103520f641e821910364d248918daa907b4d247d3482d903608641f7918122923562413c1d300a1206e1b9881a904301f472e421986e6086440dc3ef0fbb39749a48f8c8f2f081c71f4793821e1e4c6dd4219a18a08623c9c36d2b411bfe15a95e88d9b224c1f6c43b110d08661f786cd1c0e08648c38e7b0dfe13ac1f68e688dff0fbc3668e07230e39ec1da83ad21f11b361f780a50f2508661f78e7309b60864703810f06ea0294aee84fd113a106432e8661143d08661f78e7309b608649828e6884330fbc08783b70046003c1ba87970832199432e86610ba206dc7428e2d0a2a0864416410f8d9a2ab41f7810f1ce6136c37f8797913a100c44246ff821e106a366caad07de043c73983731cba500c734410f87de2ab437f810f025e4adc70e410f87de2ab437f837706ea328c65086cd076a121c1b98e5d0f2613ac218810e8f27436c734410f86e60fbc72e84eb021e39ea3bad08d0b951bfe37f8dbb06da0d748a787748ecb07142aa46ff87de36ec1b6835d10ca02c403187bc8a47148411643ef86e61e4c1f78fd30a46364c77291c51f3116067f88e4f1ff1148e291822b010a36ec1b6835d0f2d148e3c983ef0a4636ec1b6835d1042081c7cc4523801e02243c983ef1ef204ac7f893931e590fbe1db800f014e1f741f7915101460db4115957f063e279c2e7860b0c2a148c48a837310124d0c37f43ef8fba0fbc115881a87df1f74053800f10363de41f783b706ea1d949e685cd0b9e196c210882704aa22442c088128ecb101430a882503de095440443ef801e206c3ee8f790146029c1b98ec10eca0fbc305889b0dfd0fbe1b98aed1a220fbc69a918b19791d9630a876490370d746dd47dd814e243441e881b0a46028c3ee8225271e24ea3eec0a3014e206c291883d121a0ed40108dbb043a208404287dd01fe45cc161887d0d6a21d42038487225a45dc7cf47dd814e206c291890d107a36ec10e8821010a1f74051837302123c8478691c51d3924ee410820b113636aa291c3b7076a008c007836d26ea089418b8309063e505c0db82b506de0a54145834d156a1aac29190f0922b0ad4ae7483d814e364c41e490d9036029c1ae8dbb2aaa4e3c6c9889b1b0a377cabe8d6e91374f548c48eee907b37b48c48efc9037029c40d883d1bda4f3c0518efc907b145493894c51b55206e05383731eb645246cc47d7908e0ba442b479d8f3a208417288468f3b0b7c16e881a8f2f04643ee47938f2e0fac3ce86210c3a17543c987d71b751e4e1b983eb0f3a01c486d8ed91fce1e4c94a93751eb51f6633a8295053219cc86647d785b60d741b6886520f6161c2b7858310de201c438887928b63f423ced0db0f2e1e741b68dbb06ba016c1da801d075a0dcc68887d927b23d641b987d68fb30dcc1b68dbb06ba3f7409087dd0faf021441082071f191e7600783731ef255fc08190db198a3f723cbc05b001e0dcc3cb87751ef22bb468894031a55) (ReplayFast.packedGroup 6 0x170c297464d918621d2325c65d0ca6127230fc64b0ab219fa2fac6710ce622ea2ebc289052a0d9a2c9ca07116d0dae397836a8b231cfc1b6457f8cba254a0d4c1a90afd0df61be86bc8aff0ddc514437d86fa1f5a2bbc23d04763ad22b6c287052e07c224ec7c7093a1f3229dc7450e6a14e625184a98f8e1f3421d87c289470ed41ba83ad06e610c4200d0e501b612ea1f7c04b07390d162eb834480ab015400b887c8043005c01088e086fb0bd4171884486a70ee49414187851e061a1a1c6550afd0d062d18b6e867b0dd454643378ce6577a176c2f905d90cd63a4821885930adc85742a587b6567a120c7410dd1078612081e0853f194c2fa427f88222a9a12fc3e11505005e356801683a302540e841f5879e0df20dfc3e12a0906ee228940a830f0a1ca8141858e924bfa066c59322b5032e276909881930ee4a1f4017821e033400b89ed07de03241a690b1050a42fc0658691030a1c8441540cb8192043c066801713da032c1f7401783ea005c0c383730802024e0318398802f00843e881f50192032c00b8093027e0eb406481f50376027c0df4185830a21020dfc00f25fd024e0c381f508020324049827f12ba1a441b681bb272e04bc0df825e84ff00843e8409380421f440fa80c901260d34348838903764e5caba825f8fde1fc412787f4812703240fa809321620db415680cb066107d60c3837303ea100c1cc41f58f96018c0c3c891019a032408781870d2220ca0c3c0c9030e202406581bb0aee20920dfc4a909f106ee8588285069a42fa0c3c0cd1066043a075c187102220140c58802819b032415c8021019a578c46b40cd8192008429c868f0669032602a80c9021e01543c988790e4221b406695e71059033602a810f10f21c8443680eb108e0a9412f80211102128c25488690ff2033442b82e903750336066805510f219a40878793004222041bb83750d4a41a492b92210baa179432c883d068606fc13f878b254a21bc33088668377015408788790e4221b40dd951710cd06ee1618055021e21e4390886d01d61e4c196840703130fdc11740eb80aa088c43340c990ea1ef415f88650b0642ea049c34d1181008602a810f0dde032450581890e2a21e419b810f0e2a00841a381f506dd0086087871510a61a4c33583b506ee005c1d6802106e6217c1a0836d01260c6c3f580ff0376205415a907512a257a41b788cb10820d2c2eb8801013e03ac78582391d3506ee174825f06e60a8c14f8841037607d41b7834b10020b243bc876f019a1f3445293fb1159024e08787150126210414fd5e903eb0adc3e64093821e1c54418885f10a60ba41a0864f0d260ed41bb802106e60cf40fa87790ee21d9c3d3809306de0d2c4008101030a41d44a888cb0bae1bdc0a18f0a830b20c4127881481270a7c15a8093030a205219bc0c900aa043c0c4871510f2043c38a8389224a1f320c4c10f01921bbc50589ed03120cdc20087cf076a0eb4892853b09f50cde08780c90dde20ca111c3750f3d0626064810f0dde282c0c482230b0e20ca111c10f01921bbc505822313d90626064810f0dde282c4f68189044720cc1b98a508313205c06488db10aa1934152810f0dde282c4f683730aae088c4648189106615bc20088cd073213fc02592b30eb61d743c387771fa2145c2ea85ab0c39088e064810f0dde282c2bc883284330a444fd40c981920a9c45140c98192067e34782a7110903263778055021e2bb443a8a6310c90156087835b00aa1bbc38c8aed13560864531889680ab0154470810f033e26041ad882d0f2610041b980c90bd619641cb8587066d032602a88e1021e067c4c0835b11b60aa411188c9105a1e4c200837506e6495c4308399072e229c025856f0b0e1e7c41e880701922152111c10f06b6067c416819f021e26041ad879306e62e520cfc055021e088c19c8a87112e15f40cf422380aa088c46a42a786ea287a111c0550446160c44b422380aa238415388cd20e6225c82988551192008c0078817036a088a153c56d105d03262ad81bd05ba1d7a02ac10f0e4a032402a82a70b2226bc54392210c5242cc1a94591854e032402a85911146298c44c92210c523b343df42a78192015408782a70c3e164432b821914c6226232bd301110a0eb40cf8a630ae64f4230fc10f0e4a187a1a9c65706a50a9e0648055021e1c94153861f935e2a1c9e4866f06a70d4c45883398c3e0ce2337c10f150e195e2c1888886a714344078023001e41cc41781b5109a088c45942a78192015415393c906a516461ba86570b221fb420c435381920a9c1a9805514c620242bbc24f106d0ce6838857712190a9e02a810f043220fc3ff8955115619bc06682a7118a41c41298812854f2244829881323d20a9c0dd885103120ce21a9c0c900aa298c3f080c900aa298c00b83ad013e0d4c412461f8b8a23422c8c37508fa288a210c37706e6223483a880880ab043c39180550fd50d4e2038085015901561a9810f06b61c8c4bf810f084226041ad89ab0f260ddc1b98055202e0d5c34a88310492440c203808500e2187c05885c500c6164234ac10f13560d6c3c98a3d04aa201a02ac98106b61e4c1d68054884326044d5835b0f260eb42f580558cb2101c4cc808500a90d4e08789ab06b61e4c39189850bd619643e6810f06b6034425e833784a6)))) (q (q (ReplayFast.packedGroup 6 0xa86540810e84470a9c087419f8126088c46d819f11a9088e049837506e6088c45793150f9d088e0108093087622fa0dec3b527fe121c1504021821e088c049818506e6100c1cb83990096019401088510126043c3a3818506e6100c1cb83990096019401081bd05460d143e680170e260dcc20183970aae0e64032837510f6107c33086a48547024c0878185037a0d14180841b08fa1eb20dec3450f9d00862ab8749066a15bc2bc838906da005c01088cd1192533416d8817037a0a8c42a436b863655da1a2c4030d7109d615682748687070c2ff433ba4f601ac73690c11cc50ce60c284030d79043e087818483530a1c887410fa6421f02049c09303520614201810f0cba1a720c5c7b50f66062c3e4410f812606a40c28403080a0dd41b9810f068a254c14790e506720e5407284a886730dd41b9828f21ca0edc1da801d0675043e08780930352061420183b7076a007439784a306720cee9a9806309510ce604981a9030a0e54201810f0e5e128c25495b726261084876410f812606a40c28403080a043c32683ed067210644a943398672024c0d48185080a100c087864d07da197436f836a8673024c0d481850806237c990849c83534f0c329867f012606a411ac405030906a60d4810f01260fcc53441a98352194c338809306ee0dd41d687390e6e1b6436384090502149c34641a986721ce41d6873706861b041da84a3096a06a411a8db3116e235c24788aa846b1a7c3f4887505c221720d4c65301260ce439c83ad0e6e10244be833b076a0d0c36084a3096a08d434f857b0352202a2bdc3430d5a008c00781b50d9a03ac3348db3128e3d4219dc6530686024c19c8739075a1cdc20482350d3e19c400786c50dee0cec140868d0b1252242bd86cd01d619a4667457b8ca60ce439c83b506ea1afa29cc57d03090ce604983430d82043c19c83f301250d0e049834307e7100c0c2434386861a641f9866f0ded0fce1f9810f0686024c0c284050c9a10642bf88a287e71b541a1872911be1a721a1c3430d861b3c1f986f705021a341a186c307e61bdc04983ad0c2e102436a8527872a0a0414780e70cad0fce04983430c2e0d1436b857b0e8a175c1a243438126043c1a18185080a0fb21a1c10f01260ce60c284050e85024e35683b50046003c00e83ad030a1adc38085390126043c45d8a690bea23742c183390d3e023c839866b036a03ac334862127b22b147a883f3045d024e0c286bd00c6024c36a86568127061435b87010e7a14e41a286bd00ca024c0078653046a522437b86c50e4908d61bb857d0a4d024e38086b70a721cf41a2869f030a1af4032834301261ba49d4823501d616c62d882350cd11a7e132869f0ded16c6117807125263a821a1c5390e021cf4a7986b7068a024c0c283770046003c1ba8327064a1b5c3638343036e0a2c1468d1f00e2565c1228065226a03ac2d8473d830a0dcc1cc81850e02018c39b873c8a73024c18f836d0bae14e42bd874595d62b7a29cc093063e0db439d87010d6e0614acb80630a711d0e9e18a6881271c041ba809313fe553a39ec6b70a71024e0c283730126195a392c0630cad161e2c389148e03061435c95a50f811bde338865321e11bce18e836c8cd31e7442b866910890dae1b5849c8dd30ddca6846cd864e4c7235fc41f09091ade0c283730d6e15fc1478281212e1ae49ce89b908f612a235ec37307311ae61b980928d6f06141b980930f811a9640d88c487e713741f94695aa2a388a348c05b19a51a3e38081848cd7171c310464b848a17fa30fc64f117a4b5435c461da24208ba2c9c12b2afd15ee14a828b15bd1576142829106cd14be15a915d034257aa210c37706ea0a3c14d86c688330a044f343ed8b26235a1a2c64d0ea6043a151c2a30ebd0cee1bb83750cd50aa614282af0199090604295da83530c8498e41858352061443288890482224c3df888906e622149fd83ec8483059c3fe951b0f7d06a60c281a904820d3439790291122023c3258952848306a40c288891132224439f810f0e364f0c44941a9912e005c0d48735112106a644b8017030a222425186cd0e8a22420c2c891030a20242108419112606a438987490e7a1ccc432889711321a4c154857b06760d1412088368353061440484191126023c0878017112e06a4432871d1132254c32e888488331d0c9e4433b802e1c4c324837706ea1e9c3c188850cc2106482d84630b561ada120c33b0d26005c389837506e64ef412086f285530cec34982a9002e1c4c33c837506e6222c44d861f0f221e1c3d18aa5277a1bcc41b8241891a175421892bf110e125c3fe41a98e7a0ddc1b99075080e0db427e89510dc218720c2c407001e1a3c44981a90482225c39e810f0a5e21941b684fd063a1b8403881848a5f1c741298899253620da120c68f1126222c1ba8373002e1c4c3a487332796219444c879104a61e1c3d18837277a213c246888d0862518c9a841a98482225c00b86490e261d2439988651132094c12a8693067620dc412884f0b8a22340d4855d109642e417a958129161e44a2887a30b321bca120c407011e1cf432d85c30a5e043c4a988990e3a219412095db26ea0db2347c743002e225c9fe87be8cff254c337c281273919ae131865f0c8919a6178881c8cb31a6432991c28caf237c3e0452f86ee) (ReplayFast.packedGroup 6 0x167c3fc8075077e1e8494886d7280a0cf4326833720d2098c20c94088ff30a4482b887e8feb167c901860925e21b0c1d392cf0b9a4d5c22e813687f3393c6a842dfa1b60de416f83f90fea3b6c6fe80a71ac91fd63f880a3014a353a3f8cdcb0142397a16fc2df0ad61fc40538d5f040e35823f8cdf5040e37da2b5ceb5040e08ba16fc20307d215ac05195c90c1640f42cf8789252214948ba86990dce1cbc311813d014a27bc4fc82df1a9115ae11782071b3e028471943f98406436c1bc87f107f20f6c3fa8073014e4dd46b581030c16167c2b547f587b631dc63c8e030c1640f42cf87892522149428e86990d5a1b5c3228e07129637fc19e841b11410fe66fd8ee100560e9c2c98ee507f23a423f8c20306f21f0405280a318aa0fa46aa860b207a167c3c492910cae149428e86ad0dae110c19b8d5908ce131c6a847c1a1b60de420d83970f821fbe07089688f83106c0508e6509b61f023f6c22723751fae1f495850cad071e0e38260830b06142aa47e9946227da3f0c2091d6d1f5e99089828fa31b845b047cf8e2613ea3e6d1c51c6d1f2e11395208f93195c05647c78b3e18242fd47c380c6260a3e0cc05180e1efe30484fc8f3b089c3ce47378c121cda3dec00b26151d6e2d1875a8f6b1684a5547b38b3a519a3d6c61326611e9e0c28b868f471044218479faa4a38ea3cec60926551e6e22983be8f2708146a347918d861d323c6c59f14691e2e09684552a86121c2e0801922e51e1e24284870cba1e0ea9791728ef30b6c1ae836d15711dde2cf954b0cad1dce102934082fb167c2d383e50ba20efc19286dd08ae05f40db4771806a47523b7c0730b3e0fa432b92cf0886169c22b908d237e172a1b2c3e506c91d9e304836c8ec735746948d5e83eb07d42d386e68ebf36846948d8e8ebb0f942d386bd0dce14f493345a787ca169a3adc459077d1d661f3956a8e9f093c5b347478d7227da2d3c4590b4e0efa3a2c22716a5065e1f4859f0c0e195c9678196866b01d43108070832f0cd497781968e8752646ff473d89d2134c73d47378b3e4742399c4cb1bc11c967a586211e8d0fae02d83eb2b2e02bc380c59f0c0e0c041f492ce81e308ec07846f780e61ba622783e7077d1b36070893c8d8f13a42698f748d8b09142fe46bf8976501c25a46bd87ca15fc35246b986ba55ea35bc6ff06de0d2c08f46a587ca4b3c81f83be8d3f04849ed469d8242042c6ba41978dc2172a007c00f032d069e00781a68d37003c8f04435801e10d2347c00f156d19fe00793dc8cdf003c54941c7801e071a06ec00f01b919ae0078a1281a7003c0694669801e2a1232bc00f20810e0e00783828c9b003c90444a7801e129a310c00f197d187e0078fc28bf3003c91545f5801e51122d8c00f23d916b600785f88b0f003c9a34583801e432a2bfc00f0d3515ee007928a8adf003c7c0456b801e47e229dc00f206d14e600790bc8847003c2114527801e40721dfc00f077d06460078190804b003c01244d78dfa13d2254c4af01d5088622d8221153d128e1139330893b08348ca4335801e181c8208b55066910860c2855087e708e48ff43ed8dfa52ba1dbc35f163907d62cf81f4876b137498241f58c1207d21d6c355212a09321bec6a905ad0dde26b846886eb10549ab4301801e167c820860707d201cc65f830116aa14f42e591d12b622e021b9c34d0e5e4a3a1b2c6fd0f110d160a982608673113c8fd4335845a49f212ec35f04b90c8e1af8ac08603003c2cf83e900ea2d8c8ee42c389f22b22153c62d08c10a8e2ce823b22cd0a865d18bb70e3a2eea13dc66504f5090619193c4846b07142b590568447258c0b3816311ed073e2088413240256f20e6cbd917aa10ec5e941c99e8e0b14782419f801e495c65f876c831743840564189846624c20c2c00f0392073c012410faa72407c96340eb801e44fc762870c81274b1c82b953880ab0734a394023967a2cec2ad8a7880430bd430f401d80ea092200bc31d06cd003e007801700ca061200bc339001e03ac049801700aa0dcc0c2875500ca16241ce400f821e003c049801700aa00743408a80803b03ac111400f804203ac011800f06ea1a3c0cf93ab036a287c075868f003a0edc1da818526a6029c01080930b9606248628cd88313008444f40eb831203ac2c18184831308d434740eb86e60614202839701d61a740758185068a1f02075c41b030a0dcc20286b90126005c02a861300e218342c3802101d61d3c260847d09da1e3c3e4818b1502003c0388021004619940da818905860fdc7b18f4322ee3a920c5c37307e214547fa8fcf230e3b820c4c0170126062c196818881d71014049801700aa184c2c38021076a008c00783750e66121c20f8665036a576c1208131025a03ac81085b080430084150857903090a8601085390447024c00b8055030a1d541a287ca833f024c00b8055030a100c3aa418b802e024c1be4021830a00841db83b5003a4d4c03187c080430dd4a1240178316067c00b8185080a008435c853a837b05c49e78de68317024c010810f076a062c243841a83170edc049810f054219842e58021037a067c00b818504461d2c1a6810300d60a8c2d6800f00460a8c0db82a706ca0c0471580eb00ca07ac8d7818a8603003c97e841a854f0dcc87681a9212e12a2151c31b2639)) (q (ReplayFast.packedGroup 6 0x40cc32b845305ae08bc6348c671af2367c18082c503de204c43cc39b1555065e86d8dfb1a9a32340cb91231cc521d6425833521b6167c43a8073004e15ec7bc822f01423a4476e80ef1d6921d686d8dfb1c4632340cb8e331a52398a425c84b0c9a2102437d1c51f2121b63309537083d212e19a83370b3e01cc2bd884a90d31ae41b68085148521464288f0090af08ac9cf485187e63d0a19ac079015a411442b80ed00f2436c32b833508aa21a42fa8851023a01aa434cf5f25763c02433d1e3032d218632b84530e6e182428e852516d1214632b845308a201e42cf86e1044e1f2c91985cf26ae20044284857a08a436c8a480ed10c2436c8a4885690c336346338c690b3e367c32b844308a2115422993571af21f2c8c682c5045d217e06e843690af358c8e28d9e902b15cc4bb40eda18a00d6076803502911a962d386a48293436c42f403581da560c0768017102a00d40a4484d820655fcae34149909a47140a4484d8c0e167c1f291f0879f181c8df9290806b436c32680270b2608bc09391a1006a0f3c86d919b1f21205619b80ec8edf131c73440ed802e436c0768e5f1db64d147ae80a12066372a076c84d10ae205443090db01da3a948198d6281db005c86d88672066181c6338d79022202dc076876f1b99219e86d91491b19205686d886101422052430d0db2926215e42b886090cb45246b148618c9a436c8a48e4f1b99215e42690db102a0284711811b234239840a794151c6608dc102817924da07ea426c0170306046c2ab84db2706110406394bb10f5212e01a90db242e483c7924149a1b63c240a48f9083eb4adc7914017a1b6219442b801703ea475c19b41f583ea005c86d884d045e167c425860910c1212e86d88051096075c694825d1f31213600b8035079e436c1d3884c83eb005c0fa8609006a0f3c86d884da3362132432c01710bf00d41e7885e90c3436c01a91c523e2485c1f28f9090af436c00b8035079e215a42fd19b1f1d07d600b808b015e08a42cf85cd0a4a4a44039801710be07d4420485f8452167c2e692912406005c01a83cf0116436c1bc832526b2415c3c983e5233620fa42ec36309c22f9a42bd19b1f25005e2d590c5002d2156113836c90a7052c0a695c322c651eca094851851219c46758d2725d257a4427c209169d12be2f584af282921367cc88251f1d212e86d91c51e85210686d91c5108120cea078832908f2d3c12a8bff1ee23002422c31706924d641224841a30e3e4241fcf911c9e3e3a41ec4610a1210540124837811602a2419d50708c218b42964831a686075c6a2482f80c625da416c4a701d520ae396928e8f27563c2ff4337a1b647147194017802e0cdc7018ef70f26448c6b54793a1b61e4a3e0c7f9227d1d8e2e582a78afe0a9c3734337802e1f0441583371dd2029c9ea8d68866f0de43e080171056029c19b91230ec50cde114833681af1824039822901ae2c741f284f89057436c76d84db104a3b941d394bc904b046c9c1481d8c1217149fa48159c9e4adc76e864d1d21202633e87f19876100c61347c1802e37f408d91a11bfe193495b8df0802f005c03880a300e239f405291231aa91b8e7278e7685f706d42838a1081af2c8c58c86e30afe41dc032800c8067019458c40178066035c05186570b3e0fa486d83790f8208bc3f8881d01420e6c0f78815104a202417d9343216e55dc4d2861d08be0b4c55582e105ce0bbc55c8a9b15a60ab400b48259fd64f546e742fb83de01d4404934305f617242bf86e70ca64b1a40ec6570b3e0fa403a8229014217349488ec10a4a15fc3fa86e68fe31f0486d83790c121fc4050839b102a171c40982fb83de2b4c0f7822f06da55dc4d282fb1571206e0128817882a02fa3f8c60904520db4050839b0d722c623e0c59f21b60de411583a701420e6c40a802b24061fc49eb8b290dba0c9400681b70f82428c28393d5165e2cac2ac8fea8fe308ac0508ec1074e167c1f4807506f21fc496792910f121fe41e0857f0e1920560f78a7510274d0c408cdcf1013367c6948d8c8fe3023c86d95550f824f5468a8f23078249647f447c1a1b61f043f840d78066035c404480fa68626b220cc64d0e1a0534629801301f10fe61b7832c81af0fe406b80a5027a188c0f7822d13364d0c20c8d5281af195c221860b0b3e029406b903d0b961ab436b831d101e07bc4058e25250e39cc2898c489017046c23640d781ae4a1c8188d4e81af035c20cd1231a8e34a46a243f98c16167c1bc8419044e029431183f90b961ab44058d4f224639b2407d1491aa5202e8fb865687f3089c1bc860b014a188c09e83e90b3e4b3c04681a10ff20fe46a78e4503b60d7447290ed13450fe6046912318aa0f041fc44198c1640f4292851d083204f431189c49013436c3e08e5e85bf0b7c6ae48078dfa13bc25d4805840e08547a1480385020a340f8951890030fa403a85eb01d60d640c543c18cae069c1e04793814e3b8216fc2151ac100ce16f90db0f2600cc9a180508f271e4c4008803014e35741028d5e900738046f98d291be9200676f8ea50fff34a475a47938ffe028c05287931a891ffe3fe80a11b1a08146cf47fd9cc6388c6948e328f4313bc4c142dfa2920b7a19bc07307b6182c81e8ec10b3e1e84292851d0ff20efc19b87f5227d10661f4860b207a) (q (ReplayFast.packedGroup 6 0x2d410b8073240200c4021877f00b6167c19181a70a161d8c2c3820326863cc42899278864701cc90080430efe20cc191808324f91dfe1f0854117020e343518a968ec7173483f94388b0f07bc3fe450b842e01cc90083e1016a167c37e87c70a8e1a9436785cb0caa1d2c24f8a7a8647010c039920107c2167c419883d0ec500c605a80310c0e07bc304821700e6480422d82f389f20db49a190070d722af2018c21700b60f842cf92cf00e6480422e845f00621434846832305e6085c039920107c2167c967805b0062477c28080732402116c1f0859f08ba1e4c14b843329590bce10b80732402117c1f0859f259e016c22e8031211a143417983238cb6173c101877e85e7085c05a80732402117c1f0859f259e016c22e8031211a2a648ef4031842e016c01883e10b3e4b3c039920108b602d42e582f302fe477c367865d2b1a07bc9a18ada85e7167c10b85cb020601cc900845b07c2016c05a801f0d9e197c42884f906da07bc19181d915822b8455082f32a550c8e1b681d5023640241918fbe80630f842cf92cf042e01cc900845d08be110c02d80b50a161734a1c850d211a196c8ef85010bfe08dc54c91bf0efe00c410a8ec28a17085c039805b016a142c2c3914d0ffb0214407450b8ffa085c1f0859f259e01cc900845b00b602d42e5817f23be1b3c32f958d03de0214510417f87c2151c285817f0f251ff610b80732402116c1f0805b016a167c04287fd0b92007c367865f109a21468c28541048644fc5c0484d83de288200fc3e1259e117c37391df216e151c28587950bfe007c04c80f88ffb085c03980850b3e016c05a85cb0b0e4534407477fa68649e234ac359251d19eea7690e88b0f0f842cf8607259e147c28c852fa3be4802271cae50e322b9a258cd291a8d10a62cf8607259e0efc2c392ef0e6d0fce2718eee858712c41c64217816a02c20fac39f058502d60fa80a121c607d405a8035042e0fcc98c8f0087e7411410bc2172542438c3fe40b5816a438c8228694816b438c2d58017042e388c9508e631cbe046c8d080b4842f438c0fa80171ca23d5410b83f3006a45b478c43f3a1c6005c12bce5123ae3f220fac25721c607d40fc80ad00e618841f98ea510a23d7a1f9d0e3015a07d412b81f9254210a429780730c423b7c7f983f31f2514be87181f5015a009c7bc822f0a2614bc10a81d71e9e3ad2297c2572542438c0fa81f9015a01cc310842902b2480422980271ef201cc31081410a2608bc16b84471f2208541ae81d7058a294c51b8a570a5e2902223c141099e43f2214c0271ef208bc79382150a26075c7a78f0883eb438c22381f50852438c2c9822f0232438c2238edb085219342c9822f1fd2051c8af44478852009c871867b088e040cabf861c888f095c2cf8447085119ee87184290b2608bc09082570b3e111e039916b0886446a214d0e308523d748228e5e8853438c12b92a10852475c7314429a1c6046c214806b1c4510a6214848d002e16ac05ad11b088e112426d846f016a09b40634429823601ac1e7d0e3079d02d626d80c3087a110405a84290cfa19ec929877e879f4684730437782420dda1e4d3551b65095e00b825707923d54767889d00e60f3c3108f871d9e226c7e544458232445a1e7c0170b3e3f241e7853b27263c621e7c0171f92009c7e58445113e08bc115884d079d227e7e48fcb0992051c9ae489d802e3e1c00b8fa91ca1226e0a383d324c50f2600b80ad25260f24039859f0c4214ec768958b1d1d0f2600b83c8913309b408c89d889a713a42698fe2912f01f472948939a0a523c6634257802e095c8718f551d9e224c78c90451ca2009c1d38f791fa63f241b184e726c1224e00b8593208a3942448c07d1cad164e013859284af005c44690e31eaa3b3c1178f871f9a0d740eb823904ad22364468f4d040e3d02446c215040a3df2445c239028e02421e4c3c907e11d1e1b684fb0e8d20f6304859f22d60f8441985cb0d8620f423084112959222632a868c8ac7144c0eb8562910f08b42e94881a0ae17f21e4c3c507923b4a43ec4c71d5520c64188d5290eb503c3fc870d0f1100e601c80bb00491a7e1139412866b15fc83b42ff8b961ab434f40ed8d96118201ac4550cad005e86d859f01da00d40399203268a08a40158017271a15ec31382ff19963c9443291871d210bfe07680350c4e4d1400b802b04524bf4919836d21b61ae42cf80730af64e3417f83348c4f00ac0398d031d82015c2c142ff845e19dc14d8289052a189c31886731a32056c13c913102860bfc52182e514a50cd6076803524064d1400b802b04524bf4919836d21b61ae42cf80730af64e34907833510cb195c9a58776866b3b740ac856b0286290a01ac865066a167c01a90a50af5219619a90db1cc200d44328e1108aa195c8c38dfa90cb436c19a92591cc1065e37c874a81db065c076484b8b4e42348dd4197866a436c425819708aa195c43284550cae37ec096864d1dba3a941bc80270b2608bc136835d023212244ec81a9086e2772244c27d0cca1b6c244419790960cd486d8875032e21f46c68cd31d4a1c04891817090fb0de486d8875066a212c0cb888110f9219686d8864910b0b140f7887891031b84098822b16b607bc409839b134a29d410281051e1121f61bc90db10ea0cd44258197015e) (ReplayFast.packedGroup 6 0x2aac8ed82ef15a5039610b807324020f8405a859f05c2181c2a08b8110fe05fc11583a7237605e4af9882d0a3e0b9c22b91a5083a03942be897682ff085c1708073240205fc3bf8043039505fe30383e10b3e150443f80732402116c22e817f06470a3c1468b0685c302d400f881105c20c8c00f8217074e3d9c4128f5c864702d4057801f07e20b841e48323286e010c10b822b00e6480405a859f0b4e055422b852905b2151c92486450dba1744a1c866305e60cc41438081017e0092170c01f05c23d7411780b5102607bc10b807324020fac78081151e0208bc7a1837d100a0dde162837687d7007c170821700e648047ae822f0242116c7af8f5d0992110c23442e1803e0fac00f83f1079202d440981ef026e0c8c30e82e10d720db44d143f19a3634a467443eb816a204c96687ff1dbd0f2610b80732402007c22d8323907e34a40e4d3d51fd5007e00f8217039202d41f541c98392085c00f801706460e9c039862109a60fda191c1c9042e01cc00f8621016a0c8ca1983f08647161c26582170cae007c01a837d016a07bc0e480730c42005c6d98f1d26863e2c16288788393085c039801f0c42016c2cf83e1240211440e4860702f24b3c30f87368393085c00f80730c420c8c0e483a70d8e0fda0e4c323042e007c2cf923100e6188405a81c91b2235c46c480ef1b0d0726191821700e648042cf801f24620df405a85ab03de18849a184cb00e636cc39281c91e0a081c1e2ca71010a33da191c0b5042e007c19180730c421ccc1f88d29078a368a191c217003e0c8c2cf822b2a4214341d380730c420f241f88d29078a43547d243c983aa0fc493c83c5040a3e82191c21700e6007c310832303b2144c93c83f1078a08546d94323842e01cc00f862103aa132c6d987731f4100c608d8468803f085c00f8031074e430486a8f6e84871b742e8401f806202d400b801f1b164f547ab418f8d520b4a00fc05b042e090c326818f003e072a0c7c18f00620c8c9498ea6864700c40c782170486016c2a590d925263aba0c7c031042e016c121864d00e6480405a837d05c20db40c78d991b1e36246b88d870d660d7c162820717862c442e38bbe831f00c4121821700b60b8403992010c9a02d40f7837d06da43049a18f511e063d14162835d155105fe00f817f0395007e03992010086007c3bf4031831e085c01883a7002e430486a8fdc84831b74322418f831e00c410b83a7016a430486a8dde831f016c018818f042e08ac12082e78b3e01cc1f283bf08ae181c967884a8483085c01883a721820b9c1208a7f07e60fda173d0d52011090605a82170062063c2cf807307ca0efc22b85a70456016c02194370a52151c32286dd0b9e179c8bd84ad0645063e10b8031074e431c1fb417987c2167c30385412b0900c62c382170cae0b9c326837d08ae01cc2d380170062016c44680b50b3e05e46df8c651b5a36746bb82c5022a063c303908d0b961d743678dc906be0db45df418f83de370c0eb837682f3085c32b82e70c9a0df400b803100b6223403980b50b3e05e40ea818f1e363e2493c8d29058a14347eb86070b961d743678fdd06be090433d8bbe831f075400b82170062016c44682e702f2195c22b80730b4e110c1f480b50b3e063c30392cf211a172c3568418831f07bc1cd8a75010a04844d241798c9a016c039859f1f563df478781d502f234a40c78faf0a1a181c2e5875d0d9e54046dd43779342021453842e785ce005c01883c906ee3c6c7c480ef1fa90dde00b80310cae0b9c1e4844306ed0f267d58db3098a3c3a173c0170062195c22180b505ce36fc1bb8dac85cf00c432b845d08be005c02d844307d2167c1738607259e42342e586ad079210642658fd48833048426f846a879343047d542e78062085c32b845f002e223405a859f03de0e6c1da81d506ba1de453a8ab90c1242dc0428315132a269454d82e715550ed61e48faa806302d410b82430c9a142c0e5803100b610641da854b8c12152a1dac3b521b234a46d543b59ad20ed46f5450b816a085c121807324021934021877f08ae169c02d859f0a52492417083a1262e12b4217917b0bce1d8c04187fc85c31824285424194fa2ac404289ad05ce0b841778aa115822bcc1568240839701cc90083e10b3e461430381ca82ff01cc900845d08be0f842cf86070a824b3cac2908d02fe172a121c2430b0d1d7e8ba93b905a505fe367817f23bd10663af8dd88487016c12184188a13167c30490b7220d106610b80732402010c3bf943707c202d441983a104be4c5c8738509082209fc1c1846122f618a404185e71f71090e10b80732402016c05a859f101e007e039920108ba117ca1b83e10b3e46143038541211a090c93e85cb17020b4c042801f0831203e27284f508ba01cc0f783a104be4d3498b90e7159206040d68383250e49740d4808102422b0a00fc07324020214304859f0b921b3c00f47fd817e575a2c3c0b5015d011e02387928a970f842cf92cf00e6480422b85a70f1a1bf42fd8b8f0a8e091432283490d9e21c43a644e389c62af2018c0b5006202ba191c3a122fd072e2a0877f03961e4a179c155286e0f842a585e7068900c605a821700e6480401880430efe0c8c2c38217006201cc90080430efe0c8c30480b503de0bca2c3c5290bce45ec2568a7a8647)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x475c68940d98b3e039406c85c7003e03e4058802903c6506c0db801b22d601941f093650c12023c17b82a705e602b217bc0d907c2007c07c80b103c600f403293650bce0fc40ef808f29b602b206cc0f901ca0bdc83680b1015a00f4032917f07c24d9400f81e32836077c2cf80750bea1c64811940706da188c3ca842f01b21074863928f03220bf410b42ff93f227bc16e89e085ef03e4072801f234e02c401480650fca0b1e1f08077233e14a207cc0e507c2007c07c86090b8e003483b857f0012006c0d940f981ca0bdc9df82f7003e03940588029007a01a420d83e10b3e03e483b86990bf60dfc27e897681f3007c058802901ca0b1c07c82f707c2167c3de81b5003605ec8b582a707c24b3c1b680ad05821c640a980df05390bde00f80b1007a00a403480e5058e03e478982f728360a0c143908307c2167c96786cf234e1b0c322841b015a01d417f927d23ce105c0cf82230856056c47142ff8b3e003c20a916a85ef007c05882c707c2167c96780e50d9e469c3618645005203e48308f13036a006c0bd916b0d4a104417b8659053e1ce434686010506091404c95b913264c7c27292b71e490bde20d84f512ed03e68d383e100ee14a419a807707c2167c3de91730f5215fc3af80f905fe12a417b86008a53167c96786cf0d86477c3af951081cb04f4072419397aa09445b8412380ee023c8d3859f0cce477c8b540e5a5021824058801f0d661bac072819306da048a0c9c03d00521e140c9806515e245fc0bcd2230049048e78986090836048c32085290b0e05e44fa458786be26ea294c4df0cc6270c4e3855f1335048e78986090b3e080c320812306be23ba091cf130cc626a42f3852911de1eac091837d22d5048e17181228a532bbc51241239342094c4e540e5a50218241b686b30dd64a0430483e10162048c3c2806526ca179c2f280e5169e161c5ed94f70a51161e12885290e3a2de2072c0e51b75048e35986eb25021824058803d003e00a41f0806902461efc2c38623031617ac25645878b0e188c256412387c236ec26f8663024626a42f2837f09fa2854a9a90c68c8308bc86a8dba85df19045e38b9905de2eb2359c0b1250202b439286230c120db432b84fd06fa09a41178dbb09d254fc25786b28e4b188c304864d09fa431c47b471987c20bfca3646b39436277c4f582e90d651b1e4fc89ad04a6275235dd175277214aa359c22f25ba36ca0cfc59f09ea293437e8099033d052e07e80ff029651ec3de467b9d02475c80444ad895a54fa331c07d1d01190650489e905d2276a134c26913ae279417189d88c3f2e2435d8b8a8c3b44f4a988ae28b0f00f42c341dd934e286c50c8a1d142a07744e9458787c21794823838c8a970d64075452996fa09445ee450b87c210ac22b838d0bca12fa26fcdbb0faa1e5a262d5c5095b572c5198a2e88d71164a4a442987c21794af9838c883b037c27942c387c217941614419a18e1d1a1f9cb571ec2310438c8be887e319dca184217842e08ba1f5c3e1286e1f621e4cba705ca2f021e2c79123a61d3217ac2f5176a2f3a17ac3c505ea0ba45de43c597360b8c5d04377971e0914300434397f215645f943238eaa1be48e943018766180217cc56d05f207c217fc35906aa180217cd02306850bb673491d71fe10b9e72f876f1cc10b8661f8c3b0e3a2f9a156c9ad29aa28aa10bcdb31b7613443f441d98b3e006c352419f87c217ec1bf84be83030e841c340e581ca048e09181271ce505e617c8a0e816b02d458782ed17520b945e1411580d639ec9aa8e7281cb28244de82f913e502d61ad8b9d161d021ea03921b22fd007e00b859f016a085c039801f010e039408a822b074e215c09886e12a423f4c303817903de204c1cd819f15a62b5438c8715157219445684115802e021c00f8d0119fe085c07281150602161a08ac01f002e021c05a8dbd1eaa04549e78ece822b007c00b80871eaa02d46de8fcd03b208bc07280350cae3c641be88851f0d039600f8017010e33fc10b8fc901ca045411583a716b60b9c7e986ad12963f2a08ac017010e007c08a801f045e021c00b8fc91f0e060478c81cb858a463a0c0c01f045e005c0438cff0cae03943038fc91a02167c29d845f08ba3f2c84682fe81cb021c00f80171f9a03947c38017010e007c10b83a71fa63d5405a8dbd03b20814a2340e5803e005c0438fc901ca0456767801f016a005c0438dbd279e3d52072c01f045e005c0438f551f0e083405a8dbd1f9a076410b865703de039478c837d022a0dda072c01f002e021c32b822f08b63f2c090835d099205d2043c21700e6167c1f0920101ca188422880870c0e15045c0887f064610a2043c21701ca01cc90084530b3e48c4043822b02621b84a90817f82f20b640bc8283068e41ac199417986620cbc156906a810f02d4057801f045e02d410b80e5102607bc2cf923100e648041be80871e863c0440282c50789021e072801f045e02d440981ef010e48cc40286b906da29ca043c21700e648042cf80e524620df400f822f016a204c0f780870c5e190468d8cc919d214b428982c5155d021e10b80732402167c072923106fa007c11780b5102607bc0bc821701ca167c918801f016a204c0f783a1008601cc12f934d262e26940c09223010e00920bcc3a1286e0f84039859f269a) (ReplayFast.packedGroup 6 0x7c113819503460cac85382f2835f01cc056419bab1217d405640bb803e036411381b909f2431c05d85c3054102ee00f80d9044e03940dc91a70a4a00a417e904901760a4c13890c709f200f4178819b078a0caa0cdc3e1003e036411381b92402039494882bf052641240149519007a0fc48d3859f069e0b343029357039e1034069c4f901c625da05dc01f234e149401482fd04e2089ca8c83e1007a0fc42cf80d30d96170ca029357171e180414e80bb05b2066c1d985f92811066e2cf80a106ed034e00f91a70a4a00a417e8271044e06e486384f9007a06bc178819b078a037420d80d312ed09c601e8029044e0f84141939504e2006c16081af24021b2c230841122f10bce90086a902dd0bc6414886b04aa20320d7c227035e0cac00d82d90d524802176c42f01761dea161d5f118750a865f38b3f04aa2b82121c59f259e174c10bc6dd14dd039600f80d9042e1e7427e80e5003e036411391a70b3e085c2e685d1011e1b74365824307d61912121c3e10856115c25b916b096a0044161421781ca02c400f8627015e0726a1b83c08383115c1c541a5856a1a7a0cfc135065d03de83990550019039600f80d9044e06e427980e501ee007c06c82270372167c0588073240600ac057920102060c7c1c4899f27ae4a441768651032a067c86484e9042e07240ed913d0e2e1c8457b419f833e0fdc2c0419f8c3a06061fb821703b6072207bc01f01b2089c0dc84f301ca007c06c82270b3e03dc2e685d1011e1b2c0e0859f22d6195c03980aa81ef0364072819f01ee060436581a508c10606072819f01ee0eec00f80d9044e02bc02181810c7610542fc82430655060606c801f044e03940cf80f7015e010c1dd83e108c21aa419585f924460602121c10d05b103de00f80d9044e06e4072859f22d601cc07b40e5803e036411391a70b3e01dcaaa920107d6117422f80e523be4d5c121419f803e036411381b90b3e067c2e685d1011e1b7436581b7054248040e0c4610c6a10441d0917f000e4a8c022911f04e22ad40e042a18012006c3b581b3156a4a3a0cfc01f01b2089c0dc83e10b3e067c365806f0b86200c96782f126ae48040d2c41114f602ba0cfc01f01b2089c0dc92910542480429280af033e0bcc07c81a5032a15b417642f3a0e61a2419582830d520b62178d3b710e50a86004801b065205720ecc1d9142d085e6e6887d1b950766515872713f106de83990a30019065e26e84d11f3608247354115822e3872086c35128d903e65a783f30a86211c12a8f610e42300a07bc115021a0ffc8eb8e1c81b3007c06c920301ee193409b40f781b2007c07b9589240601cc900802b0452469c1f0859f0fea04dc1b684f905fa117c292876327ae0ac40329365218e179c07c41938bd6064a07bc01f01ee149406c9203234e189c0579437032d067e2f5956f227d065e179813681ef03640399201003e08a490183e10b3e4f5c2e6857f0c120ac43739077156a415432392a30f2a10a407b40f983262c9a07bc59f0b9a18241b6801f0306005c2d585d5015e04dc07b853b22f613e42f38641036e03e40cf819705420bc45f141b7836e4324393871b164a2eac1728bc4836f06dc0cb835f079106de5908b1505ba2c320cfc0f9033e06dc27f85590a2e1e0429b41b797960b945d8419f979a0b945d94197840e3e947278f9e81b3085c3b380d882df0f8401e83f10052467c01283752401036610b859f07c220ec876801f01b2149483c80b1007a00a48d3813d06da06a41b380ad09520a040f182b9035e01a420d816f03b213d40ad917b032e1cbca7a85fa832f04f4311874b0bee289c19d416f803e02b41f0803d07e214948d381b723be05bc0cf8196878b17e440b9200858f02f40fb86f90789085e058801f01b2085c01482630a4a469c09e82c705fa108a163c01f015a04f431180b101b2085c014852504f20a1c0cd86eb083202b409e841d036e0bb210bc0b1003e00a406c8525234e0b1c30482fd0276509c10b42c78c4604f450280ad027a188c05880d9058e106600f85f507c200f41f88418858f02c400f80ad0bea01d409e86230052036429291a70b3e12b42e482c720c21af417584f5045e139450b44ad816203642cf80ad0e32007c09e86230a4a10743468287095250e40cf94ef142e02d4272822e895300a429291a703320bf417644238c120f8401e83f1003e3c4c05684198782106210bc01f234e14941f0803d07e2023c17985c50c1202b478980750cae0f0415f837d09f20bac10b441d8eaa135c3a642fd87c200f41f88077233e0bca176c0750086206c32b4115822a0bb217cc00b28dd0bde55a82b505f10bce03b852e85a327244e3871b13810afe01e83e10bca108c1c642b18b8e0cd400642a78352406a091cbbf174a0ba45fd408784be021a06cc01f01b20bcc05880610246171c60c800c8247036415382f3016200f4031917f15ba13f41f093650bca179c12f801f00c20fc409e8623015a062c09182d106da280c2568dbb1e7656747d34123811e536c1e582b1057e417c09142f381b202c403187b6854f036400f91a707c2167c30492cf054e1b3c36188b9016200a401e806100c652240da936522fe191400d81ce854f167c96b41b78c12007c8d380b100520b1a06cc13d01b103e65898b0b05ba2c72072c05b191a)) (q (ReplayFast.packedGroup 6 0x2b406c865708a2114c3389357039107d600b801b104200d432b837d03020d7c27d8be705ea200483983f2839341cc1cb905515ba48720cfc0b50036007c00b859f0ba2147429280ad0cae4584645934919cd05f659181618e422c820aec15d07e619cc8b085388253167c82485d0816b036400d801f002e167c05a8073240608a49eb80a109f24a448638155025219441b6884502fa187c0b0861d049e2d0c5a28715168105860328160825302d400f90c70b3e4f5c27c801b20920e5c60a8bd50e46304a05ac01f033e089c1b6819f01b202b486380b5002e006c101801f044e208409484f903ba0d7c5f381c910020fca0e4d07303921db417a41dd9c82475c7d541c986be07240e9825c839341cc01481b50a0e13cc2718be50ab62f8a0d7cd011a0a4d54683419f816a167c2e8419b833e39041048f7c816b007c28e801b0b3e066c05a85c5015a01d41f487b101d5048e1af8122816b066c3b6801f0a4a147406c80290036005c2cf80b5015a0fa401b84f9218e065c40087b116ba0dbc81481e328f9067e103821b1c61066e00d83970036005c82484f9218e05840cbcfdd23ae3972072c41301c9036606c801b073602c400d801f002e4e3c901822906da02bc32b886508ea19c433981871a21062e7e684dd1fad04a672b8fd71fbe04a47d7418180fa390206cc01f0b3e037c00d8017073603640aa84f9030202bc8638657133e05820c0c01f016213e411492912406040c03980170036055406c839b030e17a40758ab5218e06040fa418780ce05847b0936a82fb267c29c4161982e305438a8c1282ab3f4c7ee93551fc5036600d801f073614944d8907101b213e4863881d159209545ea40d9803e167c06c82290b9d036600d85670b3e1fac05540b5a0e626c405a832b01b1039606e8438816b41cc4d880b481b30ed4117401b803e006c9a280d90ed20f842a08b810d32181c2cf887f259e14848d380e5030e1bf40d8858d23d2194c9878a8f0c89039630383e10b3e150443f8b81259e14848c291a7251e20ac4d9872f29920c8c0f281b1085a12ca06cc01b0c0e167c00f80878a42172a00dc01b010e429c3104087803e021c014801b03f20364147828b051a016c2fa919f1a2e332465895f902c209149da40d981b2006c00f80e510c248cc086c229015903961f08087007a0fc400f801b234e167c072836c81b3429c06c40f9850a1e4a076d3af0905036607683e1010e00f41f8801f003607e48d3859f23b645ac229845122c24d5c39b93d70ba20df427d80d90406190427d82f5026609a488e807d0e7903b61f08087007a0fc400f801b234e167c072c7cb271e14948b087c881ab0e2455a82b5204624ea043c01f010e3b0405840878036007c8d383e10b3e021c06a90a723b5035600f801b0b3e035406fd3d70161036633294d681ab007c04391a70a4a458407c40bb90760dda043c29507c2167c14c9437048a4b9a00dc01f234e0f842cf80d9044e0394014803d07e202ec3ce9441010e13f400d81a506de0d341a5883b032e0cfc28582408037007c3ce84fd0052089ca2083e1007a0fc48d3801b0e0e065c06a864508564e1206ac22704e61b741958351067d006e00f879d09fa006c0f18029044e5104ae183e1007a0fc48d3829d085e061c06a86dd0d96191422b82ec81ab508472585d28037007c01482272882570c1f0803d07e21a7c8f381b30036034c1f0803d07e202b40aa8153053a037c217917881a7089ca20817d2405021e2cf801f01b202ec06980ed034a1e7486384f901ca012c1f095e901aa021c1a5818a81db480c18f93d681ab06943ce82270306167c00691e720e6420c182831727ae50842e980ff216257840ee40d381b202ec07280d501a600f41f0806526ca45fc076841101f3480432b81ae81db007c014822728820f8401e83f1234e090c2f38217003e00a4113944107c200f41f8859f27ae02b40c58853021a067a069c01f01b2035405d82830526066c3ce80e501da106c06940ed803e089c01481b300360a4c2cf8433082245aa06ac0d90176039406a8087803e00a4113944107c200f41f8947b03c6469c2cf806526ca45fc043842d0486179c0c580732aaa4f5c076920081ab007c06c822701ca02ecae183e1007a0fc401494410d3e0a7407c80d522f103e600f80e50176036401482272882106cae183e1007a0fc434f829d03361e7427c89770176007c06c8227001a066c3ce90c709f20394014944107c200f41f891a70b3e036c21682431e2a1b2c9eb9421031617ac07c86ab0cf60c3c16795e11429066e00f80d9044e02ec3ce80f6832f167c36582cd08d505be0cb82e704123e442638f8e8177039405d801f07c200f41f8859f033607240e081af22d502ee00f80e501b2089c0dc83e10b3e02ec0b781e3032a1bfc1b7834d06961814a3680ad03be078c01e86690b6a0e1a0b7c01f01b2089c0dc8525017626c4072802907c2167c0b7829305060d341a48605007a106c071806906fe034a15fc1472a5105be00f80d9044e039401495190372149405d89b109f20f8401e83f107120dbc9ca82b7003648040b7935704e310440e7c40d12ed05be31d905125f502ee00f80d9044e039405d81a3032a073c13890a702dd09c636582cd0655073e00f819507c2167c0e786cb0b865014180816e839f) (q (ReplayFast.packedGroup 6 0x1e64006864d01ba028408980d281bb008c019859f07ca01cc310801f005602d4901864d0fb2034e06981368067008c00b801b00b600e401986e10c42066c1cb88230b8e223a019c02307ca02d400b801b00b600e400f859f016200a40568075006e00cca2f817d02aa03740d3865708ae077c0f1805b00ca05bc08e815282df53848eb8c8a82a70d14322906f295503760ef81e3006e517c019807500520f942cf92cf28f6054c1a2806504de141c84585f701ba18ac31c84bf0dce089c93e415587ca05542e382b1001a479c32683250f4e57844d4415594220bec28381b3044e0cd208fc62b0c721b9a08ec5c70c561b7483a819b16522cbc2ac8b2a82270a2414c81f081cb3f347f2818b07ed00ce83e906d0ca61a7c0d386e68047007c01980b50b3e56640158229240601cc00b801b00b600e4011906d01ca1b849c6877708f211fc8308159015e14e403281131fc63b647c68dbb14aa3c82089c16f2a5607e4103824281cb005c00d805b0072008c83684f902aa03941cd8ab5251e431c06b40e5803e00cc863802300ca005c00d805b0072167c05a959902aa13e4114906d02de064c5934033802e006c02d8039004641b405a859f01ca1b84019807507d200d432b867f0fba11e408985c703b2047c08e84d305c1044e00b801b00b600e4370819b00ea167c1f4867f022500ce07280170036016c01c86e1004600cc10185c7030202ac1018187104100ce00b801b01ca016c01c86e1004600cc05541138b3e173400f80170036016c01c86e103020edc121835f0ce617a42f2881f2956476a072c0170036016c01c802320da007c0728203044e171c41081f509f2044a0fac821030202ac0c3c35f00ca2f5a072c4f9015a039401180170036016c01c87dd218e047c00b801b00b600e4836816f80ca035a089d0c7023e0b82072c0170036016c01c87dd004641b455a928f09e60e6c0c3816f01ad00ce0cd882103020d7c01940d798262f5438e80668047007c05a80170036016c01c80e50b8e0034089807324060c9401183e90eee0ac2011c017003e006c02d8039016a03942e3800d20e6044c01591e7223e01cc3d39203064a167c05780d7271a11e423f81590a720efc2f681f5004654ac12184d31fa5090e1af8b210e362c92011c0231e3e291a0fac1972a56081c0fc40d7803e02d400b801b00b600e407285c7001a044c90186ad00e60c9427c90c7056217b40cb80d714f2094c5804197a8f21d3c55e41959f9a3f7c9aa8fd68227007c05a80170036016c01c80e50b8e0034839911f23ce167c056807507d2195c40080b1005253640ca819b056220840c080350eee19fc8ed82d11916044c6634195801a41cc32f805b0f960c940cb84f9218e1fa4af081af23bd061e1cd8b27165e1c9c58c417d9cae475c7eb411fa51e0d641ab811e81cb167c00f80b52b32039405a801b003e005c81d8203044e20840c0889106be2fbc5fc855f1581039600b801b00b64efc01c40b58b3e005c00d805b0072170c00f851d0a4a02d4352807502f902d600b801b00b600e42e1801f00de037c0c381f520da065405680732406015c03280610a4e02d4072847f25bd07d600d801700b600e42e180df003e172412181f5015a480c23f824f1fa6134c150424f854254ac0fc835f040e2c7a121c5c30b921b840fac4f9218e0a820c3c01b002e016c01c85c3015e037e2cf83e90cae1f043c440b589f2431c608405b80b633fa01cc01b003e005c2cf80b507ca00e406f86090dfa20ec3c48b8f0bf64f5c39b879d0ba6141c2a882030c720b4c8ae8315036a04f4014839f05de060206fc039003e167c0c3801f01be00e405a81f5006e0f04a2f828906dd072601b945f034b0db40d2836e830f21542e84039816a0f9400d859f0072182437e87890b9500e605a824f00ea188406f801f0486167c01c93d70036005c32b84af09fa0e5c0cb81c9030d093e00f859f00724f5c05642438b3e172c01cc01b072e037c05a801b003e005c0fa80390b8a0f0405086710ce63444673884f191500e605a81f501be00dca2f80750c42007c292851d00520f9400d80170b3e4b3c3c4810d0e06065c9ab803900d2520482484fd0126062c5ae41f5816a02b4326801f0a4a14741f2801b002e167c0398621077e169c22b81c1195e224c680417d815a04362cf80730d49037e00f859f01be007c05a810d00ea188400d801707823404a7090d91a21043600f859f021a4f5c055410d803e02d41f2859f015601cc1df87d9038102d62cf80b50c1204342e54129840655dc31182ad1121043600f817d005204a405a86090036167c28e85250332043403a83e9006e218432b8025259e07d43c4421785220d341a48880821b007c086812883eb1a8c8ef841508c105f60be8128833f4b1c448417d803e08a4058415d850e10dc3bd4129a5e202d201cc02903c6065401c947a81b3066c59640b58036007c00b80d9005202d40cf938f04524e340fa8017003602d400f819f04524e3c1b6815d2a5604a41af81f9040e05f20fcc4d31f0d057605a801f033e08a42cf93d7271e149428e836d09f64a44094815c83eb3f8c7c68dbb01de3c820cfc0170036067c1018821016a167c00f80ad042e172c113836d03ea20040fc84c1072e061a10bc65708a6147429285c516d107e600d80b5003e) (ReplayFast.packedGroup 6 0x2cd40428a0c834b3fd48c08e60833f36cc7c8819d86ba4af20cdcff51fe649d47c8418f84163e420c3c117023639c20bec1171ce2044470d40df8e26037c0c790d506c606740be8db306da061c00b8ff71e4a36cc7c8823b058a066a0ced0c709f23fa40ae811b142e04aca15846883372efc9d08b6a831f037c00b90d51fee39841b18f91031708ec104825a824739e48eb900481bf1c4c00b84cb01be062c0be822f06da1ae40c78455025a480c0cd8489024622647b2419b825a11549f38019015e1bb40a6809b0add063e38986b9045e005c0cd818f02471bc4091419b8e26005c301818f032b1bc45fe418fa4b23caa0bec71302f9062e06f84cb0e26005c0c786f103160654117836d0d72066c091c71317fa1c3c8e495a30245066e38980170c062ff20cac7cf2a85062e265818b01bd064e101807e8317063c1e886f109aa062c1518f08831f005c733801728b23cac6918d21155a0d8c389818f045e0db410d8b1e831f1b849f5812f273e174c0dd866123f9062e22681430935037e265871309f2005c0c586f109aa037a0c5c0171c9e3fba0c3c12d023227e20c0d5a30e121a8c1df417d89f6083a0bdc13104564f9c057416f8212263a0aec36d0d722f9a091d0890506048c93485ca82ab08ec0bb8b9282a738c4a928e2081bf037c61f835b21124abc5ae414b84723e8a06fcc3f29722f9a067c24913a900ce3298033036d021e2d0855480df0b8403787270e3e3142037c2e117fa1c6c5fc405b8772114c22893570b95008e6138c2b0e2a30a200fc18f0a56006e03b83be802f021c00f80230a3601bc03a859f0c0e006c00b805b019e037c36786bc81bf033c011806f0036005c02d86070b3e0fa4967811d003e01d428d934501be0db435c84fd010e14ec09c8f13029627dc2728fd28297167c09c8f1303b2194c35240df8046037c00f40cf804601bc00d801700b6181c2cf83e9259e007c28d8521019e20ec0aa879d02961b3c36187410e76191487682710cad052e011801f0036005c02d806f268a14840aa879d0c0e167c1f480cf10764b3c08e933125b20d9c0d4915d062a0ae498784f50a1245d4a64809f0162056c1b5814a819f008c037801b002e016c303859f07d24b3c08e801f0a36148404381550d9e1b0c3ce864502a600dc0f384f5019e1964a6495bf013e018c92281cf0cad033e011806f0036005c02d86070b3e0fa4967811d003e054c0f381550a4213d401480870d9e146c36186450f3a1d7c85b81e1268a1f1c91787530d0a15cc9648bb91236556406788b9027a1ee4adc931f132613947e54155804601bc00d801700b6181c2cf83e9259e047400f9345218e037c09e86230e8d021e00f80230b3e181c04341538046007c9a280b0827752c435d4129875e561208ec70110cd044e26d8440821f155c08740f785660aa2072d04901ed037e29087ec81bb2a8c01140d9863a164206ac51d0f69034e28c8a8a80db01b41d540b5811e4f62055c5011209025e1d885f28127579405d406f8046007c9a280ac807301dc8ef83be806747a481681e50019008e00f80230c12025c055801700360e5c011805b0072024c14f86d70daa182400f859f0b9201bc1b2821722ba00cc0ca40978046005c00d805b0072024c39786d70c12007c2cf83e9216e1e242fd8507012e00a457a8366812f006c011801700b600e4049872f0b3e18241f4801f0f12566414f86d5073603740be4093803e02d400b801b00b6008c304859f07d200e436b8093012e1b0c3af959903361b541cb8b2d033a077409e862305fd025e049809701a6007c01186090b3e005c00d805b00721b5cacc819b0daa22440148a110a0e04a40d940d3802e006c02d803900461b5c2cf801f0c12024cacc819b012e0e6c0cf40b5803e008c30480930157167cacc80ac812f024c00b801b00b600e401186d70c12007c2cf8729012e00a405583e90bf6141c37581b48157007c04980970052005c00d805b0072008c39486090d9e4eac34681b5050a0a0c28386c4812f005c00d805b0072008c39487390b3e007c30480932b321b5c36a80ab216e066c3ca81810dd60e6c04b83cb02763c4c4f489db05ba27ca04bc257112e4d548eb8e548127005c00d805b0072008c36b86d50c12007c2cf8365012601cc90180b5046a034c0d78097015e015c06a8526812f480c03986090b3e0fa42ff80d5012e149a06ac51d0c120b1c09b40d38a6202d600f801b0046182400b805b007201bc2e486d7016a034c1cb803281a7005c00d805b0072008c30486d50b3e0d940ca40b58036167c0118609002e016c01c87290f120ebc00f86c30ce24d5c1b285c90d9e1b5c36a86eb05f20574346409380360e5c00b801b00b600e401186090dae172406c4023802e006c02d8039003e008c0499203063e0db2049c0170036016c01c80b50dc20db4011403381260a1401940b58046005c00d805b0072007c056807501a602d40e4801f002e006c02d8039015a01d406980b500460fa414f859f0736039406e80d501bd034e00f80170036016c01c8023015a0fa403a80d30226037c15a86b682270fa42cf883b0349037e2e3800d06320ac206ec2f7258d034e2e180de816b167c28e85250b861a92019c17b23e5008e00f8033005602d4114802300e6188400b801b00b600e41f2875b2406)))) (q (q (ReplayFast.packedGroup 6 0xe149b385d50b0207122b0c5610aee17541ec84eb0492162c2048063047a25122c5c6170b22397411e858a8b2308f48c58e810b17139c2028b708aef00a42ea857707ae4f849b38391070a16042c3c371038a0e0a2c0c5d5003a08f441a41c5889e18dc3379571050a0a440e29481259115de2bb858080db45c472c806d1ca916068b88e568aef462c2b7d2c31cb115ae72b94991ce9054e0a980a884d7050470a4153815a054c13542e58c2a42b46ff84cf0baa37e421382e51c0e0d8c3788bd7297230aa172c615215a13c436a90ff18160ebc9e3848282a7054c1ca82e50c2a42b42b595a92a4a38da2b5d5a91c4d0b96172823d07aa4d9c299856b29861e7a2b5c23d07aa530c71542e5847a054c1ca85d50ac20f6427590ff05ca491c74282ed86c6139c5ea82ed16e115868b895a91ca90b968b88e2082a7054c135cdf32a4a37d20a9d17102a609ac0b841538baa08f417281d702a64d9c299856085cb38849b38391256e382403b84551e6a55c47a49481127d080627585e083f7549428440058232030c063800503f60b94100455989d6450434785e0896f45042f0865d20ca0bea036c3d500d90bee17d84b684ab438c12a41dda1c607722a7d0e31009150e871856a8a6f438c4094531a1c615da297d0e328d514ae87194fe8a53438ca6f4527a1c63ffa117d0e3045d146e8718e668a2f438c7324511a1c63532285d0e31c2114268718e328a0f438c73444ffa1c63fea27cd0e31ba113ce8718f6289d3438c7e744e5a1c63e52271d0e31fe91376871900089af438c72f44d3a1c63fb2268d0e31fd5132e8718ff08993438c7f444c7a1c63982259d0e31ff112be8718ff6895b438c6e944a9a1c63fba24ad0e3200511ae8718f2688af438c784444da1c63a42222d0e31e5111068718f2a8873438c7804429a1c63322211d0e31e4910768718f228833438c7964413a1c63c621ffd0e31fe50fde8718ffc87e7438c6cf43f1a1c63e3a1f5d0e31f0d0fa68718f908793438c7c943c5a1c63e621e0d0e31d690ede8718f96876b438c7e643b3a1c639421d5d0e31f910e7e8718fd28737438c6e5438ba1c63d7a1bbd0e31b190dd68718f42869f438c7ae434ba1c6388a1a4d0e31ec90d168718e62867f438c647433ba1c63b8a19ad0e31db90ca68718ede864b438c7524323a1c63b6a18cd0e31d9d0c568718d628603438c6fd41cda1c63b8206bd0e31dc9019e0e680670e3e035a0efc23b03bd0bfea928d4685fb0f7c22783be85f7092c25a42f7858a38d217ac5210e890bce1b1818a84f3393c7394197832e09e20cdc6d703350bc64c68a3e85db57a414293ee85cf0db45b542e180c625ea167c455059d0b764fe806311e50b461058e0a859f04b424342cd861e0402163c08527f109e613c8b00857f116c1df4279a46e2c720dac6fd205617f41dc837f21e506ce1b890130a9e06d40d982850cca089c13c42b38a820f848d292cb08650a861f282a083ff082c57f4003858a483400181fe85634adc6a142a98d3a36c40848d7a85470efc228841f0c5619848ee42a18dfa18342fd429f86da1ae44b2429d929a259416e8958853317bc1c64271852e51fa137d1c1070a53a2134c8d90866117407d418f828e063a12ec6a704b9007e16986a7003d097635483be834f03f407d82cb0172069a12dd59315f505be389860d02dd09567528eb50a26075c7a7424f846624b2121c1e723cd07e68c08fd883c708e411e8e3c836f430c7c295c8835f08e411e8f9c82f30e1c9b48178834f51ec8f341a584064e320cec12d08aa492c1218486831f050c6ad416f83f2063c0b7807103c505beacb8071033a063c0d38ee5028e06dc0d281af271e08bc1b686b902de4e3c35c836d045e3b940968f99023208e44e68255131d06960c7819d034e06920dbc18f033a069c7b3851524e23e620b7c1591e5a21a40b741a780e206dcaed81a71d4a4e3c11784cf297506deaed81b7271e093a12cc1e71539093e127822e84af0464477424f828e11120dbc1b700e20afc127807102b209a40748256849f0f4c931824e836f576c013807104b606dc0af90af04de4a8454e81d3035e097412c426fa9323d54a2e8f86836f096c03881b704d34a841248147149e097611c823d1f2d06deaed812d0dda23640a386ed017a265c53081b70a2a299c08c822f0db250949f2425b80e203a45b6825702be42bc4c3425796da051c533424f9f0e1dc478442438da21e0a024c28f051a01242c1419d831e132c038819d031e078e77083d3028e078c048419d83f201c4aed818f04863b6c0a3824f033a08bc1128f8f041608e45248b0504ab424c1aa926a849f3d7428a92711f1d090e0c784c909ea08d620d8c30842f1d541a6874a834f14540d340ff8822104c07f41f98996063a036c1f900d9083e11e8b7683f3451c24a924c83eb4d0c41841e384723e520f0caa115620b7456041df83b609620eec26d1eb9073e28892f2833b3b6c0ce8f8e8393046498d41bb8b161d942ca41b7884e3d520d7c203043a574411741a7a4e23ad20d2d1811cd1063e871818e833f08746d9419b86361d520c7c19b00e23b740db818f034a01c476e8ff5035e3fdc0d38f5f271e067a0d7c071035e3b720dbd1891b9906be950886f1f95069e9138f90831f06947fa818f1fd2046c27a841b09b6) (ReplayFast.packedGroup 6 0x38426d85c485e3491c26d9465293e07e411e85d5011608bc178822505da0f542ec8aff0416115a1eac97b0c06186a178c23d0baa022c17282ed823617b20fcc08b03f2118c8c0801a83f308f48cc83d50116181c00d82ed22e207e417846078836136caed86058c0a100c2038c068c0b30c42028c048c07155c08941f983f2530c29993668c0313ac9c7812d0bff06742ac45f9872a4a322fbc2490beb2dfc2038b828be70e5487f45ed8256497a2f5c4db0b0d17a608d92d28bcf555411745d9a902093414987a484b3050412c42bf87b20afa2e8c249128117162e289788b8f01e405445c5880625a22e1c4db0b21132e27384db099516d68ef8f3489930eac8c384c88b33117422f935724f9164607085868b1712fc27792568b0f15dc4b885818806260a2bbc40529c9044e08d84db2966031c35786b510f6044a1c5c38b2a4a0fa22acc3d90ab1158626d843c82df005c0b7410d87a20432094c3b9025114be1e69484893b029c00b449982ca48ba235c45d265d0d861b08016887340f400b42a5854a005a1e8c60b002d0eb603b811700e6041470a8075028e37c2069c0d320690e1684487090d46120a1c0d08d20690bc68c08dda85db4604269416587b6005a0b1c12d045e0bb40b1811904da0d7417889d882c704b411782ed0391000e00d825500060e148cc80af01c205942ea83d1049208f409688e9248e0e0409f8163289e1bb449e800b060e02221c0c23d07020eb46d343d181c20bb422a812d00e607249238db707a2051c6d983d909d61e2c1df43d18702366a0b2d199025a175411e824911d249340a381651b2213ac4a143ad8c2a25121c2c00307a20e148cc80e1047a04c42ea83ad248e360411582491ae6081449143ad8282041447183ad11d10f461c291992ada08fc24e8d72870b466411f8d7085db09f432f866528ad0b8e49b892905c6249a001c0a7004e1754124853105da000c9c68203070a08bc7bc84f3232a13921c2c20306ba0bf6096811911d2096c178d4612035000e001822f1ef213cc272852f2329000e2a7835d00060b6c29885d50492046412d8b9105e2050424e845680070f541ba800308710bb69238e4306e90b9695b843884b3051c211425584aa033e0678259271e3b1ca528eba84b3033c12c85d5014e038412482e504760b9e4a28405127d0b968808d5e84b30ca412c81cd240604b495b844c84b34e3c173822e841f087482140cf819e083c12c812d240646646d28e431bcd09668cc8d7f047f0504926420f819e4e3c01585d5041e04b49c6920304060924070823d29ba36dc08c88e8841f4e3c2ea820f0452038411e91992ada4adc1248d73040e248a107d38f047a4664ab69127047d033e05380cf041e480c09692b708d5083e9c7822f047a449c27f40cf84b2033c9018229025a00f49c7822f047a00ac03985d5249a051c0a0842307be092422b8179040e4c8449140cf8baa186c11e938f045e175408c820f025a033a107c2e7041d09668c5938f045e0b9c2749203025a4adc209425585ca095412c8171298235a212cc255015e07bc17681d704b10bb612a80af03de35749a1825981c2096212ac2ed004e029c1929247039a3de4117821504a90bb6053832885cb0b94176817123323694102919485db02bc0f785d505da08f40eb80e10492244a176c2ed07aa08f48c591991b160bf4048437b8806101c4b842fd80e6051c0a08d911ae213ac3c582fc85db07bc07482ed03ae144c574840515950bb68cc944b1b290b9e10e94dc85cb0b9405380271ef208bc2ea823d2722009c7bc822f02324adc21c812d049223a499089ce85cb029c1728171248e13fa172c5d50c3603a417281d70a26306c0328ae885cb13cca6e8203043a574411742599242101448c423fa56e3602107d2b70889000e2ce80028037175400d84d71bfa083c172823f05da46246a7839504920b9c996825885cf135c290861503ce0e542ca8e7323d20d8c40c82e685db006c6fe820f09ae175473682ed2316394c1eb91891a9e00a41c893e126ce4da42c0838285db006c7368dfd05ca08fc2ea918b1ca60bb48cc8d4e85db135c1c8932d049239cc5bb84e727350b9600d8dfd1cde46646a784d7047a16641ea91711ca64d9c29985d8841f006c1074259ab5239aa107ce252a4a38d20a9c37b1cd5006e0568153003602a2036d1491cb9007642f8976803700741ca806d0036083c172401b803a01b41ca80290baa0bb41eb93e126ce096429f90ff084a381c27383851bfe1b4c1e884990c7611446f885a900350e16036801d072a0bb41eb90ff1c0e139c1b193670a7e4f847018c7918ee1754275842b1bea092411d820b10722d9c58082fd06da0c6c76442ed80da37e43a1806d003a0e542ea83d909d643fc70384e71bea092411d8b70841f0f5c9f0803d1f5901b600e839500da17541248615041d01b600e806d26ce14fc014825927c20f5c1ca85d5047a0bb4369863b08a209242d483bf00ee42441c242ed8a66160411e83d505fa165c2ec406d803a0e5403641c589e24e1a036c06d047a17541ec84eb21fe45c41768e5c803b00a42ea81c518f200747008df9079a52146fa401da7c24d9c1c88587003a20d411d8df4838b00a42ea856127c24d9c1b88249038a0e0c03b9091047a0e163f9826b828e09aa0e2c39107ae)) (q (ReplayFast.packedGroup 6 0x44e1058239238a481c6d78dc080f74adc000811300f605268c48d8080f7044c01e81ad00020384039808b053201ec3368149023236dc9c781bd03de4b6c48c891f0806144c48e84cf1ee50526969925b1bc5044e95b803d000203848c481491afe46a40898d850cda18444bd4149a31200f41ed81ad00020384039808b08aa0a641df85a507be044c6f0889b1b49044e287896f080a261a03dc9690806492a01ed583000306b40d2841b0002155c053803d09a617a495b84e300f6111201ec41b014e155c95b803d00f6107408d911b02260ea4a28407b88b601eca5d822f02560b7408d814902f101ee1f284c109b643e40bc403d82de13d4265897900c63012000c1a5035a00f405384d309b6046c2f4911b104a030c21e84e30746110c26e8001084a0f9491a807a807b106c053816d007909660958225137d05b61f292b704b2107426d811b2706158488d816d08321094221923484b30f9422d825909a2136c08d93830ac205b41f683f684b3116c93a91a907ca0fc41e284db0236158437e94af02d900f627a8259007a0e5c26484db180900f61f0803d04b5096626885e907fd06960d681a5014e4a8412c84e9238a139212cc1a5254206b40538557004e09e412c42e189da032c925427980e615ec2cb844f07ca09e41f590f9098252eca2882e106e909e611c945d238a0014170852884b306b40b784fb04f2096495b926f082509e6096938d059e492c32e88d3173e107a0d2c1ad014e06b403981a5256e09e42bd85a507ca13fc22284e5025a0f7c11c8337076a471427443b5a6ca177c2f88b76866f01940318337023208bc9c784f303ae144c48f433791f223a4472855b0bc617c44c44279814e138c0a383d324c613920d2c07304f215ec2cb8027014e4adc0d283c904725174002817105c34e3c11741a5a4ea410c0d2845684f3029c13c8841076a49d41f54279807a09e41ff814707a6024411c83c884f30f8412dc50f24ea0fa4267814707a610f40b98091084a094ca5441ad811602a486281ad04b64a8420d8337072a183c603425ba18a06b413c83e50bda106c95b825b1cda49ec73e84db296611a4061843d0d5e0e8c1d48001084a3a0427792c084b70b847378e1909b6209422d843d1d0a109412d42e1a4ea46a471f861105c20f1a13cc2791cda393c73a42798ad6106c8d482790c220b84603427984f239ea2b5c4d71c9e131a0d6c8370ad606b4950856f218a0cda2b7c4eb04790cde19b83b2835b43142b5808b015a13ac0d68e39047217941c89367055615bc2a392ad106a15ea2f2d4f91cad06b627592b70bea0e449b393e1085e10ac155856f29d606b42f2857b1c3a4df444190a10f8a1daa2fac5f529f239622fad27529f238c22b7d3670bbe0aaa2b5c08b015217d42b585ff25a615bc08b8105084a109c9f08e0e8bff4adc70a91811e6d15be267843c8ad715ac950856f0bfe46043e68e548adf4b4c08b918707a6222c718456b8bea0f6c2b5856f0bff431473b456fa30239d493a8e368ad7022c9698103022e17dc2b591870add17de1c893e12996236492a82688beb17dc95085f48bef17dc86284c68bef461c86283b28beb43142f6c517068a49d428442998af604b414c80af09d617fa14cc12d01c20f9422780af09d6450410092b50db21974343906525be12d414c839c8847051c15984f10d720db448342b3899e051c48740ff87b60e3c15991a5299603fca8e826887bf19b41fa94568757462425642f1a30e396a172c4e716b9096e27790f2847f46246ee423d872a44120ffd333249d07e698c844082f3134495083aa8007175404581f902f208f40ff80790492096c11f825500061484114938f16e6029c35c836d0d9908fe12d823f03fe05e48cc92b7014e35ea12dc5d50116092411f81ff00f208f40bc81f905ca09540018521240608a49c78b73020608bc35c836d04b6081c95b845685cb4adc20e423f83fe01e411e817903f246642ea808b047e106c12482f105c90dae05380e085cb092420d83f10736164c117835d040e046412d8aff06d627420ffc179011607fa11fc1790116006c0fc8003025a480a0bcc5d50116118c20d823d047e05e412482f082f317b411f807309b6519411e8463083607e42ea808b015e009c9bb95a922e208bc2118413045600f41ef824908ae2dfc4a08aff09fa4c8410286d702f21eb417245ed847a118c20d84db0baa022c2fb823f03f2022c05784f98b260f569bb822e85e3029c176c0e1128108fe231841b047a17540458249015a136c2fa41f98baa022c11e81f905e201e4176846300064e3c6db823f0492029c1ae84e5256e081c17e8444847f46640fc82f105da118c03c808b000601cc27c823f1b0256a43008de285db0bc40fc919905da134c0538dda85db07e420d82f1047a175404584db28ca0f542f682ed014e11122f6c1f926ee36da1eac1f9083646641ea84f885e3022c178846303fd0bc6045860703ff431400d41f9811607e403c81ff08c6000c9c785ed05e2029c11742f183f2022c0ff84630bda466403c8003271e01cc11e85d501c2565c95b8d750c0236cc12484cf128a101c4a141ff83f20bc40ff80a7083608f42ea808b0c0703842e841ff883608f42ea808b248e0d3c2f6822f044a09240ff83f08bdb08f489342f183f2106c17880a707ab) (q (ReplayFast.packedGroup 6 0x4001808b27c20e44124842f265a078c743894106c6406c15941238006061c969812282a7000c28d91d7095103f607e80910232000c03581e328e238f20a4c52b00d503f6048814901fa0f5c1ec90c505e105260488001000603f40a484eb2a8643147264149a18a024407e800301163934178812f0bed03f600183b68123052407e80010b3e005c03b83db077e1154221864d01220486090911a812300040a980912942375a048c4cf028e02420a9c49d000102461e983d10122126c11b86ef093103f60a4815301fa0384000859f002e01dc1ed83bf08aa193420d811b0bd205e20a9c0fd0002167c00b807707b60efc22a864d0292054c6eb8db32aaa4f3c7b44153829203f407080010b3e005c03b83db077e115404584cf02a646246d841538b3e005c03b83db077e115422e845f07a24b3c326822b2b2a55541d3838103de4a1c27b891c829320dc07ec0010b3e005c03b83db077e1154221864d014e4e8c030c061218a39aa030c41b00020f4400b92d3022e054c1c88c068003083c000806102fa000c9bb823e80c30004030817d044206bc001811901fa4dec79e40fd8692018407e8073029200040be81af06ba03840c4821d02d604fc9be808512520db439a89328313113c100855904d223ba0a4c20f00020184110818900060f24045815902fa03f41a480e102920464471422182fa0d2407e807300c2000422a812d044208042ac80e1035e0d7412b826989d60f64397816f096906be00181ae844305f407e80610692022c070820f06ba046409688ef06da06a489784f104d20b3c47b88f5278610ec47e420f800605f40008061035f46246dc417d835e03f604580a90002018407e817d000639341ae83de8313000c6db8f3d088e403207ec061044203f4311813d029503f6001806100020d24110820f218a01dc15f859707b206242738e870be603f20c4ce831c9a08742758188841f000400182a7041e3a0a153c0610002000c15384cf1b6639e410e9434854f01840be80610002000ca5d8e4c84430184153808b00021764119817d00063a0c726835d043a078c57d420f80c205f67c2807c81fb3a0c726820f1cfd018607e806102fa0d2400080030442029c2f5823e84430d2407e806106d605f20ffc11b020a3cca0d7c0a7069105f600080b98006022c05c414b883623ca05cc17d026a02a420d82dc80c303f41a4800100ee052c030812b057e07fc05380e1011609244798941023606ba030c00101fa01841a4808b083617442e284db035d01860018001069203f40a580e10116176405c841b00c20b241598363044213bc0018e8723024042164c4db20164604738422196fe094c56c40b98592406c05c8220829703f41a48001060e04acaaa80a701c2022c124800307d2046c2f4814b11d10fa66ee93cf1ed90c1e00080fd0006061c9698003201a460473c42b397be101c5f040fd869203f4098800105660bee1ec844f05f50ace183834901fa04c405380e10006000404581590792238c159816d876a139c0b6890e8567000c27882b3256e3ce21dac1051e7d0c1e1a48001056a0d240e280fd0262022c1da8389166e513c376830700164bf21dac00101fa0d2405381c501c20d6e045824900060be449e8363231237ba17cc003047246246d442f180060bc473c41739e7e4fc480740fd81fa0004001817307d23a0a0b9c00101fa05cc1ad918107bd03f60b983490002000c22a812f038a0e24acd901b01fa0ad60e2812f08aa0ed207ec389025e115423182db011652e459b80fd0dda0b2c183830b060a0dbc15a82f916a224d44808937127219240a2929c87d34c6479e417382e6431400083e580064adc70d43e180060f1470d8fe11cf10f7e00183c51c3605040b543c98282051c79c43c5822e041470d417386920004001817306c607148628e86876b0f641d1c4eb096d05ce09784550692000404583a3022e05cc1ec82fb89d6080436c816f05f505ce00080031cf2133c0a38172874704bc47780a900c627ca1a4c00100060d2425483a307a90d2690880030002149c1a4822f043a0ed41ad937b08820bf6001808b04920bf21dbd0c50a350ed60018001076a08bc1db937709510ede1da822f000600041db937b08810ede908812d0006000429383b5045e08741ae808b023223bc2ec82fd85fa08e41db43b586920e8e001800109520e8c1d4d57d08810e8e001800109520e8c1db823901160924095811b083627421d1c0030002149c8c0851a8693000c00085270006431428d938f069251741db437587b60db40d48b910c221bf427783c7097212ec20895b5232d0cde1b68b910ef90a668c38e4084b74e4c12d427988061014532425b9c2a461c70741bd843e082c28441ad89ce161a0d2c0772b5d067e30887a082f323cc0958db282df45047bb8200829304c40428423033e2402089c4cf0b0d03fe275844f129e4df201ed5d30a050006045800101c200f420d80af00f725a4202897a807b000495b81130292044c03d803d035a000407f84eb2af205ba07fc12d011603fc0b7d1891b4e47146e2411380f64adc01e800101c24624089816f09d653e4abc8d7682df022c6be8159028e0acc0b6c4031211044e1ed81ad00e604b422a83bf0b2e044c27594f90c0255e46ce8d8b0416391a089c08b01fe044c6d191871b39) (ReplayFast.packedGroup 6 0x172024c08b00020024008801707b6029c070803d0b3e01cc1df8443035d00f62cf801707b601cc1df83d108a204fc0948153086200f433f8477102a0a9201ec017014e01cc1e8859f2522172c0418048802300042cf801707b6002403983bf07a2024401e841b002204dc11583a70872029c94884f701ba04a40b580e100b1004601e808b01220564000859f002e0f6c0048073077e0f4490180a7106603840f784390b9608ac2bf8461116a004402ed1890551004603087392786004201ec0010b3e005c1ed800900e60efc1e8803d00af11e40429290807b0004004849d01c2167c00b83db00e6024409f80dd007a19fc059839d054900f62cf83d110ae04fc00b86b901160f6c03983bf08a6024c24e920303de04a409d85cb0a0214b48fa86610916100c55d82ef24b9007625589768023088c47140098116000401e8091026a578400e814100c602a400b83d10b3e0e54950805700ba172c847902d0ca60a040f4858f0a7a1a94008800900d1017600b83db07a2167c28f856701f21a2a02bc01707b60e5411e859f07a24b3c3ef85a7067a129c2fd853d00be02ac21c85950de6017402b81e726e623bc2c182410d7102ae2cf801707b60f44967907f0b92423405d94fa80bf005c1ed859f07a24b3c2e5908d051e0a04145805f01c60da435c88ee80c720dc05580010116024400e814101ba00f4af0813507a2018c21c8145054a1bcc03281d9055a3cecabe9008828b000401e8091026a578400b83d108062812055c0010116024400e814101ba00f4af0813507a2167c2e580a900c7106c00b83db07a2167c05582a50556018c3c48977095605e2055c3db08061f7c1df84a7093e17ec9f080aa8283005c1ed84ef028a005c99684ef0dfa00ec36b86cf0b3e0f4405486fd09de0f6c15593f306ea18fc3a9868d050e42a4899403b802e0f6c2cf83d10bf6172c3a8874b0ad20ae4444401d807a000400b83db011600ec27b801d028205162fc80a88283000401e84f7054a022c04881592bc204d400b83db07a2167c06e81a50556018c032816b00c3238c1568c46803b000401e803b09ee005c1ed801d0bf2050200ec0010b3e005c1e885cb252200f401d84f7054a022c20d80dd02fa02a40d581990556018c0c4801c8077022c0548001028a1b0c01d8187011602440ac803d2bc204d400b83d1047a0e5495087390e821cb424c91b300c2051c2ca81e726e6066a0a3c5210b9247d41754061807a36cc030942f05310506070808b0122056401e95e1026a238c0a08147231235f20d7c08b012205644718141028e446c79741458002167c1e885cb030e00ec290822d252100ee0c38091007a106caf081350002005c1ed859f007606940bc86c3002e0f6c1e8859f2a0e118420893e127e61cb432c8144834b022c04881592bc204d4070819b91c605040a3826b23ae3cba01dc08b012200f4000801707a2167c94885cb02fa06ac28e8199031200ec05441898122578409a87e680770f6c1df81890f121fe437c8461082a009401d86f50c9506269f0838326cd061e045800107a2167c0dc86d7044e172c0be80a9007a4a84030809123ae096a0bec091007a106caf081350002005c1ed859f106605e63f183be82d71e243fc928e822b042408a403d807a20da024c59f002e0f6c1e892cf077e01249774153871e06fa059c01707b60f442cf83bf0cfe04a423b8059a9ea0a9201ec001002e0f44048808b007a15bc31084eb216a01640998337027e1ae43dd4059802e0f442cf86e1273e48b42e5822710d900f6000859f002e0f6c1e880910116056401e8133016604fc1b686b900b20efc0a9823d0cfe4a4429185ca82a711442188453002e0f6c1e8859f01ba03f42e5847308ee051641782a481fb03f43c4413f802e1cdc36a84f1024502ce099808b02b2167c00b83db07a24b3c9f083911c5253ac1b686b900b20efc15184510da6258202cc7db075a1fda01ec08b01220564000801707b60f442cf85ab05b61b849cf80b3007a08f41ca805908ea0c4418d8321077e22543fd885910c621243278141028a0d8c5cb40598002005c04580b3007a0e541ed85f30b3e0f4437085cb01220564967805f25de01641df405f84c60994140828b07f101663ef83ad0ff500f62cf83d1273e089c00b86e10b960f6ca0787890ff21c3427894eb00b2018c02f81230636066c3d786550d1a0efc29682870079048e243848b25c2103420f40fd8e1a04a414890568167167c1e8939f044e005c37085cb25424f841c8936704be0aaca7585470a5a18b494c843325d61262048c0910006048c07080b30836462404582491b5208e44a040b38122048c00080b300ee03f409f82bf09d61e2a09fc091024604fc8c480031bca461c6e3413f8122048c059800101c203f4096920307ae06943c584f1027e0e3ca659189011609240018de505f20d6c0a38b37120504fe00191891b2e37bc2b18de88247000405980910b26048c053800307aa12a2091c0010166164c048812d014e480c117854f06ba0bf2059c0910166431400191891aad03f600183aa8167024407e80b302460f5c1ec82f123ae000c80291871fb5048e07e809102a502ce04880fd0246000c0c3806b0006024407e818702a6116c20d8e7102d6396c984926f0186109409f80b321f2162c080416b89b6))))) (q (q (q (ReplayFast.packedGroup 6 0x46ff426980023bca132c0011dfd097e0008ebc84b70004776425980020cea12bc0011d7d09160008eb28487000475c42418002359a11fc0011dcd08f60008ef08473000477a422380023bea110c0011abd08760008ef8842700046b4420f800237ca0ffc0011d5907f60008eae83f3000475141ed80023a9a0f4c0011df9078e0008d6e83b3000475441cd800231620e3c001196506fe0008314837b00041804149800231da002c00502f6052428441ab830626dc244956123ea50820a4c149037a012c8eb81aa837b009c0389319000a4fac22b41af889e5072002d34902f6009c038851b004208ec2ce949727d600141174021800200820bdc0a1004d058e0de851681af1aa49dd40cf8db24f94a4d815a815b041408b850a804f02b400081bf0646033c013844d035e0004192817b02c5009e00081bf0646009c06b822f1ef206be0e683c10b36000406794510649035e00080cf078200040848325042a0d74162826d0605033e00081bf06464e3c117835d019e035c19d85310a86092489381cd0452148457d8b7306d9035e00080cf037e0c8c9c7822f002e4a840e68319035e4adca4c80d7089a0b8419a40cf800206fc191938f045e0ca4067833b002e073410e9241078106fe00084db037e519422641bf8002118c0108017039a06fc26d91930bcd06fe00083c108c6008400b81cd28ba0c920d7c0010d62529c1e041898002118c0c441ab82fa12a20d2c001033601c418a419b8002005c0104199aab225c20c3c8a9030230e20bec0010baa061c0be8021014a000419180a700fa37f20c4c5d50041061e000839b1aca368405193491a9d05f6000817d030e0c8c05387e11bf9061e0c38209014a0fc20c3c0a1014a135a0bec18702fa353a0c3c0010736028c6b2417d841236820bcc2c503f905ce0b983be82ef0ebc163848682eb18fc315851d16bd05ce1a98147096905b610289b482d70db486941538096118c20d82ec829718ec22c8147080212d20a3c4590d420efa0a2c63f0b520cf20a0c41b15fd03de07b93c504ee221a09fc0770b6904d60008ef682530e2c257402182520084191833b08364adc22684db023602bc27c81cd248e464c192822f04b2082c1e0412980420c8c8eb830081c70b6c162806311d9008601080e3014201c4070841b025204d426584fd12f1038e86284d6804301c48eb83d5027e028428d80a1256e142c08d850909b616ac1e7814f08b6038c1a28d29223652cc41280c7089200840ba40e3a56e142ca92834b044e038c40c82cd01f504fe20d84db01c225e409484fd026b184c4bd4129874225a2091c55d02ed043603a81c681f304140a188e281c7148412140d39a8a12c46a940bba6ae566205cc2290b3102ce09e862306da27e203fc21300fd02ae39584b481270dcc05d40918cba1612041c08301761d4a045c01707b60f442cf85fb10fe5012041c6cf002e0f6c1e8859f0e521a341b08b8f27bd018ea58837d077d018661a93bf1865017e33e898a808f0f6c2a080472271017620d87ee807b01dc22a83be802319f4467400982720f442cf8439064e172a001c01707b60f442cf816b10ea089c94840018122002400092b7000646246c14001807a002404880030002029c0084001807a00040818009012204c4053800308824de4117403d81220004081800900d60f92008c3a90951000600480910006004401e80a701c200040ff814a8003000c00480010022024401e80a701c2022c00e805902b20f240b688e2807b000c95b8440802300040048091002200f405c805987b2113c00e83a2807b024400480110002000c0458159079200f400e80590c2a017437093bf06da1ae44c78a59076a19f4083405d80b2004402e83af07f5017600880590c2a007403093d300be000c02e83e1077611c40b983c503021312030c0590022101c245405f80b200441dc85b92845017600183c9077e0f143e9405980060f241e28996807b578420d8990803b185c36a84f1090e048c7da4011800607e428d40098002167c00b83db001201cc1df83d1259e02440458011089e0cf420d803d026e08ac1d38439014e4a4432d80e100b2034c140828b051a1a2c00e8245093101661e89291002e029c21c859f07b601cc1df92cf01ba00742fd805f0056200c0e0403d8002167c00b83db001201cc1df8011089e106c19e85a707a24b3c048808b014e038401e805d00b20184816865305021b9c115838080c3005c05392030b3e01cc19e85a707b60efc22783d10116007424c8b8f0bf602ac2a08245052653b487281ed0b29016600b805900bb005c1e8859f074e4cb427786fd05420dd42b98752807b005c05380e12406167c1ed8073077e113c20d83d1007a037402e801d0bf6017c21c822b0176015a02fc65b0a0214b200ec4a10039017600b8059814e03841e8929104560dd402bc6b912c100f600b80a707b60f442cf83a7265a13bc37e8375073a17ec01d87530a8e1b3c346828102190046000859f002e0f6c0048073077e0f440488011007a012409b822b074e10e427b81290ad20a92024c59f002e0f6c03983bf07a2015a01ec0090002005c1ed8011014e03842cf8073077e0f44045803d0836012427b812902a60a942b987a312ed012604580010012004400b80a701c200f41d380490012000400b80a70122) (ReplayFast.packedGroup 6 0x1960088349008e130401c828d05521abca59404780720a340278047055a00441a481bd0c1e0e540d34047808e01868a482ee808f00e41468047009f07ec1594047837a0f6c0088349071e06cc270804e80730364163859f07a206f400883490072011c10f82ee80730364163859f07a206f41ed81d7053200e421c8227060201dc194813b058a018442d83be80c3075c06c82c7007210e4113801100ee0f440de83db00c204ec2cf85cb0566020c04986cf06da0192049c0d9058e0f442cf83bb03ae10e4113830106520524352826b01de0a62041c59f07a20f6c08f950709de1bf4041407783ae036416380390872089c1e8859f037a172c153814907b601841598011069201dc32683bf0afe09ac049875f00ca477c8d381dd05dd01960eb80d9058e10e4113830107a2167c2e586cf0cbe194c154835f03c22fe42af8bee80730364163859f037a0f6c0eb8149054e1474292803903ae0364163829900220d241e8832900ca4a4411381cb0601019600883490652112c356811080c3075c0de80d9058e068435683d100220d241068061018a0bbc0ee826b078e01941ce40c583ae06f406c82c703420f44356820d00220d2403086d706021b3c2cf8149054e469c09f80c50651018615982a90cfa0182088c11108d906862cf83d1252206842e5420d8022106a06cc0d90566083488082ac841b00441a480d90566075c0de820d0c2e083c15484d90cfa0aaa106c01101b20acc10682ef0a6a0a642ea823b04922e0c5c693330a9908362ea81bd072207de1249475053103662ea81bd0c2a0a64124823b22560ab41ca8b768023118c0fb80a9041a0acc0eb81bd002209ac06c86110552133433e820f055710142038c12841f4eac9e48add2092101490e40d985560bbc008826b084e08340de84cf041e036416f8c0d080630da16fc431086e18b4143868c841f004413581bd099e0834159867d055253ac27887c281b3004413581bd099e1fc2008c1bd053213ac10682b300220a3410582df055209cc33e820f06c6139c5f48b4106da036418d8200841f083415982a90cfa06f413984e7041d0b7e0de83db05320044146820b041a0acc155861116061bf436c80ff046618fc28783f5168d0046155820d0c420f442cf801106ca1cda008c20d056606f4154827300210aae16f826b05560aa40de912b055a1354a5a93e085eb0f4494042ab837a184427882ab01510b7e0de84eb05be1844a75877d036a0aac54a42df841a0acc15481bd04e619f41ed829905be0f4493a828c85bf06f427584092642262a139d3d3277e48b2107c1bd09d630ea106c0a908c6006c16381bd254215bc177949904d5079e070892a83af083c0eb828d0a2a49c414c41d7841e075c10681e7058d0836177820d0692087e0ee84db04d61934a328328841b167c0de83db007a4adc194404f887a1094027802f070d07ee93a829883ef006c16341e7aa4a0a620ebc0a9041e079c15981d70a26437414c41e7837a0e441eb93650a820b1c00d82c7037a491c146811b03ce09ac99693830551079e163923f0531077621384c3087906ce15481bd0c2253ac1a481a789b630420bace4f03b102be002804b016202b61ae80050096038416d811911de0db413a88eb015a0d9c1a388ed05d223fc39f88fa815b001402580e102320b6c1ae88ef04ea23ac05680af06da0a0c6c986d511e223fc1cc82e907c6007c47640ada6ee0772034c911157e24a202ac20d274d00a61178137083a480c060834e804b110411d8456800b43140d2802701420694013821f004205ec117851b00e2009400283b3005202b4284852f2a4a44541a2834b05ea141a014cbd1004e0cfc01b8455025e14242979525068a0d2c0f385210052089c034869f215e069a002c025034a009c038821f004200dc002817b045e0f8c9b293170816525c22a95430626027c02a944c804b06940138071043e2f4419f802100ea00dc002817b045e07ec1a5827307c6525c1c98175044e00a422a812f2a8600f42d18025071a102c2328313034d00961b881b303ee0092139c1a5004e01c40bd822f03f60d2c113821f00421b8428d800507660e5c1e6881905ea148428482730a0e5044a10859d047641948b387b3098e1bbcab2949683f7087c0fd851a843f0b7c0d24209843e082427241a5837e01c40bd822f218a14440d2938f06ee0e8e1f980172a4a12b20bdc17b07e605ec0df8071002e5294256417b804e01c41d1817b04350e8e0bd9435002e146ca5285088437086c103850885bf0b7c013439b80ea1ba2190c027015d06260c492b708820b7c19040c784da0464063438b924e4a7c494438380c6528a1c0c4a507f90016013800505bf005c038400180020b7a1bec0011ad50dce0008d6c86d70004775436980023a4a1adc0011dad0d260008dfc86770004765433780023a3219ac0011d150ca60008df0864f000474d43258002356a191c0011d1d0c86000844c86330004652431580023a22183c0011d2d0c0e0008e94860300046fb42fd80023b0a17cc0011d610bc60008eb685df00046fc42ed80023b42170c0011ac90b760008d60859f000474f42cd80023a82164c0011ab90b1e0008e048567000470042ad80023502154c0011c0d0a9e0008c788547000474c42a180023ba214cc0011be90a360008e0284d7)) (q (ReplayFast.packedGroup 6 0xcbc33289e280ab4eec16c8351013d013611786e102fd0126015819a80630efc04d80fa8057028c000401d82e23e0ca928fc6803305f46ee40018032167c0b28001003a14ec01e802b1b66393c17e402b80320594039859f077e007422e845f00f200640b2859f003a00f4044802b05c207b40ea826d00aa0bc2015c0190b3e007429d80c702e90076000801900e6167c044801d0af600ac16e93d505f900ae0448019003a01cc2cf857b023200ac192822105c202dc16291b48057022400c816500020074039859f0af604dc901802b04da00c419a81d500a900c6044801902ca000400e80730b3e15ec09b9203018200ae0398315059a0b3c082835d01c644441c1401d800200641e88089005600c490191f5003a012408c80e1263501260ac83371b6604140a18996806300ac0ac800100320f442cf80890872566404180e1003a072419b80f91b6500ae0008019009204da00ec2cf062a076407782cc8003024c02c802b003208ac21c83d125221b2c2cf885702ca01cc96780890002013400e833d006242349ea81ed17d6014a018c3192726071a00ec09300560064115843907a24a442cf885702ca01cc1df8443011620cc2b482a5098200c400e409380320f4411592910dba10e40b280730b3e0efc967853b2b2a477c280808a80b3006411583d125221ab42cf885702ca01cc1df84430112202c170402b803208ac21c83d125221ab42cf885702ca01cc1df8443259e0224901802b268a200c05c8103038211b400ec23f24b20da200cc08900020dcc00c801d026202ea00ec001009a00740ff822900560314044837300e61bac02c81d303b6087430a85210b1a40d42ca91e70b420e3c0c24059800200740ff833b06ba08a400c825f040e031402c80930ba614940d1907914e5024e000804d003a07fc19d835d0452006412f8207018a1bac30b840704ca0db40b5816116390166a0d8c1d055e244200ec0190126000404483730306031419d827526e24d7c0ea835d122d0066000804d018a1a5c04480d9067608ac02c801904d2393c12d86e101c20074267826522b249642bb8c4f064e0c148d640d9800202240748372818b00040448373018a0cec06c80e9a40607fc0ea826d00aa097a06cc001011202141b980d900020224029837281b3074c0ea81db03fe0034290821c818b08ac000804d0126006402c82691c9e096c370833106660d1c00e836f24b2057c376832680b30004044837300b202ee9ea825a80b3000402c804c812700040958131064e4e4c12d40898002029c026408387a2167c11582292ac247d42e5407982ca167c1e892cf0c4e02ea026c01704b1000619085d5000200e41248089009a020c03c809302a607b2049c6e10262080406c81d902b20c54082927681070c840268039000208ec04186e102620804121809324b20cd2049c23b0106550c2018407267501e600081d50642013404485d5049201e401c8093010604c40628105066a0366aa1840301c224fa062c8e926e62672049c1d5040a29b40f78615160901360448079007200042ea8249009a0b3417c81d5040a08ec5369373124501362ea8249009a08ec103835d15f64444491404d859e075410a826d009a0632044c08906421754124803901c20b9a044c001047602249c7808281130c8411d808900f2480c01c813705f20d7412a85210c2a174c5b980e109020db44b04089a40600e4000812d0836022411d8082811317543014083a7aa0bc2027c07300ea0042000c0790072013c16e80010baa0924110823b040e0502000c0790072013c16e800100564e3411083250b3a08ec1038178800301e401c804f05ba04641648001035604b419280f10441013e01c808302fa4e3c02782c8810701e401c85d502364adc19282212aaa04ac11d82c9049205b203cc03900f208ac101952504420be40ea934080f31754124822904560c8416782c9040601e40ef817080f308ec166835d059245240fc838f16ca444449f4077808e00e42e14047a48e00e403b8255008e0b249c782dd06ba038408c8083025a4adc192404780ee095403c9247008e00e4070858712e2139c30c81fc810723bc04988fa80f34e3c01c807907ae0e3c87f836d0d7203844af4079a71e01e48a4825680f345241ae9491048901de03c9247007205f40f68077008a020c044914905d902262ea838f01120bf41ae80c5235e4c4c12690ed16ca08ec17840c592e2257c049c61906d9022611281e6810700ac10194b7011101de880817c80c3133c2738238809f54941104047808e013c05391010591013e02385570b5603a405381ef080a073a023c04f008e0e3c8a4924703f1013e02792470591013e1ca8047a48e05c2022c01104aa0a8201cc0a7004d004602282ef008e0b1c01c828d0022176c159401180220d240de80610c320aa401c828d0d5e013c1568395008e0b1c1b182990492082c11d8afd16f64d3c5b24061837a013c1568395008e07dc163404f80c201160228039009e0a32022c011069201142128560808b06f41c783d7008e0b1c008834900720a340eb8149054e0e1c009804501060aa4357807704d61364a4e84670406112c2d7846f065214340818a9f223e05440d84083810606f430c83d7071e13bc204406584762e12023c1bd008e0194277808384d601de0088e4f0691) (q (ReplayFast.packedGroup 6 0x1704050942d005217842a9939717ce2fbc39083431bd50246013808b001200640488def006a02ca048c85d09c24e5c50b408b810a002400d802709d600640488d531ab219f41b1811b011602865fc939714550246004808509d6006410191908117412c88c4085801202146f780b7099e00d40ae8085004e356400d8deb001237bc01d80b7099e022c0f183dd00ea13dc20180910b7e45341df810f08ea045c3634091a58e15b425e8970811700246f7801b1bd64154ad690bb20920a141418dab2ae2091c11d875708062e12042c3630012006c042807507ba060404584e722322f9a045d04b06da0e2418e901909ce0b0c043c40312e100ee1b68035844e36aca928d988013431401a864d015a05941e8859f259e009c0278c55077e18846a784db0216021c27783c70dfa1e341e1803b01ae172436b8d4700124c8c6a44087806a19340568027009e18846a7810b0036354c2cf83d101ba35641b1867d17f228ac1b6831f272e173a01ad0c5010e021432b801b004e31546a884cf011613c49198737006a21848a680ad03ea050c51d93ed1239022e01384431a9e022c0908d488117009c0dc822701a5022627886d50105021e00d83d101ba43140138d531aa235642678808810b009c054401ba18a006c5ac838f0c2a009c008804326b6021427780d91ab245ec1b189f117ad0216013801b071e00449ad8d5721ce151498b861507ae354404290ff1a9e009c91f8d46810b009c6a88d571ab207cc1b186f1032a05546a3408180ea0f741df40738b3e021a032c13913e5006e8628027003601260508d508037009c30a801b080613bc6ac8363009218545eb4049871240644b8401b809e009c00880251a9601246a784db18aa315c30a801b1aae167c32b864d067a02240488d43211a042c0048a0c8037009c6a580491a9e136c30a801b0d5a52ca024c0270022315462b8615023a355c0248d5109d6006c36a80848093009c62b8c55002204746ab8615099e012404580648093009c6ab801107ba100c2788d590de20122013c0e3004e02bc03982e109b60204192810b01c249649c18241033e078a040c0e300020204110837d2aaa5174164408181c601cc170937705b901ce0718027015e073403980e90806101407380f101de15ec19c877d0dfa03e42d280c501b6055c1aa8753010217f40da8573018d03be0718241099e038c01380e90806039c07880ee81f301cc2bd833906ea169409880c481e307140ce40ef8482009c0ac818f04f1039e071802701d2101420181e306c6139c0738be681d3038c01380af29d6078c1b184e701d244145ea821320961d82074d11901cf0e2480c858681c7028c0d240d989de100c1c04027804e06fa063c6fd0c22427c82685fd077a16947de842081870f6422781730296051406140c5889e0f64867914108163b22061d0e501fe0a4c38540c18412058a05dc2db06ba0db448b40b9868e0c2400f40b7896608e405190c51cf502d60538010815f02bc03b8372812f0f7403a83b9012e051c25f40af80020df2056c005218a350c051832481430384089409b87ba01d405a8482812703840d6408b8daa006a044c33d0ee9018e52580788037006c0be84db0469006e0028063003601e40518083010b356427380659ab20d8c2ea8be713e201946a34083955a54b203cc0010151018e9468a4b02ee02a200dd5c1000a2d6400d851f0afa018c147864305024394073955280c7147c28c8521000a4bbc2418487020601ac027806307ba028c2d883bf1a8e351420585bf040a0384034c931125e10ec49a406380020ab200dc00508c62d642e595690ba60d042cb83b90b42080c243807d010a006c62a8d4b1a8e0f3411d80630dde17742998069162e1d548328679087e109c6a88f11056101a61a6831b0e6245742c64063810a57043a8874b063626549d285890ae61a14340822d02661ef40e894f080b304bc00f404d87ba116c0a78806809312341bc84270332061a018c3dd00ea0602014ca2d17f64e5c5a54021806200a40108457016e480c08180c28063002c01080170062529422040318016000401480a10452008400b82db00e60b14018835d040e496425783e70eb6018c1c59111162100c60058207001600a4901810301e100a6005802105b60624014817b009600c41ae854f009201342eb836d22221b540578085124a24dc03482e90a6e0e2c31d9522809b002c2a7817b06ba012c08c804d010a455a026c04b22a90126005854f06ba008416d811904fa558413a93710c520b5c477808505c500c621480c10d21008600b8021025a480c056800a80570d5c075400b800200ac0058031014608ba018c00101461b2c2d1822b0b9e0f44010402587ce1d6a005c02b0b4618e4314863d0c7618c4000807308a616c437b865707ba08bc11580a125fa4e3c09888572a42002c018809d281e15e4070800107ba04a492c8025127d00ae0008073009200ac117822b25fa4e3c09886e10016001c03c804d035e558c02c4079875e0ec4a08803102fd0136024802b045e08ac97e80070016000405086e102624e3c026803d28ae550c37685a101c202647e080790b6e19842968971298e0e6203cc0e1045e1b842e98079066609ec27d8b530a6e0e845448ab904a224aa03cc74909f5013611786e1009a4cfc02cc0550662) (ReplayFast.packedGroup 6 0x42e0868000821300442ac41058eb20002081c011030103ee08e800081f3218400040eb802203aa007c011001d03c61e5800081df00448ed40e980221a6a073c0110cfd0396008866a81c7099c00040e18cae000206dca4b00010366788800081af439c00040d380221882065d36f0001031e98b800080e301c400040b9a86e000205ac1d1000102cea218000816345ec00040afa8020002056d35b000102ae008857e815349fc00040a780224772052c14d0001027e04f800080830104000403f807e0002051c011077d02860088190806f00dc000409d829e000204ac0950001026604c8000812f0f9c000409387c60002048c09d0001022e1ee80008087010c000408983b63a0203ac01101ea01d2043c00100220f74275844f02e50216143922880f7004438886a10f3501e631d862d0dca234c5484077a1361d5203ac02906550166000845b0102053c1f38f11097e025c277925728750136000841b014a038403d4015921625e40b38960800f00440008075014a001c22d808101c216b41e585e3010d001e000814f07ce027c009956300ea028c02c813d00020f9ca1e814f013e004cab180b900ea028c0178015000e0294004804d0c9a116c868826705960c44070826100ee01e45a8937f01ca209ca674079800201d4788840708062cb203bc001029e099c1f3845b21a250f4165826100ea027c0099563062202042d280a300820054003917b0c9a01dc1e58403080e17f42a8937f16a22cb203bc0110002053c1f3809f007e45ec872862d04ce116c868943d059609840099563061e0c4403a80b90146005400380a5009a193429c807726fe2d44885407781c2002434382c103a6014a02cc0110002116c133814f07ce13ac9be857b1e2240bc2d685a5287a0164062407580021934038406b8162012c002406180220004021845b0eb2101c33793810795017e37086150945017600084eb07ce113c099820102de02aa027c0110c76051201cc133228100d60518000804f0294000401180ea0006008804f0002017c150400180720002008c03500c20c84053806b00210006027841b06420004013860f01c225ea000c077002201747278321000208f4053800927260c0c92d81271b665554121945d03b101de8eb805d80ba0044027807680bb0c840278079054208fc053800923de0bb41c7805c80f3013c03b801100020dac93a82f080ef4d2417840618642049405a404f80720024070804f06424314008807700c213c40784061864201842c3407780ee133c92c90c50022000415194bb298a0cdc9c7831480ef4adc181403980724314008404f8642431400880a700124524862801100720024013832109d643140088001009e01dcabc835b298a4adc0fc8601064501de862801100be00040278321026a531495b81710c020c1a02fd0c500220c84053910100110126627887701d5011e31f862b083d01161298ace804f0c840228557006a009c2e380110002011c12a836a808b0c8401a8027009243140224049804e01e402480770151012601a836b00120f6402490ff071e45241ad4049812607a201ac03508c652fa01ac10324b60022013c5c70022009c12d803526ee0cec0959393064d00d601380350b8e0044000822326ea07fca628008806b096c9bb833a804f00242e38011004e4e3ca50833a804f00242e380110002088ca6281fe801343140d28009004e0122004c027000a00d4862801100be353c275839b0b2e00246a3820b010a03848218d530c1e55e406595731ab1021601a8005004e431402f8d4f245a1ab46a3820b00220e6c2cb85b28013001401390c500be353c01a8d571a8e082c004922d0d5a5272004c027218a0024008800500be353c1cd8065089e13ac02783d9010a12d40b986fb028a107a042c009004e4314008805f1a9e0e6c83280658c5254f202fc4db0b22001201dc28705260a5c21a86be806b002401390c51aa900a612e82d88013002401390c51a8d00662028210801300a400280090032136c20d86048053009c032802906c64d246ac4029800a0024032801b0076009c9a480111ab2354c1ee8029010a19f402f836d1a9202242dd8035007a0424056408981ca2c8202fc0271ab2354c33e822701ca017a042c029000a009c9a4801b1aa601946ac80090076080c072867d00bf001407084e7074900a6013800500124d2400d8d5300ca356401d802901ca038402f407f963e27c4582403b8076009c6a28d9905e6365a032c0050076009c0328d45004e0014278861700ca315436a95c1010a016c03f40858daa001427886172b82016c2438103004e35240e29219015901fe00286d509e2121c0818009004e01fca528d5680770e8c01d8027001241146ab40658c2e022201dd045004e0bfa01ac009005200d403280851bca13542038405007502160148009006a019401381931aa21bc426a804f00220f740c08085272e101c50e4085880e2fb2032cdef004e35640c58daa806b00a42dd8009004e02a420284070736006401a84e1007728049cb8bd4806b002401485bb004e02a41cd8075057e10146f7803b006a0192014c009004e02140548091011600a2048c3630d7200d46f7408b8206022c08d801881170e6c2e082008053009c04283d9011602a403a80630406002400d8091089e0e6c13981730b7e)))) (q (q (ReplayFast.packedGroup 6 0x506c175401d8512032404240178daa470421c8103000a005c00e806f028636ec9a1802f090229dc2a7803509bd00be36a8dbb005e5584175402f8daa36ec8ec81190d8d007600286d50872470400b927d0d9213ec23f8403258e0074ab082eb20c20b4c8ec9173014a004c04f401781fe050a002c005001e022c006801b025e00d409890ad01460db400b83b90b4200bc23d80e90b8211fc2ca81bb04de031c21688d9097a210ca58803906da0794a0d82eb159a36ea017c00f000a04bc01a8131215a0db400b800d01460004231802f0086031c46c80510b7e08b4050859480a30014231800f003600d4098800d014642b4097800106da005c01785a1266200e2017c36d189e137c6dd85a10aae16ac0dd85210b7e0d7407b8b2116462c24592864924ca1a4c78b4017801a028c000801b0116039c0408c4f0b964bbc8a48126800b0014007c02100d50016045800d0146001427886d5006a085c91d874b06ce01ec89d9329040202540828132800b100c1b6838f003600d400282e5010601b2004c08319450016002800d006a018c1b680a3071e022c36480090e16005c0348289001e03ba004c6c9000a003401a806301460e3c00d808b05260a5407785bd0b8216340e9800921020d6404f802f00a100261b680691b76137c00480b7086e0d745928b1d091e2c6a051c0e125a203ea031c6330c7e168428c80ab29d1005e1b686c90e1601a401a838f003600340458005002e003e2de85c10b1a137c0074017822203bc051829b0c6a11dcaaf92fa801f36ec1b68009016e0d748864009810e018c9be840b061a24b2002c6750ad202bc002808b001a006c1c780a701f6312c2aa85a300820a5c14282912abe007c1b38035080648ec385806909be00242e08932801336ec20180350116027c1dc85d3110e120c24380f3001e0a72002c0af0ad200840028b730682080c00b93890011005e36a80170aaa03042ae874c81830a4401080170e22539c0034005802e02bc2ba80c10aaa0014148870b004a1c3a060c00900424e22002c021002e14cc625855512ae0014627806f08fe1b1c295822f06be146c0038195098d0016002839f092a0f3499e40af8ad215d4299863f0c72168429f853d0222172c8e88709015e1e3c0608005267a0e7a060c53d0b4204442b491d10c721c242ba863f0a7e172c06f80af8222022c040803d01ce0db42188479006a01bc05b8dbb022a02b64c980990d8d02aea55822c81530a1c5ac8436813b47f42358132812f025c52d848f14b9025e24b8491181501f6227812c802b011c03e400d801a038c01a90c5256e31ea006c04d011e025c08e8281051e557c06d862f015225f43218035013a1a342be841f2ad2098c055800d04661b64245831b0516033c00a40ab808e0a04147955f011e08c449940a9812e0474140828f2abe190c97d862f0c86107a04ec281051e557c047863d0c5e0a2c386868b06de01bc88480b6812f047402684f1051613ac31e870d05020a3caaf836f0c5e1a2c71480972292046c68740978806047a03bd311053d013e9888920808f011c025c03500e1011e86280c1012e011c73781b72726386402586e2808f030408e8097008e01dc73b40478182047402391011cf9011e10180c116a231bc0db809d009e04442758c9d008e0e3c06d813101ae3a142b8856502420d8c273800d062e2f52023c11109d6043c06185a90db2011c916409d8182047405691491cb1025e06081b70416025c71b804b256e0b4204bc0c1023a01de0609311022501165bb804517ad01a6202840300dd00e601680ca800f050c01c845b013a001c9c48069027604a4080937d2622004c08680af0e160164082803100ee12040a2407780620444032922c806313ac01886d50c2e048c03b4069a712013401c9389013a45d49be403980d601340a1938909d600e404b9311026617840b780ab027a02a416a862512b500e60a19389007204e40348149027b113c275812d02961b02034c13909d604f40a480690297044422784eb025a1a8407086d506a501a60db823300d100e609c8039029304cc1004039827200e4240816e828f24c4494816911cd05160db824e8283065c27386b909be24a209ed3110285017608884eb026605bc02e835282733c4c09c813d03520db40a2813f271213bc47b84db028105160268004827b04f40a1c11d000904f609c8f13262204f49838e44827b3c4c09e41419c260bdc722413f856e557a09ed3772236112c706413b813a3daa025c007056a0132016c04b005904de02581f0826b012c0f540ff809607ba004c393001100de01b800881fb0ebc07e40498e260122061c4eb018503369f180cc8077025c01d40c589d60312031c08b01fd009e0138062821f025c087408d824a0232098c08b21fd04be045928c825b025c25a401b804e006a086c097021904ae04b90ce82530274953412781723442092c0350041024e0218093071902562758043007e425c04a80a880cb01947d9841e82431414764411f92be25d438e8972823b009c004411b8806031a056c38f0159045e1e89290806313c47bf86d52a750046008854a800300c40004029802200a2015c011005500ee008803a81030204000405580aa0002088c39b0001009600880250001026e04d800081870044061410f8022052a086c011028d) (ReplayFast.packedGroup 6 0x18540018617011604941e880050222113c01280610b7616e47a4957101da01740588291043201d2002c0c701ae00040078615000602e41e88005016209fc99b809a800b4aac93091ea8007101c000d0c5000e001416d800b000213c408e80db0006017c1c7800922923882004c00729820472001c007000a431408e80030fa244040464003800e047407f9343009d000600282db0016000400386e10006036c08e80090022014a004d0c5000e000400282db0016017c1c78e2d20663972001d0c5000e000400282db001613ac001811d00da035c00f8007218a001416d800b0002047404480528007100c0034001800e139c00087d701b500060018001000e1c4c275801b08060032001c0010e26001c001904b0806005a000c0070012139c3898001071204fc2c0800280031c4c00380050dc20b9462784eb00360002006c02f0046007406380050dc2000c3898007215a022c00d8103189e19c48f48009001a0b6c005805f0026444c345802127ca18b41488271017e00b40854013818e19c40038027001a022c00286e105061a0c89d802b013e004ca868029065a11f423a841723fa0202015c283000e42b404580050dc2056c07a803d0b7e00ca010c0210d15008e00e80c7000a1b840018713000e42b4045801b0206313c0048287052e42ec345805f004304d4066401d800e42b4001801b0116007421b9245007e498404f401d800e002400286e100061c4c856808b0036040c62782db0016035c00e801f80be14fc01c401dab5a335c85d401b8e26001c00680050dc2028c06e80208007001c8568713001a00141c4801b003a0384051800308a210cc063401d800e009c00d948d0e2642b404580050dc2040c011401b800e1c4c85680050dc2172c2e982f50772568c9cb959b0045005e00286e10afa0ae4889942c80130474003c00505b6002c0354005801e001c01a800909d6034c01290ad040200dc00281330166016408280f100624202004c0070036005c00f804300124f4c344865528590026021811d002e0db400d8035000e0b94004801181060222004c04301b6006c08e83ef0166005c01a800706da0b9400480b71b76007c35c800d011600ac04f8011008a0d84049801d010216848099321017500ae0158040808b4cdc13f84828083026402080508087005c20186b906da0474988895e803f005c1b6801b006a0034045800705120a1414180eb0092100c02a805b003e03841238043057a0112021c283050a0a24143836d189e011459c82bb0085015608e836d110e41246278dbb01fe4d0c3bc40498512006c01a800d000e036c08e8049003b0074a1c4049850a0a1c0708081090655c48de804880a32af456384931471005e01a800d0116001c27880170e96085c03d811701f208b200bc007003600d400b80508093024c1f7401789e2570400680f900b6020402485a3002d0146443822d0caa5532024d5c100b625b4241401b806a00340458007000a19c400d84f102621a14340857d0ae616242e58887068250b406a83b923fa103c24386eb02664c3c05a94f1247a027a00dc0770035010e35c836d1b7625244b3403789d648b4100909b01b204ca019c285057a01cc2c7402fa176415489d80448043022c0248c4f06b20d5c00087050162167c07080fd05e9007602d822c802f0a0c15c91cc800f003c00386db0daa022c013836d002e007400280690166039404f824b01a61a5200ec08b001a19c436a93bf000e00d4013857300c6414c07d902d22760db484780ef0b82050200bc007004e00d400686db0daa005c1dc801d0b92008433895ad0ae602ac8b04021803a172436a8017089e02dc23c847708aa11441dc8007023a0db40138035001a1b6c00280b307de02e48b080ab0a920dfc2a38385004203fc09b80a1050e02fa010c0ad020e076c56b401d802e11e422a8451089e0ee436a8dbb000e04741b68027001a022c36485cd003a001401b80b307de027c02a80b9010a0bac9ab8276803b15f4ad640178daa0db40038035001a022c36d808101d2170400e84810042005c338902d277e02a404e4021800e00d436a84df010217040708027023a003436d8087025647f421583ef000a423c499401d810217042d0808b01d2038436a836d001a007400b80c5010d007604085c1011603a436a836d000e009c0199053005d001e36a847308fe001c00e8dbb0042022c04080e906da170400b950b205a3edc17540218042507c283401d8086001c23980e108fe1b6c36a805101160204074836d0b42170400b902d277e0a1414182bd003e007405884031f75014606f800788fe1b54275811106da1ae4010822f0b82086c003852b1375010e11b804308e6038423f86d500a2022c04080e906da170489d950f002d014636a84fa808711cc07086d509d6044435c8021045e170410d807e806f005c2de80370122039a01bc6db0daa039400b85bd00de049436a8dbb0db6039401b86d509bd00de36a80b7006e020404c845108ee2914369892c806f50d428340178daa04948e084390206005c23f806f09be12040a193111259005e0028017006e470421c86db0d92050c0288043242a027a028d13b27ee01060e18136806f010401b92a3223e0abc09b40438daa10e42e691c102061b6c04f801d008608bc6dd811d00de11ec98880568087)) (q (ReplayFast.packedGroup 3 0x113c2758109228205bc8798064800b0014004c001002900160a19311000600d40028113000f4adc70a4005800600d4002811109d60bec0b7807d0bde024c95b8e0e800b45240a1400382864e24025800180020f44047800f0c2e000c2038005089e021c01d812b212e026a002c00f0002101c00180050cee4f1c3d1809a800b000400786170c2a001485d83d10116040c203814300060fbc004800725be0344aaf4009a17602dc96f955f0712019a003c407012e00642488a5e800b050c988800107a2003c30b81430c2a000c1f7808b02060a1c21b857712ea25ac24784e7016d000e000800f080a031c06b8001001e) (q (ReplayFast.packedGroup 2 0xe00780708003050ca5b80070002000c0a1931106f500060028003038a050c98884550002011ca7184850dbe107c05e8b9f00f20c2c0a3400782864c4400284550002011c0018035046624ac2018786800b00040238003006a050c98880050466002c00480071256133c20189308017001400180010222) (ReplayFast.packedGroup 0 0x180010099)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34164 : (runProg 6 (evenMask 217) (s34164,get4 s34164 0) p34164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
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
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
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
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s34164 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4244,Z7816,(R u1 Z9 1)⟩,⟨(R Z1068 u149 149),(R Z5150 u36 36),(R Z1068 u149 149),(R Z1068 u149 149)⟩,⟨Z2054,Z5751,Z2054,Z2054⟩,⟨Z2856,Z6897,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z284 72),Z4552,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1378 91),Z5325,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,(R Z6050 u85 85),Z2374,Z2374⟩,⟨Z3089,Z7033,Z3089,Z3089⟩⟩,⟨⟨Z670,(R Z4922 u12 12),Z670,Z670⟩,⟨Z1519,Z5424,Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z6572,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,Z7312,Z3247,Z3247⟩⟩,⟨⟨(R Z878 u85 85),(R Z5037 u12 12),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1808,(R Z5553 u42 42),Z1808,Z1808⟩,⟨Z2689,Z6776,Z2689,Z2689⟩,⟨Z3775,(R Z7583 u85 85),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R Z5179 u56 56),Z1112,Z1112⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z5779 u36 36) u56 56),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2911 u88 88),Z6950,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4606 u42 42) u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1395 27),(R Z5348 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,Z6098,Z2411,Z2411⟩,⟨(R u121 Z3142 121),Z7084,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z687 16),(R (R Z4948 u12 12) u56 56),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1543,Z5461,Z1543,Z1543⟩,⟨Z2580,Z6622,Z2580,Z2580⟩,⟨Z3276,Z7369,Z3276,Z3276⟩⟩,⟨⟨Z922,Z5076,Z922,Z922⟩,⟨(R (R Z1870 u98 98) u108 108),Z5601,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),(R Z6812 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3879,(R Z7623 u85 85),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,Z5210,Z1193,Z1193⟩,⟨(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u172 172),Z5850,(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u172 172),(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2943 121),Z6983,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u10 (R Z480 u2 2) 10) u12 12) u138 138),Z4670,(R (R (R u10 (R Z480 u2 2) 10) u12 12) u138 138),(R (R (R u10 (R Z480 u2 2) 10) u12 12) u138 138)⟩,⟨Z1446,(R Z5369 u56 56),Z1446,Z1446⟩,⟨Z2435,(R Z6242 u85 85),Z2435,Z2435⟩,⟨Z3184,Z7120,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4970 u12 12) u42 42),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1566 27),Z5491,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2626,Z6713,Z2626,Z2626⟩,⟨Z3306,(R Z7492 u85 85),Z3306,Z3306⟩⟩,⟨⟨(R u91 Z964 91),Z5095,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1958,Z5660,Z1958,Z1958⟩,⟨Z2788,Z6851,Z2788,Z2788⟩,⟨(R (R Z4088 u12 12) u42 42),Z7723,(R (R Z4088 u12 12) u42 42),(R (R Z4088 u12 12) u42 42)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4508,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5288 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2325,Z5986,Z2325,Z2325⟩,⟨(R u121 Z2980 121),Z7011,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4732,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1503,(R Z5399 u56 56),Z1503,Z1503⟩,⟨(R u16 Z2451 16),Z6400,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3204,Z7149,Z3204,Z3204⟩⟩,⟨⟨Z776,(R (R Z5003 u12 12) u42 42),Z776,Z776⟩,⟨(R u16 Z1622 16),Z5529,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R (R (R Z2670 u36 36) u56 56) u180 180),Z6737,(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R (R Z2670 u36 36) u56 56) u180 180)⟩,⟨Z3515,Z7542,Z3515,Z3515⟩⟩,⟨⟨Z1019,(R Z5123 u56 56),Z1019,Z1019⟩,⟨(R u101 Z1996 101),(R (R Z5721 u42 42) u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2834,Z6874,Z2834,Z2834⟩,⟨(R Z4152 u36 36),Z7789,(R Z4152 u36 36),(R Z4152 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4276 u36 36),Z7839,(R u65 Z20 65)⟩,⟨(R u24 Z1098 24),(R Z5155 u36 36),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2058 u102 102),(R (R Z5760 u36 36) u42 42),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2887,Z6918,Z2887,Z2887⟩⟩,⟨⟨(R Z298 u102 102),(R Z4564 u36 36),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1382 91),(R Z5330 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2380 u102 102),Z6066,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3100,Z7054,Z3100,Z3100⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4927 u12 12) u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1529,Z5432,Z1529,Z1529⟩,⟨(R u121 Z2532 121),Z6586,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3258,(R Z7324 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z898,(R (R Z5047 u12 12) u56 56),Z898,Z898⟩,⟨Z1814,Z5570,Z1814,Z1814⟩,⟨Z2693,Z6795,Z2693,Z2693⟩,⟨Z3786,(R Z7599 u85 85),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5184,Z1140,Z1140⟩,⟨Z2196,(R (R Z5784 u36 36) u56 56),Z2196,Z2196⟩,⟨(R u121 Z2931 121),Z6955,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4634 u56 56),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1401 27),Z5352,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,(R Z6118 u85 85),Z2418,Z2418⟩,⟨(R u121 Z3150 121),Z7090,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z691,(R Z4955 u12 12),Z691,Z691⟩,⟨Z1547,(R Z5467 u36 36),Z1547,Z1547⟩,⟨Z2589,Z6670,Z2589,Z2589⟩,⟨Z3291,Z7374,Z3291,Z3291⟩⟩,⟨⟨Z927,Z5082,Z927,Z927⟩,⟨(R u37 Z1885 37),Z5606,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2748 u85 85),(R Z6816 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3886,Z7697,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z139,(R Z4430 u36 36),Z139,Z139⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5218 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z2284 37),(R Z5857 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2947 57),Z6988,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4688,Z512,Z512⟩,⟨Z1470,(R Z5375 u36 36),Z1470,Z1470⟩,⟨(R u16 Z2439 16),Z6262,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3192,Z7125,Z3192,Z3192⟩⟩,⟨⟨Z739,(R Z4980 u12 12),Z739,Z739⟩,⟨(R u91 Z1584 91),(R Z5503 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2636,Z6720,Z2636,Z2636⟩,⟨Z3310,(R Z7497 u85 85),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z977 91),Z5101,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),(R Z5671 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2797,Z6855,Z2797,Z2797⟩,⟨(R Z4100 u12 12),Z7770,(R Z4100 u12 12),(R Z4100 u12 12)⟩⟩⟩,⟨⟨⟨Z191,Z4524,Z191,Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5300,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6000,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7015,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z4907 u12 12),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1507,(R Z5404 u56 56),Z1507,Z1507⟩,⟨(R u16 Z2455 16),(R Z6418 u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3208,Z7159,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z5012 u12 12) u36 36) u42 42),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1654 u88 88),Z5537,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2676,Z6744,Z2676,Z2676⟩,⟨Z3568,Z7552,Z3568,Z3568⟩⟩,⟨⟨Z1035,(R Z5128 u36 36),Z1035,Z1035⟩,⟨(R u101 Z2000 101),Z5735,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2840,Z6879,Z2840,Z2840⟩,⟨(R Z4176 u56 56),Z7803,(R Z4176 u56 56),(R Z4176 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4292,Z7852,(R u65 Z24 65)⟩,⟨Z1102,Z5165,Z1102,Z1102⟩,⟨(R u121 Z2102 121),(R (R Z5770 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2893,Z6924,Z2893,Z2893⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R (R Z4576 u36 36) u56 56),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R u91 Z1387 91),Z5337,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z6078,Z2389,Z2389⟩,⟨Z3105,Z7060,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z678 10),(R Z4937 u12 12),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1534,Z5443,Z1534,Z1534⟩,⟨Z2554,Z6600,Z2554,Z2554⟩,⟨Z3263,Z7345,Z3263,Z3263⟩⟩,⟨⟨Z910,(R Z5064 u42 42),Z910,Z910⟩,⟨Z1851,Z5579,Z1851,Z1851⟩,⟨Z2697,Z6801,Z2697,Z2697⟩,⟨Z3858,(R Z7607 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4360,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5191,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R (R Z5798 u42 42) u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),(R Z6962 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4652,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u91 Z1423 91),(R Z5359 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z6138,Z2427,Z2427⟩,⟨Z3173,(R Z7096 u85 85),Z3173,Z3173⟩⟩,⟨⟨Z717,(R Z4959 u12 12),Z717,Z717⟩,⟨Z1551,(R Z5472 u36 36),Z1551,Z1551⟩,⟨(R Z2593 u98 98),Z6696,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3297,Z7384,Z3297,Z3297⟩⟩,⟨⟨Z931,Z5086,Z931,Z931⟩,⟨(R u101 Z1896 101),Z5633,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),Z6833,(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩,⟨(R Z4060 u12 12),Z7706,(R Z4060 u12 12),(R Z4060 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4456 u56 56),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1203 24),Z5236,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2307 101),(R Z5870 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z7001,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4712 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),(R Z5379 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2443,Z6366,Z2443,Z2443⟩,⟨Z3196,Z7139,Z3196,Z3196⟩⟩,⟨⟨Z766,(R (R Z4992 u12 12) u36 36),Z766,Z766⟩,⟨(R u91 Z1591 91),Z5507,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,Z6726,Z2644,Z2644⟩,⟨Z3314,Z7516,Z3314,Z3314⟩⟩,⟨⟨Z985,(R Z5106 u42 42),Z985,Z985⟩,⟨(R u37 Z1972 37),Z5696,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2804 u102 102),Z6860,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨(R Z4120 u12 12),Z7774,(R Z4120 u12 12),(R Z4120 u12 12)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4536,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1344,Z5315,Z1344,Z1344⟩,⟨Z2356,Z6018,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7025,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z643 u141 141),(R (R Z4911 u12 12) u36 36),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1511,(R Z5412 u56 56),Z1511,Z1511⟩,⟨Z2475,(R Z6434 u85 85),Z2475,Z2475⟩,⟨Z3219,Z7164,Z3219,Z3219⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R (R Z5017 u12 12) u36 36) u56 56),(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R u16 (R Z801 u8 8) 16) u144 144)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5544 u36 36),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2680,Z6765,Z2680,Z2680⟩,⟨Z3577,Z7557,Z3577,Z3577⟩⟩,⟨⟨(R Z1040 u88 88),Z5136,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),Z5741,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2845,Z6885,Z2845,Z2845⟩,⟨Z4196,Z7807,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1108 24),Z5175,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5774 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2902,Z6929,Z2902,Z2902⟩⟩,⟨⟨(R u72 Z334 72),(R Z4588 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1391 91),Z5341,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2404 u175 175),Z6088,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R u121 Z3132 121),Z7065,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R (R Z4942 u12 12) u36 36),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1539,(R Z5454 u36 36),Z1539,Z1539⟩,⟨Z2568,Z6612,Z2568,Z2568⟩,⟨Z3268,Z7362,Z3268,Z3268⟩⟩,⟨⟨Z916,Z5072,Z916,Z916⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5588 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 Z2703 37),Z6805,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3864,(R Z7611 u85 85),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4394,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1151 24),Z5197,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2222,(R Z5834 u56 56),Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R Z6967 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4662,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),(R Z5363 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2431,Z6162,Z2431,Z2431⟩,⟨Z3180,(R Z7102 u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z721 u80 80),(R Z4965 u12 12),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1559 27),Z5487,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2616,Z6704,Z2616,Z2616⟩,⟨Z3302,Z7390,Z3302,Z3302⟩⟩,⟨⟨Z935,Z5090,Z935,Z935⟩,⟨(R u101 Z1901 101),Z5641,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,Z6837,Z2781,Z2781⟩,⟨(R Z4076 u12 12),Z7710,(R Z4076 u12 12),(R Z4076 u12 12)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4474 u36 36),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),Z5265,(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152)⟩,⟨(R u101 Z2316 101),Z5958,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),Z7006,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4722,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),(R Z5383 u42 42),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2447 44),Z6388,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4998 u12 12) u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1598 91),(R Z5512 u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z6730,Z2649,Z2649⟩,⟨Z3341,Z7535,Z3341,Z3341⟩⟩,⟨⟨Z1005,Z5116,Z1005,Z1005⟩,⟨(R u101 Z1986 101),(R Z5714 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R (R Z2829 u56 56) u183 183),Z6870,(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩,⟨Z4142,Z7784,Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z247,Z4544,Z247,Z247⟩,⟨(R Z1356 u74 74),Z5320,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2365,Z6032,Z2365,Z2365⟩,⟨Z3052,Z7029,Z3052,Z3052⟩⟩,⟨⟨Z665,(R Z4915 u12 12),Z665,Z665⟩,⟨Z1515,Z5417,Z1515,Z1515⟩,⟨(R Z2485 u80 80),Z6512,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3239,Z7168,Z3239,Z3239⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z5022 u12 12) u42 42),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1765,(R Z5548 u36 36),Z1765,Z1765⟩,⟨Z2685,Z6771,Z2685,Z2685⟩,⟨Z3593,Z7562,Z3593,Z3593⟩⟩,⟨⟨(R Z1063 u149 149),(R Z5144 u56 56),(R Z1063 u149 149),(R Z1063 u149 149)⟩,⟨(R u72 Z2044 72),(R Z5747 u56 56),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2852,Z6892,Z2852,Z2852⟩,⟨Z4212,Z7811,Z4212,Z4212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4256,Z7817,(R u1 Z10 1)⟩,⟨Z1095,(R Z5151 u36 36),Z1095,Z1095⟩,⟨(R u72 Z2055 72),Z5752,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2857,Z6898,Z2857,Z2857⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4554 u36 36) u42 42),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1379 91),Z5326,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2376 u102 102),(R Z6052 u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3093,Z7034,Z3093,Z3093⟩⟩,⟨⟨Z671,(R Z4923 u12 12),Z671,Z671⟩,⟨(R Z1521 u158 158),Z5426,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R u121 Z2523 121),Z6578,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3251,Z7314,Z3251,Z3251⟩⟩,⟨⟨Z883,(R (R Z5038 u12 12) u56 56),Z883,Z883⟩,⟨Z1811,(R (R Z5555 u42 42) u56 56),Z1811,Z1811⟩,⟨Z2690,Z6777,Z2690,Z2690⟩,⟨Z3776,(R Z7584 u85 85),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4330 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z5180,Z1114,Z1114⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5780 u36 36),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2915 57),Z6951,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4608 u42 42) u56 56),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1396 27),Z5349,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2414,Z6100,Z2414,Z2414⟩,⟨(R u121 Z3143 121),Z7086,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4952 u12 12),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1544,Z5462,Z1544,Z1544⟩,⟨Z2582,Z6624,Z2582,Z2582⟩,⟨Z3277,Z7371,Z3277,Z3277⟩⟩,⟨⟨Z924,Z5077,Z924,Z924⟩,⟨(R u37 Z1879 37),Z5602,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R Z6813 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3880,(R Z7625 u85 85),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨Z2276,Z5851,Z2276,Z2276⟩,⟨(R u121 Z2944 121),Z6984,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R (R u10 (R Z481 u2 2) 10) u12 12) u42 42) u138 138),Z4672,(R (R (R (R u10 (R Z481 u2 2) 10) u12 12) u42 42) u138 138),(R (R (R (R u10 (R Z481 u2 2) 10) u12 12) u42 42) u138 138)⟩,⟨Z1447,Z5370,Z1447,Z1447⟩,⟨(R u44 Z2436 44),Z6250,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3186,Z7122,Z3186,Z3186⟩⟩,⟨⟨(R u16 Z728 16),(R Z4972 u12 12),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1570 27),Z5492,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2627,Z6715,Z2627,Z2627⟩,⟨Z3307,(R Z7493 u85 85),Z3307,Z3307⟩⟩,⟨⟨(R u91 Z967 91),Z5096,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1959 37),Z5661,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,Z6852,Z2790,Z2790⟩,⟨(R Z4092 u12 12),Z7724,(R Z4092 u12 12),(R Z4092 u12 12)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4514 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5292,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨(R u121 Z2981 121),Z7012,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4904 u12 12),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1504,Z5400,Z1504,Z1504⟩,⟨(R u44 Z2452 44),(R Z6406 u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3205,Z7150,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z780 16),(R Z5005 u12 12),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5530,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z6740,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,⟨Z3563,Z7543,Z3563,Z3563⟩⟩,⟨⟨Z1029,Z5124,Z1029,Z1029⟩,⟨(R u101 Z1997 101),Z5732,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2836,Z6875,Z2836,Z2836⟩,⟨(R Z4154 u42 42),Z7790,(R Z4154 u42 42),(R Z4154 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4280 u42 42),Z7840,(R u65 Z21 65)⟩,⟨(R u24 Z1099 24),(R Z5156 u36 36),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u121 Z2093 121),(R Z5761 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2888,(R Z6919 u85 85),Z2888,Z2888⟩⟩,⟨⟨Z300,(R Z4568 u36 36),Z300,Z300⟩,⟨(R u91 Z1383 91),Z5333,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2381 u102 102),Z6068,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3101 u108 108),(R Z7055 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 Z675 16),(R (R Z4928 u12 12) u42 42),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1530,Z5436,Z1530,Z1530⟩,⟨Z2537,Z6590,Z2537,Z2537⟩,⟨Z3259,(R Z7330 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z901,(R (R Z5051 u12 12) u56 56),Z901,Z901⟩,⟨Z1815,Z5571,Z1815,Z1815⟩,⟨Z2694,Z6797,Z2694,Z2694⟩,⟨Z3789,(R Z7600 u85 85),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4344,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R Z5187 u56 56),Z1141,Z1141⟩,⟨Z2207,(R (R Z5785 u36 36) u56 56),Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z6956,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4636 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1403 27),(R Z5353 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,Z6126,Z2420,Z2420⟩,⟨Z3155,Z7091,Z3155,Z3155⟩⟩,⟨⟨Z705,(R (R Z4956 u12 12) u36 36),Z705,Z705⟩,⟨Z1548,(R Z5468 u36 36),Z1548,Z1548⟩,⟨(R Z2590 u98 98),Z6672,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3292,Z7375,Z3292,Z3292⟩⟩,⟨⟨Z928,Z5083,Z928,Z928⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z5607,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2753,(R Z6817 u85 85),Z2753,Z2753⟩,⟨(R Z4050 u12 12),Z7699,(R Z4050 u12 12),(R Z4050 u12 12)⟩⟩⟩,⟨⟨⟨Z141,(R Z4432 u36 36),Z141,Z141⟩,⟨(R (R Z1198 u85 85) u88 88),Z5221,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),(R Z5863 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),Z6989,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z529 27),Z4700,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1476,(R Z5376 u36 36),Z1476,Z1476⟩,⟨(R u44 Z2440 44),Z6264,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3193,Z7126,Z3193,Z3193⟩⟩,⟨⟨Z761,(R Z4983 u12 12),Z761,Z761⟩,⟨(R u91 Z1585 91),(R Z5504 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z6722,Z2639,Z2639⟩,⟨Z3311,(R Z7498 u85 85),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z979 91),Z5103,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),Z5688,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2800 u102 102),Z6857,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨(R (R Z4108 u12 12) u56 56),Z7771,(R (R Z4108 u12 12) u56 56),(R (R Z4108 u12 12) u56 56)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4526,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,Z5304,Z1307,Z1307⟩,⟨(R (R Z2353 u38 38) u174 174),Z6006,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7022,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,(R Z4908 u12 12),Z621,Z621⟩,⟨Z1508,Z5405,Z1508,Z1508⟩,⟨Z2463,(R Z6420 u85 85),Z2463,Z2463⟩,⟨Z3209,Z7160,Z3209,Z3209⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u12 12) 16) u144 144),(R (R Z5013 u12 12) u36 36),(R (R u16 (R (R Z798 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z798 u8 8) u12 12) 16) u144 144)⟩,⟨(R Z1655 u80 80),(R Z5538 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2677,Z6745,Z2677,Z2677⟩,⟨Z3570,Z7553,Z3570,Z3570⟩⟩,⟨⟨(R Z1036 u88 88),Z5131,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2011,Z5736,Z2011,Z2011⟩,⟨Z2841,Z6880,Z2841,Z2841⟩,⟨Z4180,Z7804,Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4300 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z5171,Z1103,Z1103⟩,⟨(R u121 Z2106 121),(R Z5771 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,Z6926,Z2896,Z2896⟩⟩,⟨⟨(R Z326 u135 135),(R Z4580 u36 36),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u91 Z1388 91),Z5338,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z6080,Z2392,Z2392⟩,⟨(R u57 Z3106 57),Z7062,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z679,(R Z4938 u12 12),Z679,Z679⟩,⟨Z1535,Z5447,Z1535,Z1535⟩,⟨(R u34 Z2557 34),Z6606,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3264,Z7347,Z3264,Z3264⟩⟩,⟨⟨Z911,Z5065,Z911,Z911⟩,⟨Z1854,(R Z5583 u56 56),Z1854,Z1854⟩,⟨Z2698,Z6802,Z2698,Z2698⟩,⟨Z3859,(R Z7608 u85 85),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4380,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5192,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R (R Z5811 u42 42) u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2936 121),(R Z6963 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z4656,Z406,Z406⟩,⟨(R u91 Z1424 91),Z5360,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2428,Z6146,Z2428,Z2428⟩,⟨Z3174,(R Z7098 u85 85),Z3174,Z3174⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4962 u12 12) u56 56),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1552,(R Z5473 u42 42),Z1552,Z1552⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,⟨Z3298,Z7386,Z3298,Z3298⟩⟩,⟨⟨Z932,Z5087,Z932,Z932⟩,⟨(R u101 Z1897 101),Z5635,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),Z6834,(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩,⟨(R Z4064 u12 12),Z7707,(R Z4064 u12 12),(R Z4064 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z167 u2 2) u8 8) u12 12) u36 36) u132 132),Z4460,(R (R (R (R (R Z167 u2 2) u8 8) u12 12) u36 36) u132 132),(R (R (R (R (R Z167 u2 2) u8 8) u12 12) u36 36) u132 132)⟩,⟨(R u24 Z1206 24),Z5247,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2310 101),(R Z5871 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),Z7003,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4714 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1495 u85 85),(R Z5380 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u16 Z2444 16),Z6370,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3197,Z7140,Z3197,Z3197⟩⟩,⟨⟨Z768,(R Z4994 u12 12),Z768,Z768⟩,⟨(R u91 Z1592 91),Z5508,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,Z6727,Z2645,Z2645⟩,⟨Z3315,Z7518,Z3315,Z3315⟩⟩,⟨⟨Z989,Z5108,Z989,Z989⟩,⟨(R u37 Z1973 37),(R Z5709 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2805 u102 102),Z6861,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z4122,Z7775,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4538 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1351,Z5316,Z1351,Z1351⟩,⟨Z2358,Z6022,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7026,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z645,(R (R Z4912 u12 12) u42 42),Z645,Z645⟩,⟨Z1512,(R Z5413 u56 56),Z1512,Z1512⟩,⟨(R Z2482 u108 108),(R Z6438 u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3233,Z7165,Z3233,Z3233⟩⟩,⟨⟨(R (R u16 (R (R Z802 u8 8) u12 12) 16) u144 144),(R (R Z5018 u12 12) u36 36),(R (R u16 (R (R Z802 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z802 u8 8) u12 12) 16) u144 144)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5545 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,(R Z6766 u85 85),Z2681,Z2681⟩,⟨Z3579,Z7558,Z3579,Z3579⟩⟩,⟨⟨(R Z1041 u88 88),(R Z5138 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R Z5743 u56 56),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2847,Z6887,Z2847,Z2847⟩,⟨Z4198,Z7808,Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4320,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1109 24),Z5176,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z5775 u36 36) u56 56),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R Z2908 u88 88),Z6930,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4592 u42 42),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1392 91),(R Z5342 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2406 u175 175),Z6090,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u121 Z3136 121),Z7066,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R (R Z4943 u12 12) u42 42),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1540,Z5456,Z1540,Z1540⟩,⟨Z2571,Z6614,Z2571,Z2571⟩,⟨Z3270,Z7364,Z3270,Z3270⟩⟩,⟨⟨Z918,Z5073,Z918,Z918⟩,⟨(R Z1867 u98 98),Z5591,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 Z2710 37),(R Z6807 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3873,(R Z7618 u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4396,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1152 24),Z5201,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2229 44),(R Z5847 u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2940 121),(R Z6968 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4664,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1428 91),(R Z5364 u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2432,Z6166,Z2432,Z2432⟩,⟨Z3181,(R Z7103 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z722 u74 74),(R Z4967 u12 12),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1560 27),Z5488,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2618,Z6706,Z2618,Z2618⟩,⟨Z3303,Z7394,Z3303,Z3303⟩⟩,⟨⟨(R u27 Z941 27),Z5091,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),Z5642,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2783,Z6838,Z2783,Z2783⟩,⟨(R Z4078 u12 12),Z7711,(R Z4078 u12 12),(R Z4078 u12 12)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4498 u56 56),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R Z5269 u36 36),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152)⟩,⟨(R u101 Z2317 101),Z5966,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),Z7007,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4724,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,(R (R Z5386 u42 42) u56 56),Z1500,Z1500⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6390,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3201,Z7146,Z3201,Z3201⟩⟩,⟨⟨(R Z773 u80 80),(R Z4999 u12 12),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨Z2651,Z6732,Z2651,Z2651⟩,⟨Z3508,Z7538,Z3508,Z3508⟩⟩,⟨⟨(R u24 Z1008 24),(R Z5117 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1987 101),(R Z5715 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R (R Z2830 u56 56) u183 183),Z6871,(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩,⟨Z4146,Z7785,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4546,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1357 u74 74),Z5321,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2367,Z6038,Z2367,Z2367⟩,⟨(R u44 Z3066 44),Z7030,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z666,(R (R Z4917 u12 12) u56 56),Z666,Z666⟩,⟨Z1516,Z5420,Z1516,Z1516⟩,⟨(R (R Z2486 u80 80) u108 108),Z6518,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3240,Z7170,Z3240,Z3240⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z5025 u12 12) u42 42) u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z5549 u36 36),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2686,Z6773,Z2686,Z2686⟩,⟨Z3596,Z7563,Z3596,Z3596⟩⟩,⟨⟨(R Z1065 u149 149),Z5146,(R Z1065 u149 149),(R Z1065 u149 149)⟩,⟨Z2045,(R Z5748 u56 56),Z2045,Z2045⟩,⟨Z2853,Z6893,Z2853,Z2853⟩,⟨(R Z4214 u36 36),Z7812,(R Z4214 u36 36),(R Z4214 u36 36)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4264,Z7835,(R u1 Z15 1)⟩,⟨(R u24 Z1096 24),(R (R Z5153 u36 36) u56 56),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u72 Z2056 72),(R (R Z5754 u36 36) u42 42),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2858,Z6899,Z2858,Z2858⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4556 u36 36) u42 42),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1380 91),Z5327,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2377 u102 102),Z6058,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3096,Z7035,Z3096,Z3096⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4924 u12 12),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1527,(R Z5427 u56 56),Z1527,Z1527⟩,⟨(R u121 Z2525 121),Z6580,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3252,Z7315,Z3252,Z3252⟩⟩,⟨⟨Z894,(R Z5039 u12 12),Z894,Z894⟩,⟨Z1812,(R Z5568 u56 56),Z1812,Z1812⟩,⟨Z2691,Z6778,Z2691,Z2691⟩,⟨Z3780,(R Z7585 u85 85),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4332 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z5181,Z1138,Z1138⟩,⟨Z2170,(R Z5782 u36 36),Z2170,Z2170⟩,⟨(R u57 Z2923 57),Z6953,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4612 u42 42),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1398 27),Z5350,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,Z6106,Z2415,Z2415⟩,⟨(R u121 Z3144 121),Z7087,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4953 u12 12),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1545,Z5463,Z1545,Z1545⟩,⟨Z2585,Z6626,Z2585,Z2585⟩,⟨Z3280,Z7372,Z3280,Z3280⟩⟩,⟨⟨Z925,(R Z5078 u36 36),Z925,Z925⟩,⟨(R u37 Z1880 37),(R Z5604 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),(R Z6814 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3881,(R Z7626 u85 85),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4424,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5214,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),Z5852,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2945 121),Z6986,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z4680 u56 56),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1455,Z5371,Z1455,Z1455⟩,⟨Z2437,Z6258,Z2437,Z2437⟩,⟨Z3187,Z7123,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4975 u12 12) u56 56),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1571 27),Z5493,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,Z6717,Z2630,Z2630⟩,⟨Z3308,(R Z7495 u85 85),Z3308,Z3308⟩⟩,⟨⟨(R u91 Z971 91),(R Z5098 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),Z5662,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2792,Z6853,Z2792,Z2792⟩,⟨(R Z4094 u12 12),Z7725,(R Z4094 u12 12),(R Z4094 u12 12)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4516 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5294 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨(R u121 Z2982 121),Z7013,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4905 u12 12),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1505,Z5401,Z1505,Z1505⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6414 u85 85),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3206,Z7151,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5008 u12 12) u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1645,(R Z5532 u36 36),Z1645,Z1645⟩,⟨Z2674,Z6742,Z2674,Z2674⟩,⟨Z3564,Z7544,Z3564,Z3564⟩⟩,⟨⟨Z1030,Z5125,Z1030,Z1030⟩,⟨(R u101 Z1998 101),Z5733,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,Z6876,Z2837,Z2837⟩,⟨Z4168,Z7793,Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4286,Z7846,(R u65 Z22 65)⟩,⟨Z1100,(R Z5158 u42 42),Z1100,Z1100⟩,⟨(R u121 Z2096 121),(R (R Z5764 u36 36) u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2890,Z6921,Z2890,Z2890⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R Z4572 u36 36),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u91 Z1384 91),Z5334,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z6070,Z2382,Z2382⟩,⟨(R Z3102 u108 108),Z7057,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4929 u12 12),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1531,Z5440,Z1531,Z1531⟩,⟨Z2541,Z6594,Z2541,Z2541⟩,⟨Z3260,(R Z7331 u85 85),Z3260,Z3260⟩⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z5059,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨Z1817,(R Z5577 u56 56),Z1817,Z1817⟩,⟨Z2695,Z6798,Z2695,Z2695⟩,⟨Z3792,(R Z7604 u85 85),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4348,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5188 u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2211,(R Z5787 u36 36),Z2211,Z2211⟩,⟨(R u121 Z2933 121),Z6958,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4640,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u91 Z1421 91),Z5356,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,Z6134,Z2421,Z2421⟩,⟨Z3158,Z7093,Z3158,Z3158⟩⟩,⟨⟨Z706,(R (R Z4957 u12 12) u42 42),Z706,Z706⟩,⟨Z1549,(R (R Z5469 u36 36) u56 56),Z1549,Z1549⟩,⟨(R Z2591 u98 98),Z6690,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3293,Z7376,Z3293,Z3293⟩⟩,⟨⟨Z929,(R Z5084 u56 56),Z929,Z929⟩,⟨(R u101 Z1894 101),(R Z5615 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,Z6830,Z2771,Z2771⟩,⟨(R Z4052 u12 12),Z7700,(R Z4052 u12 12),(R Z4052 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u8 8) u12 12) u132 132),Z4444,(R (R (R (R Z162 u2 2) u8 8) u12 12) u132 132),(R (R (R (R Z162 u2 2) u8 8) u12 12) u132 132)⟩,⟨(R Z1199 u88 88),Z5230,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z2291 37),(R Z5865 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z6990,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4704,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1477,(R Z5377 u36 36),Z1477,Z1477⟩,⟨(R u44 Z2441 44),(R Z6350 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3194,Z7127,Z3194,Z3194⟩⟩,⟨⟨Z764,(R (R Z4987 u12 12) u56 56),Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z5505 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,Z6723,Z2641,Z2641⟩,⟨Z3312,Z7513,Z3312,Z3312⟩⟩,⟨⟨(R u91 Z980 91),Z5104,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),Z5690,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2802 u102 102),Z6858,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨(R Z4112 u12 12),Z7772,(R Z4112 u12 12),(R Z4112 u12 12)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4528,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u10 Z1324 10),Z5313,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6014,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7023,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z640 u141 141),(R Z4909 u12 12),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1509,Z5407,Z1509,Z1509⟩,⟨Z2464,(R Z6426 u85 85),Z2464,Z2464⟩,⟨Z3210,Z7161,Z3210,Z3210⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u12 12) 16) u144 144),(R (R Z5014 u12 12) u36 36),(R (R u16 (R (R Z799 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z799 u8 8) u12 12) 16) u144 144)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5540,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2678,Z6746,Z2678,Z2678⟩,⟨Z3572,Z7555,Z3572,Z3572⟩⟩,⟨⟨(R Z1037 u88 88),Z5133,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),Z5737,(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2842,Z6882,Z2842,Z2842⟩,⟨Z4184,Z7805,Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4304,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1106 24),Z5172,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2109 121),(R Z5772 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2897,Z6927,Z2897,Z2897⟩⟩,⟨⟨(R u72 Z331 72),(R Z4582 u36 36),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1389 91),Z5339,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,Z6082,Z2398,Z2398⟩,⟨(R u57 Z3112 57),Z7063,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z681,(R Z4940 u12 12),Z681,Z681⟩,⟨Z1537,Z5451,Z1537,Z1537⟩,⟨(R u34 Z2560 34),Z6608,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3265,Z7348,Z3265,Z3265⟩⟩,⟨⟨Z913,Z5066,Z913,Z913⟩,⟨Z1863,Z5584,Z1863,Z1863⟩,⟨Z2699,Z6803,Z2699,Z2699⟩,⟨Z3861,(R Z7609 u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4382 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),Z5195,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2220 u108 108),(R (R Z5812 u42 42) u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2937 121),(R Z6965 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4658 u56 56),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1425 91),Z5361,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2429,Z6154,Z2429,Z2429⟩,⟨Z3178,(R Z7099 u85 85),Z3178,Z3178⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4963 u12 12),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u27 Z1554 27),(R Z5474 u42 42),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,Z6700,Z2600,Z2600⟩,⟨Z3299,Z7388,Z3299,Z3299⟩⟩,⟨⟨Z933,Z5088,Z933,Z933⟩,⟨(R u101 Z1898 101),Z5636,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),Z6835,(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩,⟨(R Z4072 u12 12),Z7708,(R Z4072 u12 12),(R Z4072 u12 12)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4464,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1212 24),(R Z5248 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2311 101),Z5954,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2974 121),Z7004,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4716 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1496,(R Z5381 u36 36),Z1496,Z1496⟩,⟨(R u16 Z2445 16),Z6378,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3198,Z7141,Z3198,Z3198⟩⟩,⟨⟨Z770,(R Z4995 u12 12),Z770,Z770⟩,⟨(R u91 Z1596 91),Z5509,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z6728,Z2646,Z2646⟩,⟨Z3316,Z7531,Z3316,Z3316⟩⟩,⟨⟨(R u24 Z1001 24),(R Z5111 u56 56),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1974 37),(R Z5710 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2806,Z6862,Z2806,Z2806⟩,⟨Z4128,Z7782,Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4540 u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1354 u74 74),(R Z5317 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2359,Z6026,Z2359,Z2359⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7027,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z647,(R Z4913 u12 12),Z647,Z647⟩,⟨Z1513,Z5415,Z1513,Z1513⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6442 u85 85),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3234,Z7166,Z3234,Z3234⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u12 12) 16) u144 144),(R (R Z5020 u12 12) u36 36),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u144 144)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5546 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2683,Z6768,Z2683,Z2683⟩,⟨Z3589,Z7560,Z3589,Z3589⟩⟩,⟨⟨Z1044,(R Z5139 u42 42),Z1044,Z1044⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),Z5745,(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,⟨Z2849,(R Z6888 u85 85),Z2849,Z2849⟩,⟨Z4200,Z7809,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4324,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1110 24),Z5177,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5776 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2909 u88 88),Z6931,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u72 Z336 72),(R Z4596 u42 42),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1393 91),Z5345,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2407 u175 175),Z6092,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨(R u121 Z3137 121),Z7067,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4945 u12 12),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1541,Z5457,Z1541,Z1541⟩,⟨Z2574,Z6616,Z2574,Z2574⟩,⟨Z3271,Z7365,Z3271,Z3271⟩⟩,⟨⟨Z920,Z5074,Z920,Z920⟩,⟨(R (R Z1868 u98 98) u108 108),Z5596,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2716 37),(R Z6809 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3874,(R Z7621 u85 85),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4406 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1158 24),Z5205,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44) u172 172),(R Z5848 u56 56),(R (R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44) u172 172),(R (R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2941 121),(R Z6969 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4666,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1429 91),Z5366,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2433,Z6168,Z2433,Z2433⟩,⟨Z3182,(R Z7105 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4968 u12 12),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u27 Z1564 27),Z5489,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2621,Z6710,Z2621,Z2621⟩,⟨Z3304,Z7395,Z3304,Z3304⟩⟩,⟨⟨(R u27 Z945 27),(R Z5092 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),Z5656,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2784,Z6848,Z2784,Z2784⟩,⟨(R Z4080 u12 12),Z7718,(R Z4080 u12 12),(R Z4080 u12 12)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4500 u56 56),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),(R Z5270 u36 36),(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152)⟩,⟨(R u101 Z2320 101),Z5974,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),Z7008,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4726,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,(R Z5387 u42 42),Z1501,Z1501⟩,⟨Z2449,Z6394,Z2449,Z2449⟩,⟨Z3202,Z7147,Z3202,Z3202⟩⟩,⟨⟨(R Z774 u80 80),(R Z5000 u12 12),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5519,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2656,Z6734,Z2656,Z2656⟩,⟨Z3509,Z7540,Z3509,Z3509⟩⟩,⟨⟨Z1013,Z5119,Z1013,Z1013⟩,⟨(R u101 Z1988 101),(R Z5716 u36 36),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2832 u183 183),Z6872,(R Z2832 u183 183),(R Z2832 u183 183)⟩,⟨Z4148,Z7786,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z4548,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1358 u74 74),(R Z5323 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2368,Z6040,Z2368,Z2368⟩,⟨(R u44 Z3069 44),Z7031,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z668,(R Z4918 u12 12),Z668,Z668⟩,⟨Z1517,(R Z5421 u36 36),Z1517,Z1517⟩,⟨(R (R Z2487 u80 80) u108 108),Z6526,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3245,Z7171,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z5026 u12 12) u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z5550 u36 36),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2687,Z6774,Z2687,Z2687⟩,⟨Z3620,(R Z7579 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R Z1066 u149 149),(R (R Z5148 u36 36) u42 42),(R Z1066 u149 149),(R Z1066 u149 149)⟩,⟨(R u72 Z2046 72),(R Z5749 u56 56),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2854,Z6895,Z2854,Z2854⟩,⟨(R Z4216 u36 36),Z7814,(R Z4216 u36 36),(R Z4216 u36 36)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4272,Z7836,(R u65 Z19 65)⟩,⟨(R u24 Z1097 24),(R Z5154 u36 36),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u72 Z2057 72),(R (R (R Z5757 u36 36) u42 42) u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2886,Z6900,Z2886,Z2886⟩⟩,⟨⟨Z290,(R Z4560 u36 36),Z290,Z290⟩,⟨(R u91 Z1381 91),Z5329,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2379 u102 102),Z6060,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3099 u108 108),Z7036,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4926 u12 12),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1528,Z5431,Z1528,Z1528⟩,⟨(R u121 Z2529 121),Z6584,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3257,Z7316,Z3257,Z3257⟩⟩,⟨⟨Z896,(R (R Z5043 u12 12) u56 56),Z896,Z896⟩,⟨Z1813,Z5569,Z1813,Z1813⟩,⟨Z2692,(R Z6793 u85 85),Z2692,Z2692⟩,⟨Z3784,(R Z7597 u85 85),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4336 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R Z5183 u56 56),Z1139,Z1139⟩,⟨(R u44 Z2175 44),(R (R Z5783 u36 36) u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2930 121),Z6954,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4616 u42 42),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1399 27),Z5351,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,Z6114,Z2416,Z2416⟩,⟨(R u121 Z3149 121),Z7089,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4954 u12 12),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1546,(R Z5466 u36 36),Z1546,Z1546⟩,⟨(R Z2588 u98 98),Z6628,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,Z7373,Z3283,Z3283⟩⟩,⟨⟨Z926,Z5081,Z926,Z926⟩,⟨(R u37 Z1881 37),Z5605,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2740 101),(R Z6815 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3882,(R Z7629 u85 85),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5215,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2281 37),(R Z5853 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2946,Z6987,Z2946,Z2946⟩⟩,⟨⟨(R (R (R (R u10 (R Z485 u2 2) 10) u12 12) u42 42) u138 138),Z4684,(R (R (R (R u10 (R Z485 u2 2) 10) u12 12) u42 42) u138 138),(R (R (R (R u10 (R Z485 u2 2) 10) u12 12) u42 42) u138 138)⟩,⟨Z1469,Z5372,Z1469,Z1469⟩,⟨Z2438,Z6260,Z2438,Z2438⟩,⟨Z3188,Z7124,Z3188,Z3188⟩⟩,⟨⟨(R u16 Z733 16),(R Z4979 u12 12),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1580 91),(R Z5495 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,(R Z6718 u85 85),Z2632,Z2632⟩,⟨Z3309,(R Z7496 u85 85),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z973 91),Z5099,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),(R Z5670 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2794,Z6854,Z2794,Z2794⟩,⟨(R Z4096 u12 12),Z7728,(R Z4096 u12 12),(R Z4096 u12 12)⟩⟩⟩,⟨⟨⟨Z187,(R Z4520 u42 42),Z187,Z187⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5299 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z5998,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z2998,Z7014,Z2998,Z2998⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4906 u12 12),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1506,Z5402,Z1506,Z1506⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6416 u85 85),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3207,Z7158,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z787 16),(R Z5010 u12 12),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5535,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2675,Z6743,Z2675,Z2675⟩,⟨Z3566,Z7545,Z3566,Z3566⟩⟩,⟨⟨Z1031,Z5127,Z1031,Z1031⟩,⟨(R u101 Z1999 101),(R Z5734 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2839,Z6878,Z2839,Z2839⟩,⟨(R Z4174 u56 56),Z7795,(R Z4174 u56 56),(R Z4174 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4288,Z7848,(R u65 Z23 65)⟩,⟨Z1101,(R Z5163 u42 42),Z1101,Z1101⟩,⟨(R u121 Z2100 121),(R Z5767 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2891,Z6923,Z2891,Z2891⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R (R Z4574 u36 36) u56 56),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u91 Z1385 91),Z5335,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,Z6072,Z2388,Z2388⟩,⟨(R Z3103 u108 108),Z7059,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4930 u12 12),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1532,Z5441,Z1532,Z1532⟩,⟨(R u34 Z2553 34),Z6598,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3262,Z7344,Z3262,Z3262⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5062,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1850,Z5578,Z1850,Z1850⟩,⟨Z2696,Z6800,Z2696,Z2696⟩,⟨Z3830,(R Z7606 u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R Z4356 u56 56),Z88,Z88⟩,⟨(R (R Z1143 u85 85) u88 88),Z5190,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2214,(R Z5788 u36 36),Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R Z6960 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4644,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u91 Z1422 91),Z5357,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,Z6136,Z2424,Z2424⟩,⟨Z3172,Z7094,Z3172,Z3172⟩⟩,⟨⟨Z707,(R Z4958 u12 12),Z707,Z707⟩,⟨Z1550,(R Z5470 u36 36),Z1550,Z1550⟩,⟨(R Z2592 u98 98),Z6694,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3294,Z7383,Z3294,Z3294⟩⟩,⟨⟨Z930,Z5085,Z930,Z930⟩,⟨(R u101 Z1895 101),(R Z5616 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),Z6831,(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩,⟨(R Z4054 u12 12),Z7701,(R Z4054 u12 12),(R Z4054 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z163 u2 2) u8 8) u12 12) u36 36) u132 132),Z4448,(R (R (R (R (R Z163 u2 2) u8 8) u12 12) u36 36) u132 132),(R (R (R (R (R Z163 u2 2) u8 8) u12 12) u36 36) u132 132)⟩,⟨(R u24 Z1202 24),(R Z5231 u56 56),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2304 101),(R Z5869 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),Z6991,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4710 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,(R (R Z5378 u36 36) u56 56),Z1483,Z1483⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6358,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3195,Z7137,Z3195,Z3195⟩⟩,⟨⟨Z765,(R Z4991 u12 12),Z765,Z765⟩,⟨(R u91 Z1590 91),Z5506,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,Z6725,Z2642,Z2642⟩,⟨Z3313,Z7514,Z3313,Z3313⟩⟩,⟨⟨(R u91 Z982 91),(R Z5105 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1971 37),Z5691,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2803 u102 102),Z6859,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨(R Z4116 u12 12),Z7773,(R Z4116 u12 12),(R Z4116 u12 12)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4532,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1329,Z5314,Z1329,Z1329⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6016,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7024,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z642 u141 141),(R Z4910 u12 12),(R Z642 u141 141),(R Z642 u141 141)⟩,⟨Z1510,(R Z5408 u56 56),Z1510,Z1510⟩,⟨Z2469,(R Z6430 u85 85),Z2469,Z2469⟩,⟨Z3211,Z7162,Z3211,Z3211⟩⟩,⟨⟨(R (R u16 (R Z800 u12 12) 16) u144 144),(R (R Z5015 u12 12) u36 36),(R (R u16 (R Z800 u12 12) 16) u144 144),(R (R u16 (R Z800 u12 12) 16) u144 144)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5542 u36 36) u42 42),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2679,Z6747,Z2679,Z2679⟩,⟨Z3575,Z7556,Z3575,Z3575⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5134 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z5739 u56 56),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2843,Z6883,Z2843,Z2843⟩,⟨Z4192,Z7806,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1107 24),(R Z5174 u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2112,(R Z5773 u36 36),Z2112,Z2112⟩,⟨Z2899,Z6928,Z2899,Z2899⟩⟩,⟨⟨(R u72 Z332 72),(R Z4584 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1390 91),Z5340,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6086,Z2401,Z2401⟩,⟨(R u57 Z3118 57),Z7064,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z4941 u12 12),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1538,Z5452,Z1538,Z1538⟩,⟨Z2563,Z6610,Z2563,Z2563⟩,⟨Z3267,Z7349,Z3267,Z3267⟩⟩,⟨⟨Z914,(R Z5069 u56 56),Z914,Z914⟩,⟨(R (R Z1865 u98 98) u108 108),Z5587,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2700,Z6804,Z2700,Z2700⟩,⟨Z3862,(R Z7610 u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4384 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5196,Z1148,Z1148⟩,⟨(R Z2221 u108 108),(R Z5819 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2938 121),(R Z6966 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4660 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1426 91),Z5362,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2430,Z6158,Z2430,Z2430⟩,⟨Z3179,(R Z7101 u85 85),Z3179,Z3179⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4964 u12 12),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u27 Z1558 27),Z5481,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2615,Z6702,Z2615,Z2615⟩,⟨Z3301,Z7389,Z3301,Z3301⟩⟩,⟨⟨Z934,Z5089,Z934,Z934⟩,⟨(R u101 Z1899 101),Z5640,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2780,Z6836,Z2780,Z2780⟩,⟨(R Z4074 u12 12),Z7709,(R Z4074 u12 12),(R Z4074 u12 12)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4472,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R u24 (R Z1222 u8 8) 24) u152 152),Z5252,(R (R u24 (R Z1222 u8 8) 24) u152 152),(R (R u24 (R Z1222 u8 8) 24) u152 152)⟩,⟨(R u101 Z2313 101),Z5956,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),Z7005,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4720 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1498 u85 85),(R Z5382 u42 42),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2446 44),Z6386,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3199,Z7142,Z3199,Z3199⟩⟩,⟨⟨(R Z771 u80 80),(R Z4997 u12 12),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1597 91),Z5510,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z6729,Z2647,Z2647⟩,⟨Z3339,Z7533,Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1002 24),Z5115,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1985 101),(R (R Z5713 u36 36) u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2824,Z6869,Z2824,Z2824⟩,⟨Z4140,Z7783,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4542,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1355,(R Z5318 u42 42),Z1355,Z1355⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7028,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z648,(R Z4914 u12 12),Z648,Z648⟩,⟨Z1514,Z5416,Z1514,Z1514⟩,⟨(R (R Z2484 u80 80) u108 108),Z6498,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3237,Z7167,Z3237,Z3237⟩⟩,⟨⟨Z830,(R (R Z5021 u12 12) u42 42),Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5547 u36 36) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2684,Z6770,Z2684,Z2684⟩,⟨Z3591,Z7561,Z3591,Z3591⟩⟩,⟨⟨Z1051,Z5141,Z1051,Z1051⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),Z5746,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2850,Z6890,Z2850,Z2850⟩,⟨Z4210,Z7810,Z4210,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1111 24),Z5178,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5778 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R Z2910 u88 88),(R Z6946 u85 85),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z352,(R Z4600 u42 42),Z352,Z352⟩,⟨Z1394,Z5346,Z1394,Z1394⟩,⟨Z2409,Z6094,Z2409,Z2409⟩,⟨(R u121 Z3138 121),(R Z7082 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4946 u12 12),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1542,(R Z5460 u56 56),Z1542,Z1542⟩,⟨Z2578,Z6618,Z2578,Z2578⟩,⟨Z3274,Z7366,Z3274,Z3274⟩⟩,⟨⟨Z921,Z5075,Z921,Z921⟩,⟨(R Z1869 u108 108),Z5600,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2729 101),(R Z6810 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3875,(R Z7622 u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4408 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,Z5208,Z1164,Z1164⟩,⟨(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u172 172),(R Z5849 u56 56),(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u172 172),(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2942 121),(R Z6970 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4668,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1430 91),Z5367,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2434,Z6238,Z2434,Z2434⟩,⟨Z3183,Z7119,Z3183,Z3183⟩⟩,⟨⟨Z724,(R (R Z4969 u12 12) u36 36),Z724,Z724⟩,⟨(R u27 Z1565 27),(R Z5490 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2623,Z6712,Z2623,Z2623⟩,⟨Z3305,Z7397,Z3305,Z3305⟩⟩,⟨⟨(R u27 Z954 27),(R Z5093 u42 42),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5659 u56 56),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2786,Z6850,Z2786,Z2786⟩,⟨(R (R Z4084 u12 12) u36 36),Z7719,(R (R Z4084 u12 12) u36 36),(R (R Z4084 u12 12) u36 36)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4504,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5276 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R Z5978 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),Z7010,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,Z4728,Z560,Z560⟩,⟨Z1502,Z5397,Z1502,Z1502⟩,⟨(R u16 Z2450 16),Z6398,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3203,Z7148,Z3203,Z3203⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z5002 u12 12) u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u24 Z1621 24),Z5521,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2662,(R Z6735 u85 85),Z2662,Z2662⟩,⟨Z3512,Z7541,Z3512,Z3512⟩⟩,⟨⟨Z1018,Z5120,Z1018,Z1018⟩,⟨(R u101 Z1995 101),(R Z5718 u42 42),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2833,Z6873,Z2833,Z2833⟩,⟨(R Z4150 u36 36),Z7787,(R Z4150 u36 36),(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4550,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u27 Z1377 27),Z5324,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,Z6046,Z2371,Z2371⟩,⟨Z3074,Z7032,Z3074,Z3074⟩⟩,⟨⟨Z669,(R Z4919 u12 12),Z669,Z669⟩,⟨Z1518,(R Z5422 u42 42),Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z6570,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,Z7172,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z872 65),(R Z5036 u12 12),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1799,(R Z5552 u42 42),Z1799,Z1799⟩,⟨Z2688,Z6775,Z2688,Z2688⟩,⟨Z3718,(R Z7580 u85 85),Z3718,Z3718⟩⟩,⟨⟨(R Z1067 u149 149),(R Z5149 u36 36),(R Z1067 u149 149),(R Z1067 u149 149)⟩,⟨(R u72 Z2047 72),Z5750,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2855,Z6896,Z2855,Z2855⟩,⟨(R Z4240 u56 56),Z7815,(R Z4240 u56 56),(R Z4240 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34164 ok34164)
