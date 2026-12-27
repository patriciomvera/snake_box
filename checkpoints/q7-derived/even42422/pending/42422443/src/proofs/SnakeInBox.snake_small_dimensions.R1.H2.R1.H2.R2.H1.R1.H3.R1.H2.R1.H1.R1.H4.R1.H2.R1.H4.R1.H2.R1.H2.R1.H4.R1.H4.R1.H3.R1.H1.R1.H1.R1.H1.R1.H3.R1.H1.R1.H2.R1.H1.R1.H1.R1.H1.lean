import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 6862999537914772619308) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 8781541969884674048014) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500754985) (lf 9445732885811436437596) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 7674476113383164837896) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107586579) (lf 1818718) (lf 6107586579) (lf 6107586579)) (lf 2056419)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (node (lf 134702591025317) (lf 8560289124092278980616) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861148) (lf 8117360113933724549152) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719069)) (node (node (lf 53328528777241) (lf 9150593950447406153752) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 129751768203276) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010214945) (lf 122058407919676) (lf 70925010214945) (lf 70925010214945)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 123156980039726) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504854511622) (lf 114359544709146) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1925227)) (node (node (lf 1677910035) (lf 102264782405656) (lf 1677910035) (lf 1677910035)) (node (lf 1433647) (lf 122054918258696) (lf 1433647) (lf 1433647)) (node (lf 6376054855) (lf 122060555403356) (lf 6376054855) (lf 6376054855)) (lf 16712114357)) (node (node (lf 103914386186381) (lf 139650862661696) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825639465) (lf 1146892) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 8117459193125526880288) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023726687)) (node (node (lf 123708011454617) (lf 94568469331996) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472885) (lf 8707854071681992327180) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214430625952) (lf 130855172161606) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3260687))) (node (node (node (lf 10134560903) (lf 3277151) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 8265105220901695832128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 181426532859982) (lf 140748226822176) (lf 181426532859982) (lf 181426532859982)) (lf 13429788191944845590572)) (node (node (lf 2214797321) (lf 116558702215196) (lf 2214797321) (lf 2214797321)) (node (lf 131403384938639) (lf 6493992579054663139336) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510256153) (lf 8781388854094412939290) (lf 6510256153) (lf 6510256153)) (lf 140754200461496)) (node (node (lf 52229017165839) (lf 1867876) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 8781343810401557757964) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 8191147092427720228900) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841377)) (node (node (lf 88253503491431971867082756) (lf 9298167905236374257692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 127552879132686) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132963) (lf 140752387571806) (lf 130307766132963) (lf 130307766132963)) (lf 3326241))) (node (node (node (lf 10268778631) (lf 3342701) (lf 10268778631) (lf 10268778631)) (node (lf 7315267629) (lf 139653010145376) (lf 7315267629) (lf 7315267629)) (node (lf 6375989319) (lf 127555160834096) (lf 6375989319) (lf 6375989319)) (lf 13503584176538450182222)) (node (node (lf 10404369013426501156891) (lf 136350717116456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1369129474381414440) (lf 122054918258696) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853147) (lf 9445624763136495632410) (lf 14832853147) (lf 14832853147)) (lf 16846250171)) (node (node (lf 122606218043535) (lf 8264898033328603856920) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026805) (lf 7674584201973245181964) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 8781650068370359042084) (lf 53332690051105) (lf 53332690051105)) (lf 141304358969537)) (node (node (lf 125905692565637) (lf 94569274638376) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738222010417) (lf 8191147080333092323342) (lf 35738222010417) (lf 35738222010417)) (node (lf 13208364209916567371814) (lf 8781650087062056714310) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3309873)))) (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 9297996777246626889772) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 8707800029585975410702) (lf 141300197630113) (lf 141300197630113)) (lf 1621361843598311464)) (node (node (lf 1216014783430770703) (lf 3441021) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103915728511117) (lf 6936615357632695353352) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 2097280) (lf 14698602707) (lf 14698602707)) (lf 2007157)) (node (node (lf 33537051025421) (lf 116560715481146) (lf 33537051025421) (lf 33537051025421)) (node (lf 134153036562613) (lf 6936615359831718608908) (lf 134153036562613) (lf 134153036562613)) (node (lf 139103322218715) (lf 8117414157129253093408) (lf 139103322218715) (lf 139103322218715)) (lf 141304224522429)) (node (node (lf 10625756967207516225564) (lf 7895918118056491204636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 8117459182130410602508) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490641) (lf 140750105870396) (lf 141302345490641) (lf 141302345490641)) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3293521) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222821) (lf 8264979113515059462196) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638077639) (lf 130852219371546) (lf 15638077639) (lf 15638077639)) (lf 1007723)) (node (node (lf 10268893331) (lf 123155503644696) (lf 10268893331) (lf 10268893331)) (node (lf 7449485359) (lf 6493947543058389352456) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 140752253354076) (lf 122609976533143) (lf 122609976533143)) (lf 16443547861)) (node (node (lf 121506840682637) (lf 136353669906516) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 122055186694156) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 9445624766435030515744) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887615)) (node (node (lf 1008911880453079196) (lf 98966515908636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905971885) (lf 8707863078881247084556) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 127557308317776) (lf 15772459235) (lf 15772459235)) (lf 3162395))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (node (lf 3154485283) (lf 138551351017536) (lf 3154485283) (lf 3154485283)) (node (lf 15705260236) (lf 108862657576996) (lf 15705260236) (lf 15705260236)) (lf 139104127590605)) (node (node (lf 87971199107208) (lf 136349911810076) (lf 87971199107208) (lf 87971199107208)) (node (lf 1071953480082833550) (lf 8191093033839028895752) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1549304248956256280) (lf 108861986488346) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8389615707)) (node (node (lf 88521357615255) (lf 2064508) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751533025091610) (lf 87970325725196) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699612375) (lf 108862657576996) (lf 140202699612375) (lf 140202699612375)) (lf 70927023611969)) (node (node (lf 95119098552483) (lf 9150611967044938924060) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 84671925010446) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 140753327095916) (lf 130307766132901) (lf 130307766132901)) (lf 3326245))) (node (node (node (lf 756688309476966532) (lf 3260783) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094009357) (lf 138553766936676) (lf 4094009357) (lf 4094009357)) (node (lf 6375989263) (lf 1540156) (lf 6375989263) (lf 6375989263)) (lf 131407411994799)) (node (node (lf 102815008792731) (lf 105564659515436) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766697) (lf 140746616209416) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569883) (lf 8707800036183045177370) (lf 14698569883) (lf 14698569883)) (lf 68727732019293)) (node (node (lf 8191210140627843104918) (lf 9150359763266782461976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 9445471633052583362572) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329681) (lf 120958090969136) (lf 70925010329681) (lf 70925010329681)) (lf 141304224555201)) (node (node (lf 8412490009117514285188) (lf 7822257249148155150376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862534705) (lf 108861181181966) (lf 70922862534705) (lf 70922862534705)) (node (lf 131407277777095) (lf 8191345275000580702288) (lf 131407277777095) (lf 131407277777095)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 9150539918246993887276) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595480224) (lf 8781650056275731136526) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 128108608659625)) (node (node (lf 11678113926) (lf 3211649) (lf 11678113926) (lf 11678113926)) (node (lf 130304812884133) (lf 84671522357256) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 129755660517446) (lf 1744981) (lf 1744981)) (lf 8389566565)) (node (node (lf 51129505521677) (lf 136351925076026) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 8117206980551277395980) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 114359947362336) (lf 123709890928797) (lf 123709890928797)) (lf 139104127525053)) (node (node (lf 106113677910173) (lf 7084306414808068325404) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187757) (lf 9445624755439914237964) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890896033) (lf 8707755018878469062716) (lf 123709890896033) (lf 123709890896033)) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160357) (lf 9298167918430513791028) (lf 128105521160357) (lf 128105521160357)) (node (lf 15570960582) (lf 103364830920736) (lf 15570960582) (lf 15570960582)) (lf 16040943843)) (node (node (lf 10671546515) (lf 138548666662936) (lf 10671546515) (lf 10671546515)) (node (lf 7449468943) (lf 7674539163777948139528) (lf 7449468943) (lf 7449468943)) (node (lf 122060220711062) (lf 130857722298476) (lf 122060220711062) (lf 122060220711062)) (lf 2039929)) (node (node (lf 990879889489084556) (lf 136353804124246) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622761) (lf 140746884644876) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 8191345248612301635616) (lf 69825364418591) (lf 69825364418591)) (lf 140203773386943)) (node (node (lf 303139) (lf 8265006121918684200988) (lf 303139) (lf 303139)) (node (lf 9298023808194401697964) (lf 84671925010446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442787) (lf 122060555403356) (lf 15772442787) (lf 15772442787)) (lf 3326235))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 1342130966160048162) (lf 123159530176596) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15906611405) (lf 127554355527716) (lf 15906611405) (lf 15906611405)) (lf 1135037413930598604)) (node (node (lf 101165808427144) (lf 123155906297886) (lf 101165808427144) (lf 101165808427144)) (node (lf 1450033) (lf 8707655911099364409352) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 127553684439066) (lf 6241869851) (lf 6241869851)) (lf 8255135803)) (node (node (lf 88521357582479) (lf 139654889193596) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001528610971) (lf 8560009903114404757516) (lf 138001528610971) (lf 138001528610971)) (node (lf 1008928926708973726) (lf 129753378816036) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926620958785)) (node (node (lf 125906229436579) (lf 139648446742556) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 7305631307199385174030) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 8707800060372300988486) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244331))) (node (node (node (lf 147337511141389) (lf 3482023) (lf 147337511141389) (lf 147337511141389)) (node (lf 26941055082509) (lf 139654620758136) (lf 26941055082509) (lf 26941055082509)) (node (lf 184724396580942) (lf 122058407919676) (lf 184724396580942) (lf 184724396580942)) (lf 131407344877742)) (node (node (lf 102815008776339) (lf 136350985551916) (lf 102815008776339) (lf 102815008776339)) (node (lf 105564995961004) (lf 8707754990291166740488) (lf 105564995961004) (lf 105564995961004)) (node (lf 68725987057755) (lf 8560280126788628873242) (lf 68725987057755) (lf 68725987057755)) (lf 68726792364093)) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 7305757406889440149516) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 130853695766576) (lf 8657838173) (lf 8657838173)) (lf 9482770506747171569856)) (node (node (lf 3154452519) (lf 7896161319033439420456) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 127552879132686) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071984270166999238) (lf 9445723872015111913552) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 102266258800686) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468229559387799623) (lf 96767358402586) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 136904835899561)) (node (node (lf 10403111059) (lf 86871619387416) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877965025444) (lf 1114120) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 134155184283858) (lf 122059750096976) (lf 134155184283858) (lf 134155184283858)) (lf 7852433461)) (node (node (lf 85837127663781805736280076) (lf 123158187999296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564823) (lf 87970325725196) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 129753110380576) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513899808129212)) (node (node (lf 123708011454623) (lf 9150341751067296202780) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399599773) (lf 8781587004781436207116) (lf 103916399599773) (lf 103916399599773)) (node (lf 1013431976714698912) (lf 120959567364166) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326221))) (node (node (node (lf 2617368583) (lf 3342685) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289417) (lf 9298023806540972556346) (lf 128104984289417) (lf 128104984289417)) (node (lf 15570960520) (lf 120957017227296) (lf 15570960520) (lf 15570960520)) (lf 68726792478765)) (node (node (lf 14429642887) (lf 95667980976156) (lf 14429642887) (lf 14429642887)) (node (lf 131403519221927) (lf 6936696422425988169736) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967255) (lf 7305631313796454940698) (lf 8120967255) (lf 8120967255)) (lf 136905641238713)) (node (node (lf 990895282853224588) (lf 1835104) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953526425) (lf 8117261023746805940236) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 9445732852826087604256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153061708313116862)) (node (node (lf 15235080355) (lf 8265105201110486532124) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808193998979228) (lf 1163278) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971941) (lf 140752253354076) (lf 59930430971941) (lf 59930430971941)) (lf 3211553))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 9150593984532266614870) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 103365904662576) (lf 5436465223) (lf 5436465223)) (lf 9298226494919463764140)) (node (node (lf 50031738724379) (lf 94569274638376) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737416605737) (lf 8560136001704948105224) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961242) (lf 7674737332057157451802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980598971)) (node (node (lf 122608365609119) (lf 8264852997332330070040) (lf 122608365609119) (lf 122608365609119)) (node (lf 1126004373065261210) (lf 6493992581253686394892) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1843297) (lf 8707800041680603316260) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 125906229469349) (lf 95668115193886) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 8191093037137563779086) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611172) (lf 8707854103567829532742) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178801))) (node (node (node (lf 112160656171140) (lf 3408249) (lf 112160656171140) (lf 112160656171140)) (node (lf 59926672416781) (lf 6493884492663606050824) (lf 59926672416781) (lf 59926672416781)) (node (lf 22549364817) (lf 140750105870396) (lf 22549364817) (lf 22549364817)) (lf 1666398940121808978)) (node (node (lf 981871590655615122) (lf 123156980039726) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363716799950966136868) (lf 8191291192222633558024) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 53332555767837) (lf 90170691190816) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180253)) (node (node (lf 35736342749209) (lf 8265105198911463276568) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311925) (lf 114358605185036) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 8560289146082511536176) (lf 70925010313249) (lf 70925010313249)) (lf 3162371)) (node (node (lf 11342766215) (lf 125355600674856) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171361) (lf 7674737325460087685134) (lf 106115557171361) (lf 106115557171361)) (node (lf 1071983720075411622) (lf 9445732879214366670928) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 7084360466799689891884) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 9445624756539425865742) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 9445777921807710224476) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1215997190170861574) (lf 3375485) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103915728511141) (lf 8781280757807751200776) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 1900648) (lf 14430150867) (lf 14430150867)) (lf 2056403)) (node (node (lf 18143888236557) (lf 1474612) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702859460773) (lf 9445777875628221857800) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492372788973043740) (lf 8191147090228696973344) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719037)) (node (node (lf 53330676293657) (lf 138548666662936) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 130851279847436) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212113) (lf 127555966140476) (lf 123710025212113) (lf 123710025212113)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 138550143057966) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503909063) (lf 120956614574106) (lf 15503909063) (lf 15503909063)) (lf 7449976939)) (node (node (lf 2080579607) (lf 105563317338136) (lf 2080579607) (lf 2080579607)) (node (lf 3288719399) (lf 127552476479496) (lf 3288719399) (lf 3288719399)) (node (lf 5839052823) (lf 127558113624156) (lf 5839052823) (lf 5839052823)) (lf 16980549861)) (node (node (lf 121506572230797) (lf 117661971955796) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 108861046964236) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976408625308) (lf 8191246169420499304480) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14093889002893577273406)) (node (node (lf 864779649745649816) (lf 95667980976156) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557073053) (lf 8781641047976964751372) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 140750776959046) (lf 6913040483) (lf 6913040483)) (lf 3293455))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 123158187999296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794253) (lf 96768029491236) (lf 1794253) (lf 1794253)) (lf 1639378441399468076)) (node (node (lf 88520954929289) (lf 117658213859356) (lf 88520954929289) (lf 88520954929289)) (node (lf 131404458745999) (lf 6936714436824497684488) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120868889) (lf 96767358402586) (lf 8120868889) (lf 8120868889)) (lf 136905574121656)) (node (node (lf 52228882915343) (lf 136354743648356) (lf 52228882915343) (lf 52228882915343)) (node (lf 9150449853405299277976) (lf 6051252709085342334988) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 103365099356196) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841345)) (node (node (lf 88255274414894044227608610) (lf 9371954881531346681884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 129751902421006) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425509) (lf 129757942218856) (lf 128108474425509) (lf 128108474425509)) (lf 3195173))) (node (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009381) (lf 9372081019704308629600) (lf 4094009381) (lf 4094009381)) (node (lf 7449731143) (lf 129754184122416) (lf 7449731143) (lf 7449731143)) (lf 13503516619794991923246)) (node (node (lf 10404369013426366930962) (lf 138549740404776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 97318524526761) (lf 127552476479496) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 8117504225823265783834) (lf 14967070931) (lf 14967070931)) (lf 16846119099)) (node (node (lf 122608365592719) (lf 7822194189957278826520) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026797) (lf 8117306059743079727116) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338129) (lf 103365904662576) (lf 6510338129) (lf 6510338129)) (lf 141304358772929)) (node (node (lf 125906229436549) (lf 95668786282536) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738221944865) (lf 8781442890692871716878) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208337187768711561254) (lf 8781713137456840015942) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3326257)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 7121298999747529801888) (lf 8781587005880947834894) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1621361843598295080)) (node (node (lf 9961593105864873598982) (lf 3539325) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304812916909) (lf 78074452492296) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 114362497499206) (lf 14430134419) (lf 14430134419)) (lf 8389599349)) (node (node (lf 51129237069837) (lf 123157785346106) (lf 51129237069837) (lf 51129237069837)) (node (lf 134152768102564) (lf 78074720927756) (lf 134152768102564) (lf 134152768102564)) (node (lf 123709890977949) (lf 8191201133424225517600) (lf 123709890977949) (lf 123709890977949)) (lf 139104664527069)) (node (node (lf 10625756967207516225560) (lf 8264852999531353325596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899919622172) (lf 8191246158425383026700) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025113761) (lf 7674737350748855124028) (lf 123710025113761) (lf 123710025113761)) (lf 3260681))) (node (node (node (lf 90169349832837) (lf 3342673) (lf 90169349832837) (lf 90169349832837)) (node (lf 97318121808009) (lf 9297996781644673400884) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027382921) (lf 140747824168986) (lf 14027382921) (lf 14027382921)) (lf 16040960235)) (node (node (lf 10671562903) (lf 125354526933016) (lf 10671562903) (lf 10671562903)) (node (lf 61026184060943) (lf 6936669400828223897608) (lf 61026184060943) (lf 61026184060943)) (node (lf 122060220809414) (lf 129757271130206) (lf 122060220809414) (lf 122060220809414)) (lf 16443547829)) (node (node (lf 121508719763613) (lf 138552693194836) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825541145) (lf 127552744914956) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 8560226086891635212320) (lf 69825498701855) (lf 69825498701855)) (lf 141304358756543)) (node (node (lf 1008911880453079192) (lf 9297969746852769595420) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905971869) (lf 8781650055176219508748) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 129756331606096) (lf 15369789603) (lf 15369789603)) (lf 3195163))) (node (node (node (lf 13355835527) (lf 3408231) (lf 13355835527) (lf 13355835527)) (node (lf 3959808045) (lf 139650862661696) (lf 3959808045) (lf 3959808045)) (node (lf 14832771277) (lf 114360215797796) (lf 14832771277) (lf 14832771277)) (lf 139104127590573)) (node (node (lf 101165808427158) (lf 138548935098396) (lf 101165808427158) (lf 101165808427158)) (node (lf 1071961176731410574) (lf 96766150443016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794139) (lf 114359544709146) (lf 1794139) (lf 1794139)) (lf 8389615675)) (node (node (lf 88521357615247) (lf 2080894) (lf 88521357615247) (lf 88521357615247)) (node (lf 105016045559963) (lf 7305631306099873546252) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 114360215797796) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590881)) (node (node (lf 125905424130211) (lf 126454307012636) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575599) (lf 7305604285601620901902) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 140753461313646) (lf 134705812644005) (lf 134705812644005)) (lf 3375401))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (node (lf 7449731087) (lf 108864268189756) (lf 7449731087) (lf 7449731087)) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 116559775957036) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446912544936) (lf 7674737322161552801800) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 8781587012478017601562) (lf 16846119067) (lf 16846119067)) (lf 70926889492573)) (node (node (lf 8191210140627843104910) (lf 98966247473176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504349) (lf 96766418878476) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 122057602613296) (lf 53332689952801) (lf 53332689952801)) (lf 141303956119745)) (node (node (lf 8412526037914533249156) (lf 102265856147496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862469153) (lf 114358739402766) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777063) (lf 8560280156475442823248) (lf 131407277777063) (lf 131407277777063)) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 123156845821996) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933327044768) (lf 9445732842930482954254) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16712016103)) (node (node (lf 11678236815) (lf 3277185) (lf 11678236815) (lf 11678236815)) (node (lf 130303739076749) (lf 90169080578056) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 130855172161606) (lf 134155184283858) (lf 134155184283858)) (lf 8389566549)) (node (node (lf 51131384602653) (lf 138550948364346) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 8190993956846249820172) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 120957017227296) (lf 139103322218701) (lf 139103322218701)) (lf 9445872513900345131228)) (node (node (lf 123705863954589) (lf 8412471988117571960860) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187741) (lf 8117504218126684389388) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345474209) (lf 9445624781828193304636) (lf 141302345474209) (lf 141302345474209)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3195229) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 139650057355316) (lf 128104447385737) (lf 128104447385737)) (node (lf 13960265864) (lf 1310752) (lf 13960265864) (lf 13960265864)) (lf 16846282987)) (node (node (lf 14429642899) (lf 139648178307096) (lf 14429642899) (lf 14429642899)) (node (lf 61026049777679) (lf 8117261021547782684680) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272597) (lf 140753327095916) (lf 6510272597) (lf 6510272597)) (lf 8658034793)) (node (node (lf 990895282853224602) (lf 139652339056726) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416622745) (lf 6051225687487578062860) (lf 12416622745) (lf 12416622745)) (node (lf 69825364353055) (lf 8560280130087163756576) (lf 69825364353055) (lf 69825364353055)) (lf 1153061709118554334)) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 9298023808194401697948) (lf 87970459942926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1053968771944571042) (lf 127558113624156) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3490077))) (node (node (node (lf 9740061028098481635332) (lf 3228009) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130966965370924) (lf 9150593983432754987092) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14832738445) (lf 129753378816036) (lf 14832738445) (lf 14832738445)) (lf 1135037413930598572)) (node (node (lf 1269787) (lf 1294366) (lf 1269787) (lf 1269787)) (node (lf 26941189365801) (lf 103363220307976) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087635) (lf 129752707727386) (lf 6376087635) (lf 6376087635)) (lf 17114833147)) (node (node (lf 122606352326807) (lf 5829873772398985314328) (lf 122606352326807) (lf 122606352326807)) (node (lf 104466222637210) (lf 8707583855704349605900) (lf 104466222637210) (lf 104466222637210)) (node (lf 1144037465621479582) (lf 130852890460196) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 14167680482238421467232)) (node (node (lf 99517413531813) (lf 7822176178857304195102) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 7674566188674247294990) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 8781587036667273412678) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309867))) (node (node (node (lf 1206988891270258692) (lf 3391859) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 59926672416805) (lf 139654889193596) (lf 59926672416805) (lf 59926672416805)) (node (lf 22549241934) (lf 127555966140476) (lf 22549241934) (lf 22549241934)) (lf 139654017663150)) (node (node (lf 120407194820755) (lf 138550008840236) (lf 120407194820755) (lf 120407194820755)) (node (lf 105564995961000) (lf 8781541966586139164680) (lf 105564995961000) (lf 105564995961000)) (node (lf 53332555816989) (lf 8560289133987883630618) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672658419772)) (node (node (lf 18144022470681) (lf 7896161310237346398232) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 8117414146134136815628) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 8191345257408394657840) (lf 6510321697) (lf 6510321697)) (lf 1157564759124213952)) (node (node (lf 6912598055) (lf 8265096200508301541416) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 129751902421006) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071984270166999206) (lf 8560289163674697580624) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424567)))) (node (node (node (node (lf 89070240841860) (lf 3260747) (lf 89070240841860) (lf 89070240841860)) (node (lf 89464347826477860678582308) (lf 105564793733166) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468220762757849094) (lf 103364428267546) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 15638241449)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693858444) (lf 108860778528776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16376365269) (lf 129756331606096) (lf 16376365269) (lf 16376365269)) (lf 16980582645)) (node (node (lf 88521223397517) (lf 1572928) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 90169349013516) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 130852622024736) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9335178535360133824700)) (node (node (lf 106113677893785) (lf 6641602571436743295004) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021037) (lf 9445669791436188024844) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 122059079008326) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3162463) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160329) (lf 9150539925943575281722) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 122056528871456) (lf 745551) (lf 745551)) (lf 1639378441399517284)) (node (node (lf 7895918115861830975622) (lf 98966515908636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015240155279) (lf 87970057289736) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510272537) (lf 8560009910810986151962) (lf 6510272537) (lf 6510272537)) (lf 141303956185273)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 8191048000041778364428) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 96768029491236) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1148555359906676926)) (node (node (lf 124255955353763) (lf 9371909845535072895004) (lf 124255955353763) (lf 124255955353763)) (node (lf 4362592315) (lf 108861181181966) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918501) (lf 127558247841886) (lf 64328745918501) (lf 64328745918501)) (lf 3244321))) (node (node (node (lf 1188972293469052934) (lf 3244397) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 1441840) (lf 6376005711) (lf 6376005711)) (lf 1135037413527748780)) (node (node (lf 50031738740763) (lf 95668786282536) (lf 50031738740763) (lf 50031738740763)) (node (lf 11215908654132681343016) (lf 108860778528776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967087323) (lf 8117459189826991996954) (lf 14967087323) (lf 14967087323)) (lf 17114816747)) (node (node (lf 87421577519247) (lf 7084306412609045069848) (lf 87421577519247) (lf 87421577519247)) (node (lf 137451571470490) (lf 6936714439023520940044) (lf 137451571470490) (lf 137451571470490)) (node (lf 6510338141) (lf 8191345250811324891172) (lf 6510338141) (lf 6510338141)) (lf 141304359002337)) (node (node (lf 125905424130181) (lf 8265006123018195828766) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 96766553096206) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8781641079862801956934) (lf 1892455) (lf 1892455)) (lf 3211569))) (node (node (node (lf 112161729912964) (lf 3424633) (lf 112161729912964) (lf 112161729912964)) (node (lf 33538124849165) (lf 6936606350433440595976) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206733) (lf 1622086) (lf 15101206733) (lf 15101206733)) (lf 2056437)) (node (node (lf 981886983952629915) (lf 1425454) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1387172460931514421) (lf 8707800026287440527368) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 68725987057693) (lf 8707601881097975398432) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180221)) (node (node (lf 53328528793625) (lf 117657945423896) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221912093) (lf 120955675049996) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838161) (lf 8781650074967428808752) (lf 8657838161) (lf 8657838161)) (lf 3195139)) (node (node (lf 15503532199) (lf 126455112319016) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 8117459183229922230286) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 8781713142954398154832) (lf 1908841) (lf 1908841)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 15503515783) (lf 9297969755648862617644) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 8117504219226196017166) (lf 141300197695665) (lf 141300197695665)) (lf 1621361843598311524)) (node (node (lf 1216014782356905990) (lf 3391869) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318390243469) (lf 78074452492296) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1933420) (lf 14698586323) (lf 14698586323)) (lf 1859795)) (node (node (lf 33537319477275) (lf 138550545711156) (lf 33537319477275) (lf 33537319477275)) (node (lf 103366442524836) (lf 78074720927756) (lf 103366442524836) (lf 103366442524836)) (node (lf 12839492374438441811996) (lf 103364830920736) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653533)) (node (node (lf 10625612834976808796184) (lf 7084261378811794538524) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 140746884644876) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 129754989428796) (lf 141302345490653) (lf 141302345490653)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 139649654702126) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503777927) (lf 122056126218266) (lf 15503777927) (lf 15503777927)) (lf 893035)) (node (node (lf 2080563219) (lf 116558433779736) (lf 2080563219) (lf 2080563219)) (node (lf 4228259887) (lf 129751499767816) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 129757136912476) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845)) (node (node (lf 121508719730843) (lf 123159530176596) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 114358605185036) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 8707755003485306273824) (lf 1826911) (lf 1826911)) (lf 141304358985967)) (node (node (lf 1008894837821505688) (lf 6862999529118679597084) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472877) (lf 9445723834631716569100) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 120960238452816) (lf 7181492323) (lf 7181492323)) (lf 3326223))) (node (node (node (lf 13355786375) (lf 3342687) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 9298167925027583557696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925325) (lf 103365099356196) (lf 1925325) (lf 1925325)) (lf 139104127639781)) (node (node (lf 101715631349897) (lf 123155772080156) (lf 101715631349897) (lf 101715631349897)) (node (lf 855780697969049742) (lf 90169080578056) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967193) (lf 103364428267546) (lf 8120967193) (lf 8120967193)) (lf 140754200363192)) (node (node (lf 86441664369572614550798358) (lf 1884262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 6493974566855176880140) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 7305757420083579682852) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808609)) (node (node (lf 88255274378863047984037892) (lf 8486529180390187106332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 130851414065166) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 140753058660456) (lf 130307497681061) (lf 130307497681061)) (lf 3227941))) (node (node (node (lf 10268778629) (lf 3211631) (lf 10268778629) (lf 10268778629)) (node (lf 3020201997) (lf 126459138850916) (lf 3020201997) (lf 3020201997)) (node (lf 5302181903) (lf 130853695766576) (lf 5302181903) (lf 5302181903)) (lf 13503584176538449985582)) (node (node (lf 10404369013426501148690) (lf 139649252048936) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106114751783085) (lf 129751499767816) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846151899) (lf 8191291202118238208026) (lf 16846151899) (lf 16846151899)) (lf 9372081034554964132026)) (node (node (lf 7010483411371519295630) (lf 8264916047727113371672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026781) (lf 8191093036038052151308) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838175) (lf 108863462883376) (lf 8657838175) (lf 8657838175)) (lf 141304224751841)) (node (node (lf 6641602578041397330052) (lf 8264952085320225423400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567473) (lf 103363622961166) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777123) (lf 9445795924111591833670) (lf 131407277777123) (lf 131407277777123)) (lf 3375413)))) (node (node (node (node (lf 1161947396767268868) (lf 3227975) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 26940786663433) (lf 9298023798844391161900) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 9445669792535699652622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136904835916005)) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 8190993954647226564616) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 120959567364166) (lf 14698569875) (lf 14698569875)) (lf 8121131109)) (node (node (lf 51131384569883) (lf 125356808634426) (lf 51131384569883) (lf 51131384569883)) (node (lf 134153036538020) (lf 7305550241306580729868) (lf 134153036538020) (lf 134153036538020)) (node (lf 139103053766869) (lf 8560136014899087638560) (lf 139103053766869) (lf 139103053766869)) (lf 139104664527037)) (node (node (lf 10625756967207516209176) (lf 9150296715071022415900) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899516968988) (lf 8707754992490189996044) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490593) (lf 8117459208518689669180) (lf 141302345490593) (lf 141302345490593)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3227993) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 8265006135112823734324) (lf 128104984289445) (lf 128104984289445)) (node (lf 15637995657) (lf 90170691190816) (lf 15637995657) (lf 15637995657)) (lf 15906726115)) (node (node (lf 10268893319) (lf 1245208) (lf 10268893319) (lf 10268893319)) (node (lf 3154436111) (lf 84671522357256) (lf 3154436111) (lf 3154436111)) (node (lf 122060220809366) (lf 140752387571806) (lf 122060220809366) (lf 122060220809366)) (lf 16443416757)) (node (node (lf 121508719730829) (lf 123159664394326) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639529) (lf 129751768203276) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 8707800039481580060704) (lf 69825364451415) (lf 69825364451415)) (lf 140204578824415)) (node (node (lf 1008911880453062808) (lf 7084387479601361141788) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905906333) (lf 9445777877827245113356) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 130855843250256) (lf 15772475619) (lf 15772475619)) (lf 3277083))) (node (node (node (lf 13355901063) (lf 3457383) (lf 13355901063) (lf 13355901063)) (node (lf 7181033517) (lf 8265105231896812109908) (lf 7181033517) (lf 7181033517)) (node (lf 15906513101) (lf 120957285662756) (lf 15906513101) (lf 15906513101)) (lf 130307497500845)) (node (node (lf 101165338640520) (lf 139648446742556) (lf 101165338640520) (lf 101165338640520)) (node (lf 8781505959783715618958) (lf 8117360100739585015816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376104027) (lf 120956614574106) (lf 6376104027) (lf 6376104027)) (lf 8523833435)) (node (node (lf 105014166282395) (lf 138555109113976) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001528627387) (lf 8117288045344570212364) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699579551) (lf 120957285662756) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 99517413499043) (lf 9150620974244193681436) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 7674539167076483022862) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 8117504250012521594950) (lf 134706081079461) (lf 134706081079461)) (lf 3162411))) (node (node (node (lf 147336437276676) (lf 3309935) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315234829) (lf 139653412798566) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 114361826410556) (lf 1712209) (lf 1712209)) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 123156845821996) (lf 102814874558611) (lf 102814874558611)) (node (lf 864788446912544936) (lf 8117459179931387346952) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9224371956933029675162) (lf 9445669799132769419290) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889492541)) (node (node (lf 8191210140627843072142) (lf 102264782405656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 8117360102938608271372) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 127555160834096) (lf 70925010329633) (lf 70925010329633)) (lf 1157564759124410592)) (node (node (lf 8412526040113556504708) (lf 8265006128515753967656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 120955809267726) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 8707854109065387671632) (lf 131407143526599) (lf 131407143526599)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 9150593961442522431532) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602263833815416992) (lf 87971265249306) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15638257833)) (node (node (lf 95668115988614) (lf 3309953) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812884109) (lf 96766150443016) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765695186) (lf 140750776959046) (lf 14765695186) (lf 14765695186)) (lf 8389566517)) (node (node (lf 51131384569869) (lf 116561118134336) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 8781289767206029213708) (lf 1515671) (lf 1515671)) (node (lf 123709890863261) (lf 122056528871456) (lf 123709890863261) (lf 123709890863261)) (lf 9445872513900345131196)) (node (node (lf 106113677910169) (lf 8486258964412544385052) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472891) (lf 8191291194421656813580) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345375905) (lf 8560280145480326545468) (lf 141302345375905) (lf 141302345375905)) (lf 3260685))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222793) (lf 8265006138411358617658) (lf 101716705222793) (lf 101716705222793)) (node (lf 127557309087880) (lf 108862389141536) (lf 127557309087880) (lf 127557309087880)) (lf 1126030764565946594)) (node (node (lf 10671546503) (lf 92369446043676) (lf 10671546503) (lf 10671546503)) (node (lf 91277957943850287122137102) (lf 8191047997842755108872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885333) (lf 140753461313646) (lf 8120885333) (lf 8120885333)) (lf 13872528070710125199416)) (node (node (lf 8117414157133615939724) (lf 125359358771296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622837) (lf 84671790792716) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 8781641058972081029152) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153061709118554302)) (node (node (lf 11208532131) (lf 9298023790048298139676) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 90169483231246) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 129757136912476) (lf 1876069) (lf 1876069)) (lf 3440927))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1342130966965354530) (lf 125358553464916) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15906480269) (lf 130852890460196) (lf 15906480269) (lf 15906480269)) (lf 1067481769849749676)) (node (node (lf 32437673631771) (lf 136350046027806) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622125) (lf 7305757404690416893960) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255168603) (lf 130852219371546) (lf 8255168603) (lf 8255168603)) (lf 16980599019)) (node (node (lf 105014166282383) (lf 7084252369413516525592) (lf 105014166282383) (lf 105014166282383)) (node (lf 137451705696443) (lf 8781370831999322030092) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144037465621446814) (lf 140748495257636) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 14167680482238421270592)) (node (node (lf 95119098552453) (lf 8264898036627138740254) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325179) (lf 6936714440123032567822) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 9445669823322025230406) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326251))) (node (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350157) (lf 5239505895649074839560) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 129754989428796) (lf 184724396580942) (lf 184724396580942)) (lf 139654017630382)) (node (node (lf 120409073901723) (lf 139649520484396) (lf 120409073901723) (lf 120409073901723)) (node (lf 105564995944616) (lf 9445624753240890982408) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725718605853) (lf 9445777885523826507802) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658288700)) (node (node (lf 35736342749213) (lf 8265096191712208519192) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977645) (lf 8560136003903971360780) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313297) (lf 8560280138883256778800) (lf 70925010313297) (lf 70925010313297)) (lf 1157564758855778496)) (node (node (lf 11342766243) (lf 8265105207707556298792) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 130851414065166) (lf 141300197744801) (lf 141300197744801)) (node (lf 1044962122311188646) (lf 8707863116264642429008) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3522871)))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 9298023799943902789678) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468229558850871302) (lf 1261594) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16712016041)) (node (node (lf 14161240211) (lf 94568200896536) (lf 14161240211) (lf 14161240211)) (node (lf 1062952877965025420) (lf 114358336749576) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 130855843250256) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 103914654638235) (lf 136352327729216) (lf 103914654638235) (lf 103914654638235)) (node (lf 104465954029718) (lf 96766418878476) (lf 104465954029718) (lf 104465954029718)) (node (lf 9298167940976811344028) (lf 140748226822176) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872510601273245884)) (node (node (lf 123705863938201) (lf 6862963500321660567580) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138605) (lf 8191345237617185357836) (lf 106115557138605) (lf 106115557138605)) (node (lf 9445746397716005126304) (lf 127556637229126) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211535))) (node (node (node (lf 4764917767) (lf 3211615) (lf 4764917767) (lf 4764917767)) (node (lf 6789194545579406164104) (lf 123157785346106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876623) (lf 127554087092256) (lf 876623) (lf 876623)) (lf 1639370194860933164)) (node (node (lf 1253401) (lf 102265050841116) (lf 1253401) (lf 1253401)) (node (lf 131404458762415) (lf 7305631303900850290696) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885273) (lf 6936714446720102334490) (lf 8120885273) (lf 8120885273)) (lf 140754200461544)) (node (node (lf 18144022454287) (lf 138553498501216) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 8559982881516640485388) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 7305703376888051138596) (lf 123710025195735) (lf 123710025195735)) (lf 2105473)) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 114358739402766) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280612) (lf 129757271130206) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277089))) (node (node (node (lf 1188972293469052932) (lf 3260781) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4094042157) (lf 136354475212896) (lf 4094042157) (lf 4094042157)) (node (lf 7449747535) (lf 114361021104176) (lf 7449747535) (lf 7449747535)) (lf 1957999)) (node (node (lf 10404224882845128286226) (lf 123156577386536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1369121227842879528) (lf 114358336749576) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832853203) (lf 8191246166121964421146) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 105014032031887) (lf 7822176175558769311768) (lf 105014032031887) (lf 105014032031887)) (node (lf 137451705688218) (lf 90169349013516) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332690051153) (lf 8707854084876131860516) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002305)) (node (node (lf 99517413499013) (lf 9150539910550412492830) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 7674638246268285353998) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 9445723866517553774662) (lf 61029942616135) (lf 61029942616135)) (lf 3244337))) (node (node (node (lf 112161730035853) (lf 3449251) (lf 112161730035853) (lf 112161730035853)) (node (lf 59927477723173) (lf 76974940848136) (lf 59927477723173) (lf 59927477723173)) (node (lf 15034097868) (lf 1704016) (lf 15034097868) (lf 15034097868)) (lf 2007267)) (node (node (lf 981886983818403986) (lf 102266661453876) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1387172460663054372) (lf 9445669789237164769288) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 68725718556701) (lf 96767761055776) (lf 68725718556701) (lf 68725718556701)) (lf 139105067049149)) (node (node (lf 53330676293663) (lf 9150548914451132366872) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311917) (lf 122055186694156) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510223393) (lf 108864268189756) (lf 6510223393) (lf 6510223393)) (lf 3318163)) (node (node (lf 11745419427) (lf 136350717116456) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 8191246159524894654478) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755045) (lf 9445795929609149972560) (lf 66527500755045) (lf 66527500755045)) (lf 3178813))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 7084387488397454164012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695649) (lf 8191291195521168441358) (lf 141300197695649) (lf 141300197695649)) (lf 1621353597059760168)) (node (node (lf 1216014783430647814) (lf 3416479) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 130304007577765) (lf 6493893499862860808200) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 1949806) (lf 14295916691) (lf 14295916691)) (lf 137455329886418)) (node (node (lf 51129505521691) (lf 105565599039546) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098981675520925860) (lf 6051171644292049518604) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 123709890978005) (lf 7305757417884556427296) (lf 123709890978005) (lf 123709890978005)) (lf 141304224653501)) (node (node (lf 10625756950164884652056) (lf 7822131141761518780444) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 7674737324360576057356) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 130854501072956) (lf 123710025212065) (lf 123710025212065)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3260753) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 7084387492795500675124) (lf 128104447402121) (lf 128104447402121)) (node (lf 126458200121478) (lf 129752707727386) (lf 126458200121478) (lf 126458200121478)) (lf 909419)) (node (node (lf 5838725143) (lf 117657945423896) (lf 5838725143) (lf 5838725143)) (node (lf 3288719375) (lf 130851011411976) (lf 3288719375) (lf 3288719375)) (node (lf 118211661586583) (lf 130856648556636) (lf 118211661586583) (lf 118211661586583)) (lf 16980549813)) (node (node (lf 103914654638221) (lf 1736788) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 120955675049996) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 8781541979780278698016) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 8265006124671624773784) (lf 7084360458003596869660) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472861) (lf 8560289126291302236172) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 122059750096976) (lf 15504023779) (lf 15504023779)) (lf 3391763))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 136352327729216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925339) (lf 1343524) (lf 1925339) (lf 1925339)) (lf 139104127639725)) (node (node (lf 828750302635278472) (lf 1277980) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1071961176731410598) (lf 8117306057544056471560) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549291054145634328) (lf 8560136011600552755226) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8523849851)) (node (node (lf 86441664369572614550765582) (lf 2031736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094124059) (lf 6936696424625011425292) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862815) (lf 8707709969688055742500) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808577)) (node (node (lf 88255274414894044227608580) (lf 125354795368476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 140747018862606) (lf 4228243487) (lf 4228243487)) (node (lf 134706081112293) (lf 130857722298476) (lf 134706081112293) (lf 134706081112293)) (lf 3309861))) (node (node (node (lf 11342651529) (lf 3244399) (lf 11342651529) (lf 11342651529)) (node (lf 7315234853) (lf 136354743648356) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 140749300564016) (lf 7449862223) (lf 7449862223)) (lf 13503584176538181550126)) (node (node (lf 87421711769747) (lf 102266124582956) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751783081) (lf 130851011411976) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 8560226083593100328986) (lf 14967070875) (lf 14967070875)) (lf 2072701)) (node (node (lf 8191075032088930599054) (lf 94568200896536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 8781388846397831544844) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338081) (lf 114361021104176) (lf 6510338081) (lf 6510338081)) (lf 141304224751809)) (node (node (lf 8412526040113757855906) (lf 98967321215016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567457) (lf 7305757407988951777294) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608643271) (lf 9445804931310846591046) (lf 128108608643271) (lf 128108608643271)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 8265096202707324796972) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545760) (lf 8191345238716696985614) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15638257893)) (node (node (lf 10604372102) (lf 3441023) (lf 10604372102) (lf 10604372102)) (node (lf 103915460010125) (lf 8559928836122088685576) (lf 103915460010125) (lf 103915460010125)) (node (lf 981902380739747986) (lf 122059079008326) (lf 981902380739747986) (lf 981902380739747986)) (lf 8121131061)) (node (node (lf 33537319477261) (lf 1523770) (lf 33537319477261) (lf 33537319477261)) (node (lf 1396149973103722518) (lf 7674485122781442850828) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103322218709) (lf 108862389141536) (lf 139103322218709) (lf 139103322218709)) (lf 139104664395965)) (node (node (lf 88521357631641) (lf 9371657643955939688476) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187765) (lf 8781541968785162420236) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474257) (lf 8191246184813662093372) (lf 141302345474257) (lf 141302345474257)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 9298023803242437673012) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638077577) (lf 96767761055776) (lf 15638077577) (lf 15638077577)) (lf 16846266603)) (node (node (lf 14429659287) (lf 136349643374616) (lf 14429659287) (lf 14429659287)) (node (lf 4228243471) (lf 7305604282303086018568) (lf 4228243471) (lf 4228243471)) (node (lf 118211594469526) (lf 140753058660456) (lf 118211594469526) (lf 118211594469526)) (lf 9298276040562678857908)) (node (node (lf 846764701413228684) (lf 1753174) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526453) (lf 130851279847436) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 8781587015776552484896) (lf 69825364451359) (lf 69825364451359)) (lf 140204578824383)) (node (node (lf 1335331) (lf 9297996768450533867548) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 9445804899425009385484) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 140751448047696) (lf 15504007331) (lf 15504007331)) (lf 3293467))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (node (lf 1342104577880981538) (lf 9150548947436481200212) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14027432077) (lf 122056797306916) (lf 14027432077) (lf 14027432077)) (lf 139104127393965)) (node (node (lf 828750302635278472) (lf 117658348077086) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1071961176664227982) (lf 8191147077034557440008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869907) (lf 122056126218266) (lf 6241869907) (lf 6241869907)) (lf 8523833403)) (node (node (lf 122606352326811) (lf 139654620758136) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001394393243) (lf 8191075021639542636556) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465621479638) (lf 122056797306916) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889394241)) (node (node (lf 125905692565667) (lf 136349911810076) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114341567) (lf 87970459942926) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 8191291226307494019142) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3195179))) (node (node (node (lf 147337511018500) (lf 3342703) (lf 147337511018500) (lf 147337511018500)) (node (lf 33538393350181) (lf 138555109113976) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580942) (lf 120958896275516) (lf 184724396580942) (lf 184724396580942)) (lf 139654017663206)) (node (node (lf 120407060603027) (lf 1409068) (lf 120407060603027) (lf 120407060603027)) (node (lf 97318457409704) (lf 8191246156226359771144) (lf 97318457409704) (lf 97318457409704)) (node (lf 1810525) (lf 8191345245313766752282) (lf 1810525) (lf 1810525)) (lf 70926889361469)) (node (node (lf 8191210140077751713934) (lf 8265006119719660945432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064438813) (lf 103363488743436) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 129754184122416) (lf 6510321745) (lf 6510321745)) (lf 1157564759124410560)) (node (node (lf 8412526040113757855876) (lf 105564391079976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 122055320911886) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 8781641085360360095824) (lf 131407143297191) (lf 131407143297191)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 139649520484396) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 90170288537626) (lf 1630279) (lf 1630279)) (lf 16712016101)) (node (node (lf 1234031379621265427) (lf 85772107743256) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 846773498580074636) (lf 103363220307976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16376307922) (lf 120960238452816) (lf 16376307922) (lf 16376307922)) (lf 7852564533)) (node (node (lf 10478164998020239958042) (lf 117660629778496) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564839) (lf 84671790792716) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 127554087092256) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345000124)) (node (node (lf 123705863954585) (lf 92369446043676) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021045) (lf 8707800028486463782924) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564942032) (lf 114362497499206) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3293533) (lf 1543626759) (lf 1543626759)) (node (lf 128105521225897) (lf 105565599039546) (lf 128105521225897) (lf 128105521225897)) (node (lf 15570878600) (lf 114359947362336) (lf 15570878600) (lf 15570878600)) (lf 1941613)) (node (node (lf 14429708439) (lf 94568469331996) (lf 14429708439) (lf 14429708439)) (node (lf 97318524477583) (lf 8559982879317617229832) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167513) (lf 87971265249306) (lf 5839167513) (lf 5839167513)) (lf 141303956283625)) (node (node (lf 990895282651873420) (lf 126458870415456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526441) (lf 7305604284502109274124) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 9445723845626832846880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153061709118423230)) (node (node (lf 15235063971) (lf 8265096193911231774748) (lf 15235063971) (lf 15235063971)) (node (lf 9298010295745849426076) (lf 96766553096206) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520101) (lf 130856648556636) (lf 59930162520101) (lf 59930162520101)) (lf 3178785))) (node (node (node (lf 1188972292462395396) (lf 3178861) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1342130966965370914) (lf 123159664394326) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1062970472298815628) (lf 140748495257636) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1135037413930401964)) (node (node (lf 50029859676187) (lf 139648580960286) (lf 50029859676187) (lf 50029859676187)) (node (lf 35737416622121) (lf 8117414143935113560072) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 140747824168986) (lf 6376087579) (lf 6376087579)) (lf 16980599003)) (node (node (lf 122606352326799) (lf 8264843990133075312664) (lf 122606352326799) (lf 122606352326799)) (node (lf 1126004373065261210) (lf 9445453618654073847820) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1144036915530088606) (lf 8707755005684329529380) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 14167680481138641207360)) (node (node (lf 125905692598437) (lf 92369580261406) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 90169483231246) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 8191345269503022563398) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440943))) (node (node (node (lf 94568470126724) (lf 3252619) (lf 94568470126724) (lf 94568470126724)) (node (lf 59927477755949) (lf 76974940848136) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 130854501072956) (lf 184724396580942) (lf 184724396580942)) (lf 1144045712696983726)) (node (node (lf 837756402579759250) (lf 102266258800686) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 8117504215927661133832) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 6936714450018637217824) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768237)) (node (node (lf 53328528793629) (lf 9150539907251877609496) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221977629) (lf 108861046964236) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555735073) (lf 8707854091473201627184) (lf 53332555735073) (lf 53332555735073)) (lf 1157563659344150720)) (node (node (lf 11745435815) (lf 123156577386536) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 140747018862606) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071984270166769830) (lf 8781650092559614853200) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 9371810776238875213870) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468229559387742214) (lf 108861986488346) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1117020816129425576)) (node (node (lf 115459056910483) (lf 95667712540696) (lf 115459056910483) (lf 115459056910483)) (node (lf 1062952877763625100) (lf 120955406614536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839151175) (lf 140751448047696) (lf 5839151175) (lf 5839151175)) (lf 16712114389)) (node (node (lf 121506840682651) (lf 138551351017536) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543157) (lf 103363488743436) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 7674737335355692335136) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2089087)) (node (node (lf 123708011454621) (lf 7084324429206577840156) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138589) (lf 8560280119092047478796) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564843680) (lf 129755660517446) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244303))) (node (node (node (lf 9597689991) (lf 3244383) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 9298167921729048674362) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876635) (lf 129753110380576) (lf 876635) (lf 876635)) (lf 1639378441399517228)) (node (node (lf 18143619768329) (lf 105563585773596) (lf 18143619768329) (lf 18143619768329)) (node (lf 131403519221903) (lf 8117288043145546956808) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967253) (lf 90170288537626) (lf 8120967253) (lf 8120967253)) (lf 1153058410180968632)) (node (node (lf 52229017165851) (lf 139653010145376) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 8707556834106585333772) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 8117360116132747804708) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841401)) (node (node (lf 55528894308389) (lf 9150593952646429409308) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 120955809267726) (lf 8523358271) (lf 8523358271)) (node (lf 13134604255219359170596) (lf 130856782774366) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3293473))) (node (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288702989) (lf 138553498501216) (lf 3288702989) (lf 3288702989)) (node (lf 5436465167) (lf 120958090969136) (lf 5436465167) (lf 5436465167)) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 1376296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1369129474381430828) (lf 120955406614536) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846135515) (lf 8707755000186771390490) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 122606218076303) (lf 7895963151853741735960) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 7305649320498383061004) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 8781641061171104284708) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969569)) (node (node (lf 125906229502117) (lf 8412724190796216795166) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260913) (lf 8117360104038119899150) (lf 35738356260913) (lf 35738356260913)) (node (lf 57731273252903) (lf 8707863110767084290118) (lf 57731273252903) (lf 57731273252903)) (lf 3260721))) (node (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926403915789) (lf 7305541231908302716936) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 1802332) (lf 6107619411) (lf 6107619411)) (lf 2007251)) (node (node (lf 981886983952621714) (lf 105565196386356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 8560280116893024223240) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839366271999406669852) (lf 7674638256163890004000) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719085)) (node (node (lf 35736342732825) (lf 123155503644696) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311901) (lf 127552744914956) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838113) (lf 120958896275516) (lf 8657838113) (lf 8657838113)) (lf 3416479)) (node (node (lf 15503515811) (lf 139649252048936) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 8707754993589701623822) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731273498665) (lf 8781650099156684619868) (lf 57731273498665) (lf 57731273498665)) (lf 3195197))))))
set_option maxRecDepth 524288 in
private def p35938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cfe35c86869e230bdc0f54f09828e11642bd8da29cdb007c02b4d819a4a3c945a547ad82ae057c65c4147828e360422c845d08be15642218be91b421c9c2a981570afa343a22bc86b0f59051e6c08f1108ae3c2422e845f08761564221814717ea2fcc5f287270afa0a042a98bcf0276053c5e481091e79051e0258f3f011d029607080e3014a39b40a34f3f9e223c246c08457087604ec0ab815f0afa346465b8d0502120a0479ec0710f1e3cee43f8f398f523cde1a380e09e23360422e845f0ab2110c788845316162e0c393855302ae3c5e2be8b489e23360422f855908863c4478b87270aa6055c79ac56f1e6715f46894f2d8e4e154a22bcd811e12117422f855908da01ac7968bf50afa115c22187270a9e1c245e7840102561dc4763851c9e5b15646c08f0908da110c79687270aa6153c0ab816102c615f4797804b00d615642228d1708ae1c24211867708720a8415f82c119fa0c741fd8771067e0d04034802719f23cc61088e649e5f11142f4866e9e5b012c6c0845d0afa346c795c157011d3ca678c806e9e4f0a0c1754f258de20a0408a8f238c7e3c8670f80709e3f18fc78ecefd106d3c6e1fa840706393c6670f863e9e2b210c42f863e9e1b15bc2be8d309cc7007c10c8e629b03116422d845f17de366c025808f08b611646cd845f17de012c048845b1e1a114c22e8dbf08be2fbc78485591b0215f468a4d81857e0b041eb814b1e02101c6c08709025606b41a087769b03333c6de8b7d1ad609e414e8d8106a60d1c4734f099e123c5278bc56f17d93c56228856f1e1715ec6dc4f0988a2116c7848f0a9e27210c3f04f0988a2116422f8559088a110c7848f110e4e154c337842317d236640ab85771a1d3c4622e856f1b6d3c3e393876c9e1b116c785c56f1b613c26228845d08be156422185510a9e1c9c6db8bf50aee055c68d4f0782ae1542782cf051e0e158c2b78e009e0f3c146f8855b1bf13c162b2857b0ae237a2781c45500fd3c060a8815506393bfe2bb84789dfb210c42f4efb888e154277cc0b309591fbe1ea87ee9def0ccc1844ef58362386a779c0551de31e6c43f87849ddf161c28f4eed805e3bae037879111021e1c02a481f903e1102774c06f1dcf11c4772c799100a20aa771c3cf08193b863c980571dbf21dc3c44edd858a080c3374edb9102216276cc3411c793b5e05580ca9dab03541a44165862a0c440b24ed3867e1afa768c4d70286037a767c31908253b360cf84109d97202442b4ec987b20b12763c69f1d013b16711878e9d8718744c04ec1816e3afe24184ae9d7b203443b879e911b20ec43f88208fd321f43f447f7911a1fda75dc1f7058a0c4411f4eb987ae0b1275bc10b18390b9e1e582e68fcf30cc590810318391dfe3bf87e705f53ad62e086869d670cfc74942e783ee0b9c1624eb18c321afa757c3cd08253ab60fb82ce9c6b1a0c38b47cb87b219c210dc21b061e38d43e54e6d861e39b43da47ed822a31ca3c0c7810fd93aae36987329d5304fc5d84ea787420cbc752c6a706113a8e0a18c1490f721f443d4ea18d461c5a74fc32f061105ae0848c3082cf059c18c816a9d3b061c74dc79111021ee274ccc1b021631ba438c6a70e2d2136438884c9d2f1a8419a86be9d2b169c2fa47ef8dbe1cda3c1c7830fde0c3a749c69b0d7d3a460888c149d1f1aac1854e8d8da61c4c14587169d173a2458c8107164d3a26085810318713a1e36f86869c2b1b7c70a42cb84da189431f42c985920c5c1654969815203324b1c969097e258a742c0af01993a0e0da82069d03120c24b471d89c203e238cc71d0cf61c6273fc6d906b539f605785d9890612b22e9c69d12ed10560ff85af0be503462e9867d0bb1032606883150191104620a8311082139ee34f86c29cf30c4418b824294e3291c537874314e139de35485ce9ceb0f3c39b4e73867a091242ac0291c39101620283f306391df63be88549ce30a4c22a802900f539be18b840c8faf0cec36242b5856a0c3c3eb8e6d90fa1fca4c0c33f0d89214619b833d0355126e30588591102214224ac4950cfe126a249c67b0d06124a4bec28500f5091e05881fa84830904189824692ef0cfc361497392e625dc4be84b3130125e61a086c492eb0d043614973897225e425a8974897312e425f89729cd7169c2f94e698d3a1af2733c0b70a9a0f6c25686830e6d399601182711cc701bc16e8e618f2222043ed4e5f90fe1f3272ec7951cb721ac41a4e598042085402b4e578efa1f4a72ac44d1ca718ac22447c790861f1a728c4e30d0d393e31586549c9b22043e74e4b8076392615580869c8f021c710ce210f9d391627384489c37008c70d806e9c87083c720c03500ad38fe31382a904a138f634d86c09c770ce4209480990fe202271cc6250c7938de18787e51c6b22343f74e3387960b3a718c7cd10fe1e3a717c03b010d385e1ed86d31c2d38b60438e2b887a0942714c78f1c4f21fc3cd4e2581860c72711c87f0f513886440879c9c3f217c42187969c3b113c03d4e1b838a1e4c3e2c8770f8938662dc863c9c2f151c3ad873683f707ec18e4e1587aa0d721abc3d50dbe0d5a709c1cb03b6006a708c3390336032a707c2030bf129ae53585ff13f938360fd85f29c1702bc2564e09846e089418e4e07809a109a702c5a30bc107560e481d50035) (ReplayFast.packedGroup 6 0x3d4651b8ad51f622abc21e843b1ea20f8c7bf813b1f5a113c7c68fb3110221643ff88330c7e0e2c66f8345166e14046ec812309c201e400880fc9f67113c3dc8b3703113e3656a8a371efe04ec7d8843d1f1a33727d6c3e31f6210f46e78dd10c7e216444087b90ace06227bfcf5107c628dc56a8fb1155e10f421d8f7f089e023c049800f054201e416f87db110221643e788331ea618fc7c38cdf024637642b085009eff3ec421e8fad1ba13d4651b8ad51f620b4468f8f55089e215c42e887f10d61ea43e688351ea204ec7bf8cb91f52104469483e5117e247c09187189f5310ec23e85590b1e14046904f7f88763cda7a8c44f0876023c049800f1f0e01e465c81231a42307e2808b378ab211f256ac43d166e36445b882791ed23d1431f8ad5000a215c01f887f01221f341508250966f3e847d38aaf146e10f479083e3166e04ec60f8f511ea618fc5c680710f2222043dc81890ab215846ec8f67889611f27a8c85f10861e5c0388b22983f10f46e88f23170d2cde7d3843d1ea222043ed82df05c20a8404a800f002e00fc59b82091f4e0b4442e885f10d6210c400879700e229fc1078f6516bd2cde31f8f66955f31ac5578b3702be307c0828c34966f2abc0808b37146e322c5f3c44f011e003c03c4aaf98d62cdc51b843d1f623dfc09d816302be3ea41f18be7155e337c31f885911021ee47ce4be786a62f9a7d4cf7f027610ec7aa8f3b0f593dfe51b8b371f623ea41f18f7e9f63096413782771f57355c42a8dd09eff28dc21e8fab1efe18fc6e88cdf089e139c0478093002a03fc22483d11f5f1b841aa4fad9efe18fa7d5c09305420b7c3ed88810ffe3e8a7bfcf7f10b13ea659b8a371a3e34947aa844f04ee2164049888105421f6c16f83e51a523e962c4847c966f2cdc6358fa19646043c61a4b37887a2cdc6c88b7104f23c8a59bc43d1f4e3c841f18b3702763e845c6863f10b222043dc87db030a0b7c15080c11e2a29fa7d0cfa71e420f8c21e80710f2e1e44421888110be1f843dc863f05be061415080c115e23c5601f8090966f3e9c79083e3087a3d447d288810fb60b7c1508095002a3c5459b8b8d09ce03fc31f834510ba0e2c43588009e2b3e9c7a888810fb60b7c1508095007e10f40388fa10f2e3c545784fa784ee09d45c64fa5887a3d4444087db1e420f8c16f82a1012a00fc7d28a7f1e462bc27d2c43d1f422e3431f885d10d620047d1c34707153e867b48f669e433d547908b4a979720143cc4a37946e117c5dd4af382762bca51bca3708b62f2c0ab8c8e979731ac5e58f9f88b6323a7cec0c103091ef643587bc955f10f466f8aaf0c7e00fc42c809111020a843ed82de9f370a847c382df1f331f3443f87d89f1b10ec79dcf3b10ad3db64408832979728dc7ba843d1796337631f8c9086b3337c16f82a10ce618cc1ac8be7868e243a5e5c15f10ba21ac4008c3507c62f2c0828c1e97970e2c1a38c1e95eb003c00b8f6495e715f40c44a3788be11747ba845b087a10ec7b68a3718022ffc5fe8c0317ce3ddc393863f17f62174435883515e62f442c6855309ce2f2c086856f0a012bce21d8f8c946f31ac22e8f751eda116c51b8f6119ba2bbc5798af51f27163439385530aaa138c0478047095d337651b8f7508b610f47c98f991bbe3d4c7b4885710b22e2c43f88810f9a1f6c04982a105be094c1b2834719ba046c4634f9388ba116c7ba8f6d1f261c644a44f9988ba28dc2c6808f008e324c39385531f2f15547cac4e3095d3e4e7c88f931f2a3ddc6ef8f6917153e566f28f6917213e4e6f18f69171d3e467ab8f8b801e023a51bc45b1f1628dc7a9885911023e064118de78afa11e251bcf8b1eea3db421e843b146e324431f885d10d620d46f38f8d1bb9379e21e8f75192218fc6f38f810e4e154c22383e310b222043ed8f8f85be0a843394f8d8aee3dba7c0cf75087a1564648863f1ef321644408f469bcf117421e843b1bc6376c31f85770226338642e8e5b0a0128de7c583e308ba3dd47b68f8105a210f422984db1ef2379c6f284110c7e216444087db10460b7c1508095002a11243198f8d0e620d5451b80ff068e33827bccf790e4e324a7c5c45d1eea3db422d8d291eaa348c693872710ae216443f88810f9a208c7c58f8d8aa6156423c4f8b88b6348c22e8d270e4e111c2738cb91f1319cc7c3c43d05423e161a382529f07136c2a94f819ef60f8c7a88f7f91021f6c7bec2df0542024a7bbc4db0e4e3dda7bdc45b08ba10f46948d231a4e36043938d211ef3136c7bbc5850aa53dd612e82611b213dce2c084789ee31a9438a4f6f822614027b6c43d192218fc42c88811ed7208c7b14f69803e3d127b3cd9105a22e347a888810fb60b7c17082a10412025400a800f002e00fc578801f041e01bc6ab87971086200c7b28101022a04246ec871d19bd3d961c682f7053a07927b1c57b08f13d467a88f61807e023a7afc10f00e13d763cc8f5b900a20ac23c4f5988a601e27a9c43d1bbe3d4c6c74f5788a604a403c4f55887a34946838f5384ee18fa7a8c79110b210f431f8af1171a3d3e00f806e9e9b11e47a5c2e11e933c4c4144f47904611e27a2c43d1e513d0e2f486709e1301b43c7879110fe22043d4878701be001c02b41478af63c240a3845b08be2fdc6e08f410afa34727a0c04b1e55)) (q (ReplayFast.packedGroup 6 0xb843ee805d90ee1e2402dc05d0002016a601c02d00ad300605e81aa97f30c64205435986b2020c5fc8c910b1e1bb464a4bff8f1221dc3ee4bf99ece0d625c5c7950f7a06325c3c5831ecd2bc60fb82c686b30d64645477188a62ffa299c7a910fe1eda1acc08308be117422d853317162bc41ac8bf90dce055c049808f0092011c5c386f11bc61dc46f24b8782ae376c6ee87719e360b0c2c687270ee206ac586c34106392bc66eb86f11bbd0d66041845f0a662e2c5fc845d1eea2bc409d816302be2c346928dd91bc637941f1857702261c9c57787bf10861f841ac4b0d8de2348466d81050afa2e1a578c08308be14cc5c58f610ffe34946ec8af107c615dc08980c1161a3bfa3ffc6f1191914ce29982d108a61ffc5ffc1291efe3d5a5e8c4db1ddd1ffe3ff8f9e970f2bbc7ad87c0961b0634575c82b155f20143e047ff8a66114c22e845f01061b9c26d87ff17fe30043768bd08fff117429980830dce10ec3ff813b02be058455786ed1a4a337c2c0810515de1ee444087ab1e6d2abe2298c93192a217e26d85850e4e146475f854e906718cc31886868fff136c29987ff024603e40088f588fff020c7ba87ff0dda0f9466f8f9b01251ffe575845d19251eb601680548a67020c21e8fa70a662e1c586845f08ba116c3d68b8b155e2fe4419885f02ae1c9c5fd8f61088e139c3ff801f00de1e5c42187d318063c947c48cde98073e2466d485f887a217a5fdc15715792fe637686ef1bb12c366e886f11b991eb60418533170e3e9c21d845f161a0f8c0878f5f0f2e1e3c3c8884310fe22043f087a90f720b7c1508b8b0f5a024c09d815f15de15dc79b8cda97172ffc3788bfa970f2e343788b88961b10f46c08d2095df0f8c0c44533810614cc5868c8b08be2eec22e8aef0dda3242577c15719262bae7bb8c9494173c6c18e86bb0eed14ce7d385330f5a2e1c68f8dcf1ebe043c1f184690f2e1e445fc884311021f843dc82df0542024401f8fb315d51eb67d3845f08b6348c5fe8b8b07c63d7c08787970f22210c44087e10f720b7c1508091012600fc09d8f9d15dd14ce7d38533170e347c7af810f07c61e5c3c8884311021f843dc82df05423ec468f8091012600fc09d8f9d15d514ce3d68fa705a2117c22e8fa118062ffc6928b8d1bc60f8c7af879111021ee450585330b0204ec0c44c0388be117426d87ad01061b9c3768a0b18022f466018b4b8b0a2bce7bb87270a323b042a74a0b9f4211747d380830dce30d450583e31ebe1e5c3c8884311021f843dc82df05422bcc0494a0b89b62e445c785851eee282c28f47ad9f4e020c22287ad08be11ac2348dd1170e347c6e98dcf0dda3d7c1f18b4b1ba91eb63d68b0d9f3e365a3d6cc8b1f423e9c168843b08ba1eb45ff8d25171a378c1f180710a661e3c09d815f10fe3ce466f47ad918e020c376845d088a3e9c3d68bd1161a300460183e300e22d2e393879710861f847c747ad81061bb422e84451f4e0b443d683e31696282c299cf77082214ca5a5cb8f00e22bb63cb88430fc20b7c15080931417057c09747ad88ba3dec5a58d270f5a01c43cb8a0b10861f4c7c34ad5946e374c2338dce946f117422d8de094171e6c6944533853a282a041cc6b146e020c12c826f04ee3eac7d340838a662eec2348c8f01062bb456a8cb9889e307e2c5847c95db28dc6454abd8b1a3cb253fc7310aa5217e6ef8f251bad20ce21e8b911bca3c946ee47ff887a29fc5788f2515d91e6e39386728107097404183e30a662eec21e82a719b91b6636c83548107020c080885f0a6628dc68f8bd11eaa113c42b885910fe22043cd87cd0fb632e455e87cf804a01e2041c25d10be3c842998083054e2ee2041c3e30a6628dc21e843b05be3e143ed87d9110221fc42c87cf0ffe20cc3cd863f07162ffc6e88cdf068a11a422782511ea600242738083027603ec0918c1f1bb13c8642f8533146e347c5e88f55089e216442e888110d61f6c41a8fa91a520f947904fb38ace03040c64fb1854e2fe266ec2df0fb6220442c8cdc997332e4790c2a705bd32e601784691a4611ac69383e51a521c9c2c484691a460a9c6c98083197204ec273855290bf3e847d385331e420f8c7d888810fb60b7c21e8fb30c7e217c421879700e20a9c5864fb3854e2ffa7d8c43d10b21e4431f80711719336608d8cd900f1341e6c98d070c7d3eb644087fe9f1b0ce42054f85868e364c1c587cd10fe1ff27a8c55f0a01364e21e8f849a0f397c42b453398d6341c51b82d11f5a14ca66cc44301f114ce51b8d071f6210f466e85331a0e28dc7d88d930276052c66c844f10b222043ed8f51089e1cf41f282df054202440078f5700f21c640c8891e9ea3364464a4cd9887a10ec6e88cd91e773cec31f4d93946e341c7d88533087a3e4404982a11916113c66e843b10b22174440886b0fb620d416f83e508fa15642ca85011bb936462ca847c9a0f341c6354d8b8896362a6c7c2a107ba0b7a6c5c59108f9341e7d38ad585a215b2557c43d1bc62e3c7928dda8adb0a744774533946e0b4421e8aaf15aa3d446c78d911a0e362c2278f750c7e216442e888110d61ee444888350a6604047c645339f66364c1f5856d0eaa14cc0c44fb3887611f42ac858f0a0236327a8cad5146e0b447a88fad8202322c2278f8d80f23dfe03e80290531) (q (ReplayFast.packedGroup 6 0xb0c041845904ba011c02483e50fc20d4c150843d0fba1f3431f47e1811e011c6fe858d0e4e3e5c5fd47cd87ca0f7442b885910fe22043e687db05ba08646c98ced19ce0c742c687270d761dd23eec367121d1ea6047800f002a336404982a11f2210f46fd8def19d609dc1f0c6f11a0d029605f808308c21164052813b02ae052c672825d172a042421d8f3c814b020c5e9846108b23d8405287a907c22a723d4cb25022a325a1f0cc9919363ddc64f825d0dda3da459243df900a1f8a052cf61010611645e9825d08c210f40528a8115f22bec1ef8f2515ed0f7e7b0843d1eee2bf43768f22814b02940418459017e097423083e107be37a45ca8df50de23da21efc083017e02941f0845917a6097416883df1bda2e5c038879710861f8440182df05c20a84104820f012a356400780170092011c7b286ef1bfa3c6c3ff43df810602fc05283e108b22f4c12e82d1087a1ea41ef47d3801e2bb23d4c45904ba10f421d86ed0de22e4c6f8807117f61e5c3c784e7108621fc6718d250fa61ea417e43e188b22f4c12e846107c22e546fa8f6900e21b9c37687971bf2210c2c987e105be0b841508219012a37cc02480471e361dcc3948a0a87c311645e98f771b56116412e82d1087a2e641efcf690c7e216442e888110d61f6c40082df05c20a84104820f012a2bd45b040a59ec2020c22c8bd3087a1f740528a8115ee3c9457d40a581062f4c22c87dd08c210f44d98083017e2f4c22c825d0fba0f7c1f083e507ba05c4232846108761ffc4398b971bfa007c5fd807109ce1e3c3c88ce910fe22041a387a90f0e02941068e4090e702fc04184591ed22e6c2c6872717f6139441ac7730e361a6c3ba47ff88b21b9c3ff86f10ffa37f23ffc4591be21ff62c687270ee51f76230845919320f9422c8f771b5d1f0624186868f7f03040c54789867201a234cc6bb06390f06670863e86b3116463640bf8106116405f8c6c864321cc33c40bf8106118422c8c9906b2020c2328459017e37b46048d2d02260f8c12e83210276057c67483c1083f0d1c21d87fc8783020c22c80bf08ca30241ac832102be33a409d8d2d07c637b408986e70dde37f41a3845908c637ec696846518120b4421d87fe864311642328c0904ba34b41f18ded02260b447b08afb0642139c1e084110e3237f4377891e878300d41f1845908c637ec39385530aae156424e80c1031a1efc3e08843100a1f8440982df083e0e2e15085db0ce90c8622c8ce9068e34b41f1845908ca30240c2809285fb038c0058254830b10f415082df0fb6393412940bf86b2020c23284590fba2ef43c4845902be02fc082811319c502fe3c4815f02760f8c13b8459087a10ec5e98b0f0c7e216442e888110d61ee43ed8801106a0e2c692850307c60e3434c838b08b20b7c170818505423c5405f8fa3156102fe19083c103e202fc1078e3705f91fc63f8830e961f0f8c168843b0dce1bb43788df119c634943ffc0e10f5221fc3db87ff0ab206223c4c3e304ee118c2328459087a10ec5e68789180a302c378863f10ba21ac4008835071614042ac8579181a1c9c2a984e7161d2f360898c968f130f8c13b843d1a4e139c6c0845908c63d8469384e71b1e0f8c13b843d0dda1bc45e68df115ee156439380350aae03043c4849d031a082410c87b90f8237ac440880510b2204c48d863d083e1dac2da85db0c3d363e1f18277087a37bc3788d818c7e216442e888110d61f6c40082df071634be15083451a53025400a80fe9a4f04cc4634bcd88b21bc43768df10dce2f32692c34719c5301e00b81e8979b0b443ff4aed802e07923eec7dd010526ce6f48b951e4a37d21acc35915da167c0418c070106119422c89b317792c3e1a38bcc9367020c1ac8aed0fba156422c89b31a4a057c5874d25820209dc1f184db0106116421e8c9f0dda18fc42c888111221d5438f8557161e1c7404e8099095d26ce041835915da0b4420887dd07c626cc22c8517193e1bb45244c378182228a576c08306b216145764af3854204ec04943598106119422c8359177a2bb45798c068ffb0e2c0708e230ff9301e22c8c9a95e710f413b87dd07c62e6431f885910ba220443587db10023df40af845915e52f4e231845919392e6622c86ed193d0d6604184591936020c232845906b22ef42308459193210f413b863f10ba21ac400846308b21f7464e8f7702be2bce58783e315e52c3e0828c2095e70e2c1a38c208fbb116461b43598106118c232846108b21b9c3ee845315e61f74373808306b22bb6230845919310d66229846308b20d6464e47dd8dce020c231846508c211643ee8aed15e7301c60584db15e52bb604187dd0dce09dc231846108b2326426d851f06b22e6469783e315da3d7a3eec6e704ee118c232846108b211146928c07161e302c5e98727021e01c43cb88430fc21f72692c6e708c211646d3846308b20b4469287ff17313496231845905a234943ffc7270ffd349613b843b1a5e0f8c0878f5f0f2e1e3c421887f0fc21ea416f82a1012604ec0af8f3719d5348e24a89269a430fac48d4d1f8182016a66fc13f19bb159c66dc0c1030d323e7b688228107020c635485f90b2220441147ff8ee61db419d840b02c60b0c2a984470ce51f763b98d8f0ce50d667bb816110bd020e04183590ffe32423c4c3e30182) (ReplayFast.packedGroup 6 0x1f2812c27100dd3fce3508ff29f13009c7c450238d420c2280bc4a1202d408619b823ea03f11a40a18088a03b055c7b0501b97263c047b050198b26147a80bc4630bba106280ac62f202718b434350118d560c32807c1e503d21734184500d883a402e15085db0ce140261328dfca00f128420d4dfd8c4e06c46fe4bcb9796207a802c25f1e9d400e5878687200318bc2244feb8c5617247f54fff8c4e1fca7fec7f310793fee34284ac9ff33a543384ff78c563d0a7ebc4691fad3fd60db85e70b653fce19a86c09fe300640f44fef866a0c227f6c41d1d7a36027f5cdcd1fbd3fa6138820f1fcf3d3c57c8e6c9c37002470d4fe5829602527f1c4e90d0d3f866c982bf172605540a88f011c12100c17945bd909620ec2de4fdf88a219447eec70b161e11227edc3d10db13f6631582870ca93f5e0a180849fab21f40344fd38dfe1a1a7e8c4511f9f1c1432848638f2e1e3c72b8e2710c53f3601181b100e638c471f4ce7850e339a7e5cfbb1f931e743c880709f8f1cec3b94fc58f1e01ca7e1c6710bb610727e0c7770eea3efe369873a9f7b0f5436f873a9d6b171c75a4fbb854e36027dcce2b1b1d3ede3ac87169f6b11ac7d9c2b11b1d3ec615082dc9f5738c41284fa9811e011c18e4f0988d63c227d3c6ad1ded339e013822b05de338c17a82b919ce38960628e24817712a405d4fa3979601b27d0c78f00d93e7e2e486549f3b14dc7cdc841101d3e4e40487849e5f1c9c7974f8f80520a1403b4f89846601a255ecabd0e4e3c1a7c3ce5704a13e16393854e9eff0c747bec0b1016a006a7bdce2701093dd622b87a101093d960a680fd1ebf0d5436c86830cf6125c2904f5b811638841284f59836209422ebc6850bad3d562238abc9ea7027c00d4f3d8dd618fa79dc3dd18013ce61538f370f3a021a79bc6250fe53cb63c28809083528de1538e47146d3c8e790825099c333840344f218faa207a784c02f1c913c1e223866e9df30a7c17a4eef8e761dba6e6c1b71b993b4620481a29d7f10240d54eb18642212a71bc683095d38be11c82f29bfb0ac41284dfb836a006a6fcc63f1beb10fc2804df38bde3a0a6f8c4e7157937b643686629bd713443bd4de98bba10726f2c41d0cc6378e43688109bbf009c6ef4de1805e01526efc22b00d1376600f806c9baf0afc0484dd59c120bca6e9c4a110ed3746017808499cf339c0344dcf84f23d3a6e6c5c30bca16ca6c9c2bf0125363e01780869b13012c04a4c0d8bd6081a602c06f15ab00040434a378c4a0a9c12948958dbe0f541aa489385563602443c1431da2221600380849103188c155866490ff161c7c1487d844608d418e48778076106a43ac04b011d21ae017878f1c4e021a431c08700120942429c01f1819212622c8c04908f1164239480784f23da225cc4c50971201656a8459146d1fee40387fa861f21f418747d5900a1f523e4c8050f911ec640287b08f4b20143d247f391021fca006c88100191f0e44087c28f67211c3d94321910e0c8204bc887012d210e44388849077221c424482f90862252416c86b1125207643b8852903721dc416480d90ee20323bdc87f0ef51de643f8778903321fc431481790fe20ea33cc8750cf1136641784d88883206c2204815903211023f9c81708811e9e40e84408ef72054220430f8fe60c3a04bc7a7012d00363bd800c8ef31de40064d8188ca38ba6acc48b1df1186619f8eb08ba718642e94d2d8cca14e4434c869108321ac4204b0f89be2c3a693c6b3128d349625084410836205c440880a9a0f0adc18e486d908621b2676c7210cc933ae26d85871e0d33a615f86708c8716e43214ce788063382672c7870f3a015404280bd02760692670c04119c1338e1f882bd05e53386021831c9937188c3324c0d9cda015410dc32b0435302e22981290f9d302625b8054980b007c602478d900a1e32602c06d0f331e64402882b08e52f4e225858f08f92f3621d8bb18de214025ccc0351cd92e5e060857303192e5601a87cc83df08c418e41e783de004c0f34b9380920b040484b6182b60c72587c4dd0d0d2b5656a846108c637da57ec8330cdd08ee11d831c8f5f395c3d747f5861e201c3fa47ab91021eaa57dc027046607ba42ec4e702be217257cc7870f2322043c84af783ae090257ac0c1156303244564a8187d631e2505cd7f0dd636224d9cbbf021a2ec2439c4db0a35140e260850290bb03e442cc015011d200e36e873690031bc431f47ff803e08640378e6105c11f8e00f8f088fc316d40f547dd8f2222043c387cd818201523d4c43d08760f0637883c087c3248448c874512390d662bc8500830b001412840bf889e11f2052c3e305bd020e04183590106119422c8bbd017e020c230845905a202941f0818502ae052c6728771021a37a21f0c0bf014a020c230845905a210f421d81850276055c0a58df519ca1dc412e8de90de23cea0c2c0bf014a020c231846108b210f47c88f61011e024c00a800f054233643d4825d07c21f740c28afb1a0e2ac21f0c43d1bea37a41f08ce4830b020c22c80bf014a118c3d487cd03091f763ee8ded0dde1f820c2c08308b2097405280bf011e003c00a8cd901260a847c8843d05be1f6c4408859030a1f7431f418584ba06141a38ce88fbb1bb43788f931be11f3605280bf011e003c00a8cd90126)))) (q (q (ReplayFast.packedGroup 6 0xa9c04351bda186016a8ddc339081d46e618c8311019d230e46488c1096a230a876c02f08be43b402a5047801e411a775c02f003e3baa8dbc8c9097e231281bc0fd206e03e28dac459236715f423851b1803207aa8d7c56b08e146b68238068a3570d8c47f51a988ca21da8d3c45f08e1017602e8792a34b09ec03951a388a604a403e51a18e221c3c2e7519f8a8e46761ed8738a3372f5c5f985b917e14666229812d00fd267e2568972933b06d4013804300350e06481891b06c2243a1b7c37b07020dbc513499b933a280c4cd8361133d280e4ce836506d6280a506c2872245281e2b18470940317a433882c5009612b4213499d933a28041bb8a06941304ac1da4a05a33228345028361141146668cc8a0706da280a8ccc36706f228028cbcd7d04ee3592054c0ad0152006a8cac45f010d464e22f8ef3805e3bcc043519182561c2428e518f842227e28c6c5b916fd221e7118e2708d2221a551c211041e2a8a8c5c5c1161d462601d9124a30f02cc00d5185888e179433851838bda109a8c0c6ad061545fe38086a90a3945f6713917b88be0222045c03b08ca022a8bcc56322ef116c23b517588be11ca8b9c447088619423c0c781111545c63fb8882a16f00bc02b4a59821201c2529c02f2249020e16f80831e2642da527ce271b0125ce4b984b9149b293425d84b714a5293652784c114b112e626184b9097a29328b7c60f1d2945b62f28b0ea2d7188c22e877aa2d304ec24e853aa1a7434c23a5167827615428b2c82308e5458e411915aa2c3133422d87f28a4700ec20e451d8a3a110c291515f87ae0b1a8aec44f00f1456e2b78470a2831e44713914100d94566012906ca2af1c8429c5155825a0a2403e51539cae094a8a8c01100f13c6678c8072a29f0ff4178514d823e1c728a5c4e7029e15427eace251fa94526233862719d9451e0a5808ea28b052c7b05143812a0adc7124f659eca03e28a0c001010944fe3128254a27b00d420d506d88aa41b289dc7390e660c4433d86c08cb718744bb46538ca6111432d5139840617ca89bc4e701f51b5e00d81fd06391b5636a86d7089144d6007801703d944ce161913182aa024a897c2a904a544b622981290a3544ae3ba87730d3625da70fc0230b72387a894c6cf0691449e0258090a24b117c23990d5010d448e3158656a2431b4c39b4f51899a3d4288fc4db08914476011827f00dd446e22e8472a2331c9c33a5117806a44566f49113a17a211a888c11121764332887c3db0e7544362ba846ea217123c809497d805225f2884c1b303e60942883c62b0ca1441626d8550a207111c32a510189c2146a87fc2a11b0143f6223851aa1f7011c20250f98b0a3e1287bd0f51dca433287ac01f21e7044403650f188b243be2be8b9521db430c23850eb8252409a874c4e101f93dee7bd8784a1cf39343c8862504da1fcc038806f01b2001412a50138cb6195436a9012a1cb08b414382f4a1c70c4436c50e182ae06a286fc6850c69436e3c890db21bb208c23850db806a436a600cc0100a9436e3c7879310123b7c02a84bb0835436620482f4a1af117c8688470a1ab1e9441550d38ef62082868c8211c4e3742865c2672195433e09e8084a19b15dc23850cb8c4a16e431e90bf0f931f2443050c99bd2188c40a50c7904211ba862c021205e211c861c78d1055025e04b87f09deb099477a50c18e0a146285fc1b1038942f640688249ff318ac15f8b931ff2195285dcee500d942e631e885f108d42de41484729c3f18f470f806ea16b007c859c84721633b9403750af89a21fca856c1571b2542ae0ab8552a1530b7404490a79c4e1f62852c00920f9428e19980caa143389c844509f8c5619ca84ec7a5103d37b66f687a6a137001c3e650998542094a7fecffd0a6d425e0108f2ca12b189440f87b10faa41e2849c20905dd3ffe2318ffea123341c0b0c161011d423e2d38686a0f341e406f508d9dfa1e9a845c6250ef5422601d8465010920564068814908b159c0a084690076128429b8845210f1e9481c503d818240f2842c7270cdd420e7b083d71e2942060b18f60a0ff0aac044507d8c4a0984128507b8c4a0942818c0fd206203e283cc00b04a139262358e48a0ef114c09180788a0b1bac2bc8504a0eb0ac46c0507386360b1a82dd05b0e3941c628f851b0d4a1b5434343d58dbe0f5439a506f82be3d82836c28d00f541ae6fe8e211b0140f6017903ca0d307fc2d781baa0cf02dc258423b8c4618f2113c22704754196233877a9a0f023c6838090a0c70b04161831ca0c300fc6ef505f82c2058c18e4d0787ae341a82ec48b095d415e82b8b949e5b2e5401a846109423cb282dc15d1f5f11247d780fca0b3136c28c50578f0e1e446ec5055894a123a829c1d1003519e61a487fb0cf141461888168a09f04fc26b80dea09b189c128504b808e012418e4de988c637a25b0c15d16c1412644a80fe8fbb00bc3ee4f7589a204f47ba80dea08f005c0f550458e4e1682821caf917294106253848ea07f05040c3503d8282159c81c81870f7a1e8281dc04f063940e62349038912f032444b50398282021281bc3d306a940d601d8465027a040c714c0851c5201b2819c62b1c8940c61e986d8a05f0854720502d8666033a815c0c11bc138b615381b11c5940a622a8293005201fa813c455051a) (ReplayFast.packedGroup 6 0x4c0e22c90cc9c3f09fc70f510d88ba44327e6c25f1f9949be2278d909ba716349374a5988ca374a25cc28114b102ee05e84b8809b013405d4f9f850e3e7a970c45525c14a7e1e6929ea52b0c9494a5215804e4852291c4650a4546462c99190a2ab114c8aa5129889e01f21e2c3c5225137c60a78df0a4bb114c92e5181866646026e6c6311b99186634e8618a603189c12a52ff929e248497ec74d12a149ce2289272a5f70ff417a52f98612079a97bc4e108914bd62c592d2a5e7138408f851e859b0f2c16652f190464bbe2be91a6a5db1c4497352eb899a14da446c88d0a714ba61328f22a2af157c8ab47cb8f9619ba947c027251d146e26d85870a3547ae22c91eaa5cf13840928520a5cb04741a5814d01ed4b8e0a784e7023a03e2970c29500f54b7e3158670a4db159c25084610a6d392e01d846524da392a96ecf6122be3c5296dd0cd1dca498a96cc82325af117c8ad52d58bba2992852c8211c4e208c72682a7214a46fa604cc0908354b4e226847c99cb00bc67252d18a121122967ce0905e946be22d91aea59b00bc81c52cb805a1f32964c0090f994b1e8398168a58b048c270844f22ba416e008905aa197008486552c3915212f449652c18d3e1af295fc053257b00240e252bb8542424a95cc4cd08c21dea95bc6710cea0f6c31985470e6d432e10a90caa56b3b7c412915aa56700d480352b1806a1e3c4049006a55f37648b1c79122c54ab610a802124554aae22f90d1a1a24332880c45322014aa6107825b005e008432f80569c5b117c8664e2b88d2021232fc7851c4e1e1c7268e2c88830a9c71591be8843128401d862308d613342ad881f08821fcc3d28841101614d4210865f010d4a9e01d90c8a54b133483252a3807e375a950c27100e54a7e0ca91ba87370e6c7ed4dfb809e37ea803c461200d12662e7845109314a763358448a5371b2c37a46b58d1a180c196c32d0d694a6605b816e8fd31fa4444529787a20b1294ac68f05f10c1e35383068ecf1d9c19d8e3ca527099c5a9529182564a02947c22b03d14a3634d86bc8fd31fa417d528b8d960d22944c3d90e714a1e1e8835ca50b0f4433940e39cbe388c129824f087e002c0715283a1aa407a909c3d922413b1626892131d8a01c2940c7090a3d49fe18d82ce8d5b1ab4740430b86621aac0ec830a80731a8493f4037806e00e41874fb98f1e389c3cb8e571f7149fe19a86c2a4fb0cd43508306a01b1194806527b850e195a93cc7070cad49de1328ee8a4eb217c31f52738e22195a938c26d00e53f2e12f8fca9dc70cec3b08ee299b3052c42c8cd89cc30b847308070a4df1cac0ac8552a4db3af46f4522389a20d1c91187af225d49ae1d18410a4d33db4280526790ee2082932c3e50dde1d52931c11100e1498601382ff045e079292fc02524310c9e16e832705bd36166c28275170149760969246a4b7048c03f5259836238fa812c02320491c3e3878686a4ab136c92a5257841e09c4170454f89c6153a019c031006549562c18552a4a709bc8fd50a79e120aac8535251854e493e8df90a7a14e0b72923c029248d493615382dca49700a4147807a95e713441a3922300162bca924c3e302262e5a923c28f00fd44be313912ea48b430c23c5229806a48a4423524382ae3e423bfc33306091a5e3f886970efd490631381b104ca198c43782508ccf012c414866710da10fc330523f807637a291ec6271bd548ee6478500a473128449652379b3e371c91ac2bf224d48ce3508ef69ef73dec02a5231970209a46c24c07801e301a817c021205d48be23191ea9f27198c437c7d510dd01667c98058a45b04ec05e8559035548ae22f802f08e648a686180569733211c8618b98856b0ef415a5227804a3872720c0351c823e4c6f45225824e0a2403b5223868e0434071522188a6487e09187cea43b02640a480f8a4370cc41825219824e01da90bc11315dd485610f81b503c9484e08580dea4233974038520f84560bd2906c5cd0b8a1a1a696c08f012204ec1508d2c8ccf20a4410886d102e14e429a813b093a025421382a10bb6199a905c19310e945de2ae9176a41311cc0a38478a40f117422d8dbea207110c88152058de2188c78c5203866603322f1c5a30bc548061d28718a3ff117423a487788ca21da876c57d018243b2447c62b08a2447c40184488e47223c39142938b9211541498e4ea01b00ec7138809201a021a3d3c1e903ce06dc181868688af1894135834708821e9c22b8e5701c6002c89f51fd88aa0a5403e51fb87c60b82843cdd30076421c40951f9889e25f28fbc03509423e7420d51f589a2041c06f51f3822615842668bb095e7388c72f80e115e6093a8f8c2610c4a47be23a91ed90be18f243bc8091c4e00ec43b808522cf12748b35109a21238128f5c035083947a61078056a3cf09e403751e58f0e1e448f1c25f00dd478600f811120ad477e04781ab008e012478d51dd816e12b28edc67d093147662e48652a3af052c43a51d582223e8e2808fa31071474e27384a523a3027424751bd8afa03048de8478a39f1c1c32951cd87ee472e11482f4a183136c2c290c0a393114486051c782be21d28e2c44f0f9d40ee026903aa203048c88051c38156154223bc57b08ed28560848886806700cc3c14a0f942a130c50751c1879a05a418a840ea37f)) (q (ReplayFast.packedGroup 6 0x525608e81a2a92750cc41049779f8244ac4bb867b0e7552462768448a91f1024178548d8dda4f5aa45c26d26455226141933ca85750aca43c86d290b20a488d4f2787fa3c9a3bdc4690ef5520e37593d6a90304ac1d9547f827644daa3ec6ab1ded51ee2da8ff0a8f30a0c1fe920ea8ef40ec2548426a8eb188c31d47ed8fda328a7bdc02f1ef551ce0228068a8e34e2488d4397872e03f2a37c6eb129132a608a8ca8a8db389c7da438d87ba0e32a35c4db10ed51762c5945ca8d33934128520587fa4812a33c42312e5519622f90b0a8c709b47a742b388d600bc3c787931c4e3b7c042808705660152a2fd45f035937ce15c8df2a8c337ac3c7545f815606a2a2ec15308fa06ac22180af0aa1516e90e8e08a8b30ac4431c86300dd515e7f180fea8ab01bc3cb878f1cae389ca1a8086a8a73894670520585060bd27e2c1152409214e2e586a703cd0ace05183c70566214a071c3470212038c7e2545182220d663758358a89f1384092851e981300d460450598896160c82c50bb820642eaa26c61b0871500601f93fd004e4074a00405d841e0174812544b88ce14da9d5c56727552af60ab8abca8930d1c0715447807e4ff480d536989ce4da2a22c11f26fd510e200811d034d51061e483950db150fe3758f18a87b2d846c4543b8c06271a827c103209d50ae22e942aa8730fec3ba5437865e0c72a12c26d00dd48660149218a2bf449c101915e99b3509466c5435801241eaa19c467268150c62c384db14fd3cfe2e58f3ea85f055c04a542d8cda187aa15c6230cc550a609d8874a84f20848bb5425801e451aa11c25b18a550862578556a83f15bc9e2845d218d50768bc90bd200d506e42f846ea83313442b79417a81611baa0ac0d1128148661479218a8270aa431381b11e4550460ab8f76a81f1bac9f14f3f863a07bc79f861ea81b0cec30f540b9e6e208aa04c14b2299501e3558308a80b3e9c18486a70a39500e2b18938a803449c43a81551e021b5c10193ff9ab2109a9fec027018a4cc29d3c3cb08194cee1e582c69e2306bc7884533820a4cec29993a6a7f7183c21353f98c46118c3bd53f78c46118c3f953f59e264f429f9c3cf0e714fc615093a295e7043457953ef8dc20d6a9f6c5ef084d4fae082933b868e4cea9f4c4c111594f9e13b91faa7cb1aec30f53e38c4a098431f53e187c64f429efc47f1d614f762b78478a7b7395c7ac53d98bd2109a9ebc6230c7d4f5613b86f11bf3044c6fc53d38e5a1b929e8c2a904ba0b7a35cc6b90c3d4f3e33684268b7b168c2de85e0a79b133493653cb8e3e19da9e4c1b503d54f1e0658068a78b13448b55073863241ca9e1c6850b9d4f0639385850ee94efe726907aa77b026400d4d738aee35ca9ddc00323e94ee601284530f9e01ec9dbc12d05314ed623993b39e920b729d8c31b0626032a9d7c31702d14eb6117821f06394eae2508536a75302ac18e40a584ee0292078c0b101e14e9e09f9398a74b395c9d1c62504ce3d6222bc4d1021a115a9d0c56b1e194e7e1e882c6a70709749c1537d8c4e4df29cec01903c94e6e26b916aa7330414577539782c60b0c6c4539584ee200242cc15f10b203fa71cc2611c714e4e15091268f93189485f87c90c814e461548664a57f1f1c76f92bea4b7114c92d538f8586058c04a538da57220c48f9538b89a243349c4d16b104107be11081eea70f37ac4104e83813203fa2f5c5eb1d0514de09f84d70a6d3c7e8f986f11e3d4e160828456a7070f8c082834705be038c3ec5381851e4c729bfc4e101f53ff626685611ff9457e43a915f224d4df61548662a6f70f3420540f187a603c40b45379824205a29bbc3eb05c147b68f691aea62318ac9885375807e012c21b4e918576024c1e682f09d133a247488c22a0a7078c829537383ce3a9c17a4ff180223fc29b8ce0f085217ca9b7c0fd013a40529b6ce5d00e505860238160a6d713440858500a6d3057c694536787fa0ee29b2c443088e195a9b1c0491a0d4d8615d8092a6bf012c43a81511a0d4d760258426a6b7052c07d534f850e4d3a9acc10f18dd4d5e61c8115186111de22e8476a6ab0aec0aa8094a69f4d3c15b82bb26a73ea49a8c403046e0bd29a7c09101260bbc02381551c114d3614587110ca542c685884729a7315742ba8d38a6970a2c939504d83624132801c45120054d26231913ca68f0afc9a2c62b0f354d0e22d934189ae1dea832c4cd0c4e419299fc0351bd14cf6114931ca12300fc848533b89ae04fc070533988ba321a700c56b0b02380299bc6730e3e14e299ac15f011d4cce08f814b10b21c72998c22f00d14cbe22686549fc713ac7f1532d88864cae2238658a653208c8bb53278faa20aa992cee700d94c8e037932188ba1e6298fc15701254c7617f81e6a6370ec408e835ca63319ec34085d49f533c047d440b5857e18ac6748dd70ce60bbc1788093016a0f6c19b81faa62f04c41d75315816e0c72074c3b101d20ee2989c70722414c462f48ce8a61f0bbc178833704854c36228871102562f42676c46719d929b62ee872114d94c2e1fb82f4a6131c844a5530784560bba982c59703514a9e95c8820a447118c9535205850248127bac1071ee928de1308a368cbf096c32f4c0588be30128fbc25d24453b160858ec4a10f11848fb4a0388ca421a1b7c36f1405) (q (ReplayFast.packedGroup 6 0x135c31381b125d117de62389a9004a456411a803f2546305c78a8f61244e4714215844f05420adc15d82e302760964144847d01a217dc0348ed701560d04a8a906f24423fec4e391431b3d3fee6ce8d171b7636cc2318ffc982f305c4d491591909305e11a89a9182e16e48ac94149b5310540dd8ffb084d305e8ac8dc31b5211743118d172a2606c413382a10afa305c12845d18b5218d433d85d093532c8462390911352272e2158c7a9353424478a82b7254608d420b85f7054226a4641904d20de177464294d71d1204c44e5504d9906099482687d1101a405c64051439b7a4134a7a9016a1232c84623826518fa2c84a8f93229f27189c7c9904c935326a47a9c26704da2d724d4d51f046a3d4c63e845d1352320c84886230b7208ec42b8e5f2a1942468588b5c9ea710ac4d4c235188e18dc06892a31e2a0adc2fb89a8938f16e44fc8a650c02299a4d4cc8318f616e496a4805938e265c0df89a8846b00fc11c8805004a01a411a93551df3389415b8f14846b08e4402803f004a01a411a825929f63d8211ac80522b2321411c8805007e0094034823505123d849858ed6846b08e401f8805004a01a421792a318fa08d40b0933521223c54189833906820a8411c8025085a3be476d823b0b6a187c2fc86850b5e3d4a77cc45d104621942378477193615642be871f0eea347260bd32708dd08d601f8025085e08e4216806918fa1174311883f1df2305c9108c3318f631a411a8c1c9df3117431182391a9e34542be846f10463934a6794fc982f166460b8d0f1afa3c7c6cc4c178ac648e241fc0af0961201601f8c170c4620fc80e842f100a2d745bc8b7d22f2208c4108e4d28662cd40a59143012a2dbc13e9372900b305c1368c17254620fc217901d085a20143118ef9228631f46408c1d0ac6524c237514387fa00fc9aa814b228638d277cc83f182e18dc77c842f18fa31a4a5f8c889df308e42048ef8aa1b533c893530183624c02768c28104fe350a60bc83f190a2c842178c7d007e536ca9292a3203a4d54a8f82391e2a0a8415b8e25228a3b44a868c169da300fc9aa82b71c4a0a84a92951f25463c047688c17982e31a2a92c26904ca350a41fcb212a3e20fca91c42f18f953363c894ccaa430a2c985551f964253b60118c46907f117461991b310461e440378265188d20f642f823a846b15f4250813f0a6e135c082883d107e1eac40694ed01bd088e1118235007e4d547d455058456418415b9504aa3b384417a551b84d6528206ec7af01b9546611c8025007e01a47c78f610156384414282f4aa2f0a2417755158266160c0b45513a24e10c2a86c4092a192dc61318b709ffb189c2508ffcaa07540c09c80f8aa1f543c7b05373854241328ddc33b12e52dd6a7882870862449c15b82bb26e646ea5a8cb75020a2d42a88c6570ca618b42ea40e9877203a4098550fa0c208ac14394fb815653ec17a549582a2500271ac14b2929315e33f8e3498570d0c18e4c1798ae305c03987970f22395c4118c2a9da33b4475f8593026d315e0718c28985711dc8268c56982f042460b8c2b185241349938476aa1b1aec1a1830d0cf61a9c7774e999d32042408a8c228fc306bc3f05373a6e6543483051bb84564dcc83082b72375543621888750156473418e51bb886221d405591baaa170a2c99e535982224d62330c86d0cc154260558168aa0f03fc07c811d06a9541601f8095032a0bca387c709289d1bf637e870eaa0703fc07c839307320bd26abc26d1aad38062bb8e00938326c44e0874313851c5638a95018cfa18d2685cd0b18d9351e1368d46a9ff138409754fd807e025417980ab29f70ce406554f98b124b4a070c0dd01c2002c21f8254a9ef0f9c2bf81889a8f09a46a3439783ce3fc41cb51f58452087418e4885827a22148fa54f5901a1f42a79c12b07fa0a2c38883b9269a0c2c97d54f1850e4dcaa77c45908e153b60039006a9d7027424b46d78dae080418e54e984ca01baa73c11118dd531613494c4a6e708b42e4937323b1539617694df8626537aa71c6530caa393c17a82ef0c5a1d9c707861ea8d7160ca3554e19db21d9c0d654df86220b3a685cc790b0215a468554dd887610f417e54db84720a2c97d50138516194c3869012a9b31bbc7a854d78b064b4a86dc45921b5535614591cea9a7111c29054d188ba3042a67c2a11eb1533641191b29ef711a47bd48738b0621caa65c2030c3d351e1328d46a993138c2ab510ba206442a6abc2651aad33ee1328cfaa98f05dc0c08f7aa98b099456146598e22114432c52bba16e4aec6c754c3805e42dc22f92bb010d53060a09088a3770bbc17a83cb080a46eaa5fd48d10be11daa5ec3cf0ce552e615c94b8a9771e44978533d87fe0bd2930d06110ea449c05582bb0196498417f83f7267a16ac2e7867b0d4603a41ae83b0a9730af418e54af808e0f34a5754b781fa52d604e8686a967382417750bf842a42faa58c3f705e552bea1b81ea8f1b1e346f054ada5920942a55c06f0f22208c3c78e2708be3bb46e8817b234d52a614181251fe21c72a53d34910121e3aa52c0c10afe040ca51c1871d3601b22f5c0490bd552861a3913f00160372a4fc7651fe552761ff82eca937117c4118821104a1e447138edf1bb237440b98de0a9331e44a1254978e3e0f843a387491275) (ReplayFast.packedGroup 6 0x46345ae4eb79d6e31fa6aec27104f2357297fd56d058d4bf61e583d7035529c697f8a712aea1d1c97e559996ee00ec585559788aa5522936c6690406538a7cdd0071f3649b2acac56308e242f452c50198e0a4062897d13704c20d14897545584f20a9ca2a5593852a4662442c7ab1c4e2212ac8cf1305bd563e411917485671e3c7138f0905655636090885cab174cd40af885900924e7c04955898c464e528a6c14f2299561e0af8552a11f138c27284470e4e448c32a866f0dfe423a9eac577219a208c7b68edb27a9561614a95838e0e448aac0d50d1b1155fe00f904323cd4f3e2a493ceaafb042c6ec557b88ba456aabcc01f00e5504e0909246a183114486045af83fe16bc2fa4f9d827a42226facdf50c81274612d94128fd711a42508f9d2351045e17d81170f661faa4d6c9ad04ea09c46a149ad9ac609ec69d499b93a2273c3a289bc86df266c1b789ad134a0d8c4d349ad86ea0da44d640ad815602b404755779e0a24b449d84b5124955d639f891eaae7525c49f55718c5a16ca9dfd3bf0f393b0626d8f851d823ddaab7ce4921aa11e2ab6c09107ae023aab5cc3d194655a60888b2aaacf14fc224556588a21c1489154ab821601b295dc01f25760964a555563891602cc04f4e2b805e38aa3eac69f0d811ec612f926285fb1ec43ea82fca8cb008ca325113a22647aaab0c02304fe387c21e90b0aabf446c41190b11c9a55760028e3e9b1f117c6c7555b850e08b42e481e6aab31b0430f5557a1aa41d2aaac12723f9554e88d90d51e1155461078e64aa9f18ac228911eaa9b08fc034554baa6e021aaa4c11b0f9d551e16782ea9f3338fc1548c059f320b72031c82310421e447138c0480bf018c02f801aaa8b03044544c8f991e4332aa1c02f237d2bee14885c915f526c6012807a92df0094970417b88be42944234177843248a20b9c17702f605cc4d8417792de05dc4aa48ff91fe241c1b6891eaa830a9c8c454c7803e42c28a0c8232282208295dc45f003e526c95d8471298e3762a9cd5392a7f2084716553d90424bba868c45f027a4342a9dd4bb00e154e67138e2311094286850878eaa6f389c410915aa577007c22f878f0f26389c76f92baa1df1164877553588a2394aa99c34701822282a98cf3710154b7e15f92deaa5f04fc26b908690b3139c42c552d89ce03fa4dac9b506da26b2a95c695253554a62be8918aa4f22f445d8361117d3c0e14a8f02aa4720a47b1551d851608b42e491d90756079aa8cc2830e224762a8ac5c72005544e3618972aa1f040c662550d8276336aa82c7770ee61aec395831ca9ff0a04a465499a932208aa7ec4ad29f71a0c86f54f18bb21482a71c5ad0be550a63ca87bd2852061aa66c6ab0d0d52fe00f948a86030c042e581e6a9273bf4414915aa647007c9915485821e5334038518b8b8e462aa41c2631eb151d60818ccc8cc31c843308810a82b20b44135405845a1724a714f5f88a6048c83b84e1002203e407e83d31ebd4ca68b09328a6e7105c21a530b8b7209f4980c23b1dfa5212974c82322354b5654c9261806a211c4128edf24c2311a951c417044610ca930c0210f9948f620282f4a3df0ccca0251a582be02528d0c4e702be1542877c01f21dd217e886885f2905450e3828652a19353fc28e4d2f83624e8c697913ea123118c25092b30e42203c4208534a09b098c826506189ce057c07c505b87ba0bd2720c0211c8141361a3930086b313440838358a02f00d423190c89c8308547204ffd899a3c7e40a92b29df31baca3a4ded88a641dc270812320b5219e14481212251016601a821500b237a23f0c4cd210d08d654c82239df208d41119061007e4d54a828e24846b30cc6f6846d046a088c3f0886716eb39c4642486784462dd45c047e1844608ac11a88671bda418401f87e11f1e0a1404780ab2a391f8631b82230456009c8308b7710ea449c2168ed705420ccc2be91ff10461f8412c826b24c22dba433c23510ce08d41119519164137b611a82231bda34448fc8b489bdb08d46f682231e3e2dd46d54f1f844647e4a878b809bdb188c31b8235044600fc7fe8ded202e2de46cb8f8f12fa0a14229926102664cd478f8da6a02f10ac8fc8b769e3f088c7fe863716f2365c4be828508a649846d28c6d04d63c7a6f6c2351ffa219e23184170c46088c115802720c210c478a8f6123f20a8476b8b7f06720ccc2ee86631bda21944338e4d101a405c6f48b7d001241bc83d8257166a0964135834509a207940f38b6f07622dec0db91a09ffb088c217951916f11f8676d8e4d04761f8483d4235846a3ff42368223209a2dd4642504d88ba188c88d88231c9a31ec89382a104da061485842359ffa08d420b846d044610c4a788c84846b08d47fe845d007e446c4118c81266a439c60e42359ffa09b48bc88211012401c00082349ffb3ff44e58c7c9ffb3ff41118f150542543c64285dd08c6188c331886510ce39344068de9001209b41284ffdaa46320a575caeb030d3fee13386250b7247ba111c2231df34a8c6434c17a47a20824e3c1091353008c8d245f78b3248e211ac4632161088e01f85f726aa08d401282231df201a211ad091085631ec23185f7228a407411a89a916fe2df44e38b349353118c78a82a10bee451480e8c47190226a460e49c78c4e135c40a90169353))))) (q (q (q (ReplayFast.packedGroup 6 0x6a103c45312f9031e19980cb06660c24350867b0cfe031c1e481a107e206540cd8409226e1cdc705898e818f081c1e483330202217c4688b51205a1dfc18480c72bf655ac35583f123ea534a816c10120592d46080902d11a2081c5a881a1020247bc74c55fb866647bcafbc1a10195534e07b8ff10efd501e0da81e891a3534c199940711a1534e116877e91a3217c19988d10c3e1a8497c927c91a3234442fc1012146068481691ef07920b9485181a107e20654204885f1d333a64afb8b1e90bf0964080944501f644dc221844710061dfc23e902d0ce60a1c5358b2710be2cc2535ca6b18d140b67c7877e998f11ac311945899771114a6948d1a05a0bba298c93f125a14c44684b5199762d4459e4cbbabf6331c0878cbaabf704240818d0c941757ec5058c74abf71bbc3768db4a53f4a7c6868cc7020e365294fd29f19760434699529f8226041467842078bf600e41034ca99bf617ca4a1c3cf286d031e94f8195080a06d4063420792861dfc65482ef040e077c4a04943928632a481688df2bf318044a2502d8796080ca1b4ef78342033a4a1c2071dee1aac4a14ca98efe07644a082078efe081c10e8ca907e25722654c2070efe08ac8164207840e428a531c26b16dd081e2da83c907e206540cd8207088603ec6548a62abef3a6458b810d164d32a63bf8333039a07744fc9437040a17c400d4a638b6a298c3bf4b258666033471281b5251d298e1f88333286e06d494780cc8be30c2433f809e840f1dfc2da89f907e250dc10182ef050e077412c8205032a06d40cd8f8f081206842fd833308fa081c1848ea723de19fc33d867d0e6a17c46fd8423013e452c5928a63131f263c4cd8cac964b31e463a8c6d18e215a45058a5e94c727345318a6b822a31fa531cb7b10bf2cbc592885f165927366548b30933327342ff899893f327e45358a66938713f427d892493771c84531498f931e26ec4dc8531138526ee29585291375263e4c589890a4e263a606c049011d0f2619983c9061219ec1aa45ef89f2231427b88c089f3232c49584f91279081e1038c0d0bde10c26c2c423095d07e66c2827704f22dba063c3330612031c355928e83eb07e40fa55f5a272109aa4dc02922b93bee00f949a8fbb007c3ee47eb8282158426687ea8cd7111c2ab8efb0cd60f642c48734a6d7008c774450389a2140c9b555f38ae21bac9b54f518dd63d42ae9c15f1b113dee0a08f7a9bd300ecae98de8abe31f2c8904e178c562e4c15f92df22de024c3398e170ca13fb601d84651fd957be35e8e690d3619425c5d0f502222e2aaf6c45f214a11d2a9fc45f027a0214713953eabd7050483f41f583ea006aaf4c5a70ba9579e2878494a1fb1b6c399472b8e560f5c2a94ad9888a43f20e3c875011e011c25840538042014a0e1c1c7000a070a563caff1a7e2b645634affabce35d41078afeabcf084410a8accabcb16e46d954a18f563934a5047af868e4fac0d887af227d3d6e15881431eb553d6a7a92b2abc70d1c66955dd868e3342522d5dd1a2d16ae2d581ba946328c41b08a44abc31a1434084ec9beb3db476d8df4a17f008485f55df868e32daa48c6251ffb11847fe51db8ed6166a2d8c1bb0d0a1a042d8949099e71a148ed4a65a2560bca4fdc141027a33ca4fcca6513f217f44fd4a658c06180453255dd9a3216e467c55db80a2033a67acc79068e33d2aecc589017d575e18b8311047920e617e8838aa73117ca9c55d58ce619bc10185f4a37346e4a844f2d803e3cb2ae9d0bd22e920f641e91feaba3099c6fe4e818d4a3a02ae7c2c30129573636586f32b9745c41a4430786620c1aae4c33106393efe1ec8fbeab8f183c7354d4787060dc45134a2b8e8e27f21b1c36306fa0dd45154b5b98ea351c1338b5aa07340e486a91ae9c8700847214ac3958654ae1078ad984323142561cad904222b0a9d0c36d2a5517ae11085eaa6e305c49d04d398aee34e28e6c283239929361019370817702ec526488188d62202896c5872259496612d9258aae31714ab8558588aa5612180c231060150c60ac9430ab8b003c83b55a7850e476282ec0b72b4d02ce059905c810718dc0414d2d88ce34b2333c4670ccd41c62239070a67f189c40a933eab871b6c224519fa33e4a2404955c18236457202cc02100b11f763ee90f4940f116c4108a06ab7f22542aa512d89b644b2adec03b0e4e3fb6339866f0542176c7f6559588be5652addcb9322663ea2adcc58918e156de41193dca5b31e4496c44418002001422048859046221441051e9804247a2a8ac5c12a2955c60db85ed2ae140663829365203156d610791bcab670aac89255b188e6430c6f054b39bae011c15f8e9129653fe66eb804b1ff156be01090eca1f7375c5c990fa8477188c846823aab5b1f2c16255ab8bd2394cad4c66f0f96200a83fc46b20fd3bb600f826d1dd951661369458ab4f15142ec55a58dd61bc463c523988f610ac63d842b0896569480e8f6102a212c463f901d24723202ad2cbb90542293c2258c7f2b4a567c22584950f1e09b449c892709f201c2ad2c44d1909568e43b878eab4312bc34285f4ab3f113c59052398ab648e28b3c71f0a69378e91f8de32b3d022e221808b22ce46a2acfc5dd0c46118c331559d89a2156c0a187eaab37330c6b5814317b555d61ec8734a31b) (ReplayFast.packedGroup 6 0x39961538e648cc300d480384610bba19829d4c27121614e9618a831102d94cfe322864908914cae10888de9697136c5a552d1865e0cdc0f5529b8c4a099c31e5293887e18ea482c90505b93dc636a8f70a3bb0c5c188824480ff114c03f454b8a964772948c3cd02d9492e1f2826f05bd48ce1ae83b2a45b18ac22695eea407136c94850d38aba133486951ef804243c28dbc4e701f141ae158826720d541ee311845f04da0ac443180050002244c83d4ba188522e828c3c6231c3d429e1398c58a1473164139820f214d42469168052a04712242a484ec8eff422486a88468d171dfc3454fef824a43a27d3c4a5084d3e4e27184489f0711342e38cfb0cad3c3610c90a6980b55b40b44881889a393a430c5dd05523e4a40ccc0524b10f7e155885710c23bf401b881907be20a444082df0e9247fa76ac56f1dd1385e05480ca9c17189413588009aef18ac9a54d5d84fe3d3a69fc16907b619d433985ad0be9344622692d3057e449c70b4d038aea11e2680c25f2aba478a67fc4ef1d1133ee37d8686996f18ac2cc879b0b412e86143940496db0afc2f5822d1bae024c179800f002e52ba5a1c02900f1144e28992d08eb31d648904a5586761afa3b5c33b0ed61f5251dc3d71efd27a61eb93a885f31a541bc82f893bf0eac43846a18d423fba05cc0b9230d277687e8eab0cad275609691fc93a7159484849c988121ff24e2c6231ff9270e3138463103d26e6311846b103d266611681e6932b0ac4011826510c5198e31285db08ba198a4c9d3a50f2d234601788d09257161c0ab8f8290d7118c99f484ba01238847da483b85421c8e4358f4e8d9b00bc158912489e313c49fc452f858e024a1dfc44f24950c9e1d681ac806f117442b881910c20f7c71382ab1102392404482df064e0efc8b5852f006e1b3439146c788ba389c15588811c92022416f83270d8e0efc8b5852f006e1c8a2dfc5a3109620ec2df49139c424652482c7db1c9a3d62468ce27232915e622f90a508e514c622f801f28a90cb64828361122506562ba85791a21031e49d893d0e7e24fa030d20311a20cb4063839f07420ccc747819500c214743558497090e414a0cac495032912fe4db89b9096a26fa0cac0c7065a14c446890a306663a3c0e881e3032a0e7c1c78061124e24e425984bf1262006cab1848b226e382a485d5f9128d158668185611a012426130826d16d523ae3758a5e917322e44e188b691cb544406848d5885e0342460c73f11c90f261e4825f04ca34fa27ec4fd16f5222e3fd8b2090f33a24293c879164d0e7636e8e50865b480c063839d065a460419985ef0a4e032a2f7c0270bdd22260148076910730cc0838c1c90f757b45f848799632041c58b4843804a01da3fdcc7f022230ca3bfc26d19f51ad61e683cb184514c635080c7066614c2196c0c706660cb435085318ff61b0227dc45f2b610cb619680c7073a23ba196d2030d6a23443bf8531065a031c1ce839f00ca01dc27d8d7704da2db227dc33309f51dfe063839f074213e235ac333019a031c85183ef073a019c03286b5280e50da35ac0c7073a428c92f81a10a620cb41cf83a10d6a13e46ae877e8ff71004065477f974209cc5b146b591da23c425f88ea8d174a4c5a14689804a4662298c8d12406031c1cf83a10a3a46041ce80270a6217be10f94068a63031c851852787de389227ed4751a2513ee06383fd019513e627c85ee87932db412d8b62869314a49958552865b031c1d0839d0ca5031e1998527018e1dfc10f80cc818f3a9c1999023065a0d241e489110666031c2938317081606841e484bf12150d261968333018e149c18b840b03422304206873d032a0d2427e869306e61b2c4ca8889110621ec3fb83090d560f0c27d84bf13aa1ad44ef44fb818e0ccc29383170816065446a43c387863b521a4c333018e149c18b840b034224f4298832d9f4e24ac19980c70a4e0c5c20581a11f4e24944608333018e149c18b840d0e7a102c0ca83c91f4e13ec19689dd14760f0c06a83730d960d243fd888b06121a244ca432d918213ec19980c70a4e0c5c206873d081606541e48fa70d16264c196860306121aac52a432d8e7a13ec345832d10f2210c484899586e64a6a4c9c9d313d20f0c06a83730d96572c94d48c1a466031c2938333062e102c0cd81a11f4e230446246018c0226644e446018c02264c2fe89948c03180430189c4984700fc04a48c19846230264bc8cb119a1cfc46449c385a622d2293c527018e3e9c4e184110342066c4608ff3236d308e25f88c893870ccc78d80ca8ac315842ae8cfe926711543284527866657dc29348d78ac63c32467c8cf0be2344c0828ccc919f35fc66281071a0917c6089810d196d149e0809437079a4fb44a180c707923e9c19983091d4e47bc33f84f90be244dc7058527194117c608091ef0efe17c474c9029293600a403c8077039a024c00d802d119d13e608089c309f1233e2948c5f1846325c6508bbf194a135c22f8f388a6312fc4a645298886154a293c5310a52235c29388ce8a5731e4638856918d914a6294852b12654fb61e59436a05b023c16240e384d2038a5a8c3cd02d12c961e58201286d263e11184368be30ccc2f848d1866657da42fc04f27d9031e19980cd018e0ccc184867f013e1aac3bf806500c2032c1f88b25039a)) (q (ReplayFast.packedGroup 6 0x46620a2d2df0bca1202053c2631031015e010803508b2208c41088251c4e202476f8d81211247ac89e805703e60f1c0538213061e1fd43da884f0bc216943f9916109a2051295ac3cf0eba448287cc0351c4e20248ca838b23d5412e82f904a9fbf11648ad4f7589b643e22d1c8472226208c4108edb1c9a2024130862527c638e479b9109227a1b2434885a327bd3da614b91029e970f941704ed587ca27ba681d2b31a2932a600f8ed49763007c5a44177804205da489d2b51c8520b686191768fe304545d844fb8dd615d47b48474890318ac22895cb1fbd0c86378863f0f52506a006c02f08be008491584fb08e6449410582131046208476d8e4d1c4e021405183c70fe206c41338625227e18fc31e86cb0d2216dc190800d09023cda40cc2b1122637f23efcd0307ca3d2a10dc02f08be20844128e271dbe021c04290b71bc20abc15680a304351f06154820f04b620622e1c82d0fbd05f62e1829682f300eca9f4175828611a40858e2882e705cc0be817902ea255a3d9c4890916394c65443c38d521f021b5c03b08ca3dd40019034859b4354af54205921e231c1b5890282330c7c16640d581aa04643d983c283ff07fc102801aac870f6436b56419006570c39b46039282180c4a34d25899a34927e4c1031f923e72331c04b224e0a8433184269af354ac6bc8219042a3502b1fc4010eed3b8600f8ee12af158f68538d3b2c7709dc6a150a784fa429ab1cd6211f9958de087828100e158d63678d80ac67188c1ef863ca17b1164a7790bd083958c60fb86709833555c96b4bf9862a2fe23c0cc1918b2043462f46f3905e1d5234ac2c50ce10be634a82f90f021bcab17c1211e055736596826116390b9e17386729f6f1b4c34d8fb69c77068471d43bb877657325eec2a905622f72b16c051086d58ae0559290a8ab18bca2a52dd84464b72940c12b250149e61459278a40716149014ef786723bda6a3c37d1a8d4eae23093aa9feb1cf4b1545c38b863fd2439c44b10e517ae16085ea8a9712242a5408388da020a159c01f056556f623295bc9a5f099c6974af39c462bca847c443211d51de18a9476a0e31114838501988a24062b15c46d1e093b062c28ec0a6df111c9b744998d521262b14c3991129589e6348c1d02122c82b12cc8518b631f4af68bb8a97b099c69d5231879652f240fcaaf103d3d4e7a98c8494c748c41368a62ac47242464256219d6e2c829fad3f510511b3e36782b105522f6a737cd69054e2fb26b1ce6f1ac60fac6824e6f87ca0f9c67e431f862639ba17cc31f05f126b64d68b6f16d609bc5ae5619aa4a58645b7561fac36354ab0ec2652ac5586e1329464ac33098c5ae4195832a36942c08d12ac2f448467186150f954db69b68500ac2b119471053f989a24fe2779c01f1de5584e8068820aa7b4034a9e56118dfa1482b07c209017a01a23e4c12722b9173e35185ce83bb099c3e441cd839a077400d4ecf862a3b3a4dac2b122f526be4da836106f226bab06c4e12a69561e24a848ea52b053c89b5037961e40da93dc44d24f53a2e2268d909d07435488d4b478e5e427a587c09d24191fde0a48e8283b7172401384390fee076c38380290c9211f42ca8a2b92c604e446349ff84be0aa473149e1804e2a620edc64903b611f44ff42d58abe32620edc6a30c96192432287f713c2076c22486d50e2e4834274859b25f628ac75b82d49457076c35187f70c921b5438b864b13c2166c97d82d50fee192432284490996156400e86e71f4631fa4ffc0270b9210e24b1c963168e043c0898b2693c757fc74a866e93c3191432484490daa138c90649d789ca48323fbc5c50d461924587864508911b3e6b882a717e90f16284851720610b5601380290b922e145bf8a7d05aa2daa1cac3170bea1f2a16ac6fb0c8a192c93981db043227840f180290b8a17240de86490d460e541d389ef05aa28ac4f183d90d9d0e561af89e7132e561c4f7839514aa27ac4fe92950fca1fdc1e289ff079e1b3eb069120878b1b3c1e2874507863a2c4fb819913ad58361ce8448ab0f27841ee82d5075e278c1e88a2b0e6a4a7489084e31d0d28ae4ff86bd1455539e20a8e6b03d54d5e02282050be93ce60578d849bcb11a42668f388f1b4acc3c688129423118c6f24037806e4f5a4b1d357163113164b184c1098a28425a2c26116893f561888313062a3f525a3cb4729ce2c7c5b94b47a6ae2d1a9dec04127794e862739586830b09b40c29424879b0f341e580928fd3189448240a98fd24e8202fc33d0152017c066560b83a6486a174c33705d21032b04c19b1f19581e19b82e90815581600f8fa28ff3136c28f47998f3201c23d9c7b30ff1580e81d8426a4a3083c017845f24a1412e8258094822f035408b560184060c729bdc16526f557fe33782030ce52c7e0898b1eabfb0a2491355fb804609ec03745af8b5e006a442c45f110a11d2afcc62b0cdd57966da95e51a99515637b86509cc30f8c0878e609c4309e415394550c4a001400082511c4246fa96ecf1503ee4b72941d28322ed57de2288b0f1ca5572e8c58e52ab630a44329556b89be1b54290556388be3ba2aaec82908f154462b1936aa9a7297452f874d14854a062c99280a95f3b9c812547588b615a4a02540784f242c2a02cee723cd4fb620087fca00f01bc3c8882322f1) (q (ReplayFast.packedGroup 6 0x29e433c8c8f16ce0e2c5018b7c871700eca9f887709ce2ccc6fc82a11fbe1c9c3cd862104ce0e2a7efc46d0b42499c96b4df9abe2360243bc46d14064b5c59d88211c4e20248068d810a46111c15085db10ee411433a4b33807654fc2368b3314064b5c5b2882109ce389c40488771b02148c2d082a10bb644625b3ca790cf22a0c0bc8df916cd3dbe13e86f1022637d26fcd06b165d2d9e7418b6696b31bac93a90cc960f04ec99b4a79950605e45858a8302f229e46198c8f0aee19e422c82231bf22daa53ccc33150605e453c8a7523de2c1a53ccc33191e19e4541817908da4a8c7b78a7923de2d627b7c57708b237e69ea91eb1635323e541817916f519e65418179170108e63de967482f332147ef907d08b230cc11c8c5102f2334433c8bf1099e35b4a0d8df91b0505e633c817917e119e62bb8459044635b49ea91ea847332146198fdf20fa116411c8c8f188e4e147b786791bf309f43788577219a208c7b68edb1bf13dbe090941b297a06c43128f6f1ad64b5c41188211c9a389c89f9089068a51fa33cc2390c4a3dbc63884e70c4a3dbc638906b1b0e099c33c5385986608e401d953f08b2330ca8b93851989545e144826711dd4e16b2290cc991f30cc267c5772bd908e622c84cf2cbe08e49c2951717b6506c5f28c8f23e559d641390ccaa2f133422c8223297a06c43128f2305423c529c2d65f04722ee484ac22320de35aa11cd09508b22f6c5e4823909a206c41338625270a3c8c5f282a12a2d425622c8223007e330c08384d1011e04ec78a82a1297a4252b2fcbd72cbb088c69d44cf8aee11649ea84751046311c22c84ceac1f2f24a60c025007e3c547b082a102760b74b078186a943133479b541b85124b7e0908842a5ab0f8c929960f031949865f982231add3f7e6198fdf194a15e4626803b207236c46b4906b04ce18946db88ef05124984273867988b211b433c8472a4c335fc66688cf1f3a04f4a504fdfa0fa35346da845917da3c541508fdf274547ae22c8475099e208a861d1ef186541f696a8c3287174b5c1c588209edf1164758c4cd213a5302374c0a718e919e6410965d071516de3788f6e899f393476d82730362189471c93e327463cdc89f90af0b6e16ec37482a5099e19e260cd2a317691b260028b111885134e22c8f3709a6393476d827308b247c49f186251e6e44242db85bb0d923ac2588c2a920f918a631487f29507430c5888a83044645645858c19217b18acb2f4c19844645645858c1917052a0e8618b11217a30cc5418a770c564c0c410880923d6176c96f91ef201a2c1a541c45908da498454192a3219a555c53a526188da4c0c4108e2723de2d9c9519075160d42f685e941b186542f6619967324c242f4573567388da4a8aa0dcff90c564c0cb098bb8a17b2a2c22c955721992c468618c33283645641118b11007642f45d19557236953be84b8db0a83730cc54f91ef189942f631590bd1622403481c8821173a53bcade8581174942f696f85db217a16042b58ba5268e2e727fcc455051a52cc7fc50c3a18631fc5908c332cea00943158459219a2084a0d900d2ce62f6aa0dc459219a2084713896f28363eec5dc5675986659e4b3a8d3aacf311648669677904a3b7c6238e431531430e6199679218615dc5c18b5d16d63af423c50c39866430c22c90cd10523c4cb3b8c5b08b243344118e4d24b2321ab3bc0251a76354c97093e0a18730ccb3b90c32ceb47bc54a50c39866116486688231c9a430cb3a5677988630cc22c967721995a0675e8de6acf359e46f34a8187c62a02639c11318e539467288448acff54e466150c3a606430c721567d9d7a11d2b3dc0a718b158d6b1a8bf4acf3208c7268db71ad249646a65677988e209476f88231c9a59da9f0d3e11a8559de7219675a4b22b9ab39c4550f9e52c4b38d2e1026559be0898107155559b63888650acd709fc70c533d85064cf2508c03b142159a63128e18accf0a2c37d9122accb39349d156638ac63ba2b30c4452cbf584c96b565d8e4e168443b565b8daa13b29b5c56f26d513c679484f10f1d1b9639786e4acb31c9c2cc47e984e61fa2a50d4a10f3934de69c8d36acaf09947ac565585224762b29c09b2419594688d964f904634063c88e4d1a01593615080e294230ac43138a10a1cb440c8184e338456088c14385c921ca0bbc2f78e32ac97098c6fe50b384ca42ca7b4c4511ca6462c7b456498126011c1ed81688717397c4048f590716148a072c2a701c93a0e7419074ab9715a49258f4908e903961a384d70286407c3ce87ab1c9a572c07256478076117c239912510420a8471388092112148c09d85db01f203ec33a809d1d0d59164118edb1c1538fe41188211c9a389c71f80091c9157c6713882125ad57ae4438820ab7b18acade51f78dde15d491d91a6801747dc268800b1e45572e005824ea927524c70551659e6e4592aa6d221210600fc0128f61172639c4aa78169062a02b4240954ca8371154a0d94b19ec2115472980eb0f9d506e09987cea7bf1b8c1ad5327899a15742804fdfa64e11ca75ec8231387393492c4819891a48322f2c2372961120631584551ca6553c240918b0bca24cc7e895f12bf11ed631384d1068e0bf44e145a5806a136c7bb85850b4a3e122f0c0571fbd169609d849d010a3af489e430f8512) (ReplayFast.packedGroup 6 0xb742ef868f064a0bec1de87e50f0600f4251841a907f11b49b9465f90523c4c22a821124a6197c5f2417797ae2f6c0bb8a8a8f6b08449294689aa8235ba32fc7cf1362040412c86e880af197402b9177234e15d432f8d4f255235aa32fc62b2b7a40346aa8c670f0a390a02bc82100ae389c7dd8d3a8b474a9c8bb452d89ca112227aca0b1b71136608687b489a700d46a98bf50cbe390a1c6cf491bcd08e624f84d91642116461980290b4615dc27a852d050a0e347c78239020225f422290cd008308ac410882b1c4e2abc6c082a105d60f740c680bd1bbe005c0208043180e079474a89430ced0e3629685a31866134c27a8c83050a15dc344811304d64b5c378822d104620847d68df51c4e16d46c0899905420bdc1c682ec8d134b5c344822d050a00a422c882310423cdc71384cb1b024224150813b05da31a409080fb01f20e3c9ce4689a60608b4142803b2a7e15dc4148821105e389c6c082a105da0f74662949d19ae2ab437587550e3e43e2296c5a31866134c27a84592606429462d44f58b4630cc29684f484733e3c080822b050a15dc014868905ea0f7441f8ddf017a08e40c6483f802e010459281e48a5b116429690cd104220245f8897d1bae0afc222802d1f8514b62968bb889eb168c6198459219a208c2698a810c4a3cdc857916109ea330c6b5906f17b513d64158aaf10523c4c4118edb0aee4f549f1826109ea583c3748be5051e04844d046e990562abc4148f132981168e61984d30b4620fc374897c907f15e462f46e9888a54f22d1cdb309a630cc2d186e904462efa374c23308b22fb46b48f611e2a00fc7c48ed7054215f46f391f1105216d47899381014a35fa2d1c5a30a5a2fb22d1c65d08b22b7c2d18d6889a71ba4269468984661a22319c4e50c661122374c293190914b614294b289b313646198bb90a5a15dc643955723fd1a2614282ee8a5b2ee47418ca689b330cc374849f09b214b45c18b29099a15dc34484788dd3127c26c852d164d1b4614891ce8a5b30cc2968b7526062084368906519011b46981882308b252846df46899ffe208a2fbce711b8d14b63448c3308da36cc6db92a31b6215ac8d788231052208443688090a5a2b7c01f8f89107e17da296cd6908b244f41548f370a5a326a344ce711b69136624f8b21186613643448c7f2ce615dc2928459219a208c7b686d127aa16dc565909509a2330a368c459219a208c7268c8727161b2460e906f02be04848978aca8d932b4c8378cc48d13136461986892606208c726967321e200146438b1118b51a2622c8c3308da15f487884711b6e001441192a31c9a2c446b445338de24a4c2db44d99866136422c8e7115ca371c6da906f219a305c66944d980a22a02269ce711b85127e0bc8b20828b114431581451ca63da48c5966c883310640bc8c3325de20847139075165d10660bc8b0502f22c6c2368b2f25462c746198ebd236905e60bc8c330d92127c11a841914064bbc8f788211c4e3e745509221184910665018c4e846b136424f8c330a6618dc22984590afa47bc2388821102e106464093ab046a487c5e4423588a608d456844198afa116423888211012208c8f7865d15c22a2c25082350832134c5654533893e30cc22c8d4f0afa11c44108809102e4acc9d58ac5244232fa26cc49f186613645018c8089b3127c61984d90afa1a245f88dbb212e14ca344c689212e1b44168848120f91b46344909709024112344c4811b79136662884811aa1127e61986890dd2311c229911f0c42149432e84ef08b24bbc41188211db639343f98e2710123e748d48523093e06c4133913f0da2136442691090c791ba6aa78c848d1330cc3748c47169647bc22c857d08e2208c726823517e22a2c34481b104ce44fc5f2834724422f225a5cc330dd2311c8f784590afa11c4411882b155e2ee4229911f0c42553c5688e4d1db6116456581b104ce3cdc9d1863f227e0a84373834516964da45748aad07d6036c06c81888dd31ba4aa78c3320d60b44861907da4c22b92835d54f23de41162298ad115c91ba629286e89fbf1eac72680e09f9f18ac7e7453388a62b8c11187cf244204b42994689851252cc3448a8a96cf1f3c54c46e998a6553c62746c982f21ba46438e83190e2d9c3644df984b246648534c198afa20f25b3cc3323de2a642be91ff105220ac7898aaf004a114c2368bb925461f3c01f8c5b020204b496a8c688d93321c61986370d92114c2368c1915a22b12364c46d108e208c7268bb521e24a8c3644b3396664bba568c9b1276e1f3a374c17918662b4401d8b671962314c6fc91550dd137e66fc8c6296cf05e45688c33190e2d9c7ef915915313f7e01d8fdf208a0094ac9857d2ade59ea822cdf915953f7e69d8df9912643546f34b67986656bc6234aa7a2b22a9a599d0d51f392b466198b3316ce430c5f9846d254637e46e38453053204b43e7968115a137e622989b115492d9e6298b339866311c5b3828d21862a646fc9221197a2cca299cd6d1b76360c2998cd096cf2d9c540c46d08650f9e5408c6707ce31626fccbdb2d022fd2660ca812a5132f60128c8fa10200fc78a82c715e20c4c0fe8e1700d12d9e22989b096673d8478a9083258d2a0e3a1894a94f31ad4b03487790de33b233cd24523d10e2e66093d1197905e66198a8302f2)))) (q (q (ReplayFast.packedGroup 6 0x30cc11c84590446070c22c90cd104220242fd857700520a1403d84451f1e040420b923f0082524c6c345e18bc22dd401e45e18c1600f42f08c33133218dc32f868917b62d2c26690948d131164069805127aa1a2414792de8d132f94364862521a631c232fc8471042202422c80812312148c15085db0d9e15e4a49867118b21114a09460b807a182c32f89431909197e305803d13321164a498c6902423e3a305c03d16ea01ac20b85e1107e08e22f0c99919b22ee42d2c57918b50e2e04e80fe82ef429cb1d4057899a157491d9176807b31fc02b817908b211b401e8c47071617ec0bb8c330aee433441188251dbe40bc9518a8b22b2506c8cd8bf31ede2f920bbc057040e05e201ec05702f211641c58c4702ee00941038c33219a208c01e85a50bc235bc84a94b1099a3ffc6b845e18aee0094642962f0cbd169622c85771ff500f622c90cd10523c4c0bc8bdb042200f49298bf32c5e2f920bbcc4702f211640bb8cd9186643344128edf205e2a621c5c05702f201ac20b8239040f33645dc405782f201ac20b8057186608e4103838b1b6a115430586890bc21692344cd691c9636da305c06b082e015c11c820718660e2c6da8455007605e4819903919410e2e01d9115190e182c01d9115207205e41c591ef190a1154819915915c1182e22c90cd1042389c01d9115010258d422c90cd1042389c01d903902f21a2422a90331f7635aa1c5c03b207205e46298455071517866538e411099169601d9039222a356c8198d5e8a672a9c658438b98aa314c8198c4e840f01ac20b8057047230cc1038c7f108e208c76d8f6d02f215dc1c58c470b7214cc54c84cfa83631a21c5c57708b23fec2678c4287133fec622420780d6105c02b83890471015e02b8e83190d015e02b8c47040e0e2c0bc811b15be5524a0d84452b2a3fb46d8889525290e2e0bc8a992cc25522103cc7f0cba178202bcc5b0af2015c10392ad188d081e34481792b2e5504565405780ae0e2c6318057040e317a1c5c0510716081c781438ba5523532103c0510c15015e02b84550d11015e04081792a922a7c02b8aa482f3307464d85a502f22a041038171184d0e268628c4682f3326c2298389071616943c1897d02e2114c035841702f2211c4118edb15e60094111807b04b259a45da4af382e2105c0358179108e208c76d8a93142318941338e1887131e0c2d2838b0712326c2298459152a2edc01f87cf020204b462c857d08e2208c04787ab1c9a04eca8d47839666169661985a519360e2c31b838908b2316c7ab800f1772490c6eb8c8109ae321c57992e88b4b326c619812918160e2c31b845308b22a048aa8f5700fa007412c8a990f0632042c38bd10b4a33943738edb27ae321a2d2c12908a616923c1c03b0c6e116426b8fd715e61e722d2d12d0b4a3dc45e8438b9e222a04508838b1936114c6558aa5004a088c3e7830f00f62f0c0808c7504b21e0a655c46d19564a8c5e14cab88b23e743ce879f1c4e1eac76f880d104240bc91f8f7318a632c4659925d0b4a31d49f58caa9e2311b450885fb150245649b94a818712316a508cc9b0716284420b817100d6081c24f4a11871605c420b806b093e0e247388d6e8717326c20b8c3318162a0201ec45908e6208440488290efa3c4c41187c304e600f21c4c459071611cc4148f1310463eb47268edb1ed2326c5088c1d24ba00a46198c6907c64f9c082820904ee38e41a385b5227e3c441c44a119ed2105c035817908da37d47b4841700d605e422c838b08e6208440488290efa3c4c41187c31866326c22989b11422311a1c5cb7507163da4613c05108da105c0358df502f1218609687ce87170e2c4308e71184d0e2e4308aad19a600947b4841700d605e461982d11936114cac98f89179200fc3e7954d020233141c5856b197a333a1c5c479105220ac7898aaf07c64b541c54f898076392c81c8ccf2a9e3352430cf891ed2326c5ba8a991772114c3e7812d1362096420b806b02f20b4422c82992a9a311c4308c869f133da45998c329ed3326c6058f6900523d5a7b4c4592cee11ca41fc5fb107d3c0e55292a918a5284612c803c8bbb17745084c9b98fe266664d8999186630742688459219a2bcc4114999983a266464d84591e0648647218c849e0711646238c85283e178454c8025244a390e22b8c688bc3321c0b890c519063f842f08bb8993730744cc845512fa266464d846d22b2105c6fac5fb08693296623826318d1326e4cc828d08aa01ac20b82392aaa311c6348263068e13644738c871cfe448a60bc09b27592d2e22c8b4a977f049c781499993323074423882308b213447388af29697318c79b8b259046211a579cf37190926664cc8b2515e61164642941918392bce60e802508b21154970807b04b2456c4108c6915e62ee2592cc5b08b22a648ad88251dbe390c6234ad1aa82316a4d0d5eb22ed2666af88fbb18b5250e22a897c9227009422a92e1026601e2426cca522b22a7a3c1c13d1f3a0d1c7ef879c8d1f3c4c2b5955c81c304f41a3810501c1182e03584170472015c54c8c5b2aaa33646238c1d18d2096c7218af30f09134ea67931e80af015c22c8a8b17b6244c5eb405782e22a64741805709a635c22efca8b218a2f5a1c6c38d24a5070ea498be4807b16e422c821123f6181c0e1860b05c2) (ReplayFast.packedGroup 6 0x16c4246801a88ff559c2ce43c7abc213b433f85d4873b1b4c3ad871686571d6c89042c18e3e3fb2126c3e50dde15c43598f4b0b861d5a124c139116a582c45d4235ab5a19c210dcac318b1081e01f8f151ec200943e782c101d604cc80e81510b62006c246809e83e340cc39b815d2b9e070e00a80f6836f2c7412d8b1a81af0c5c74a87ca814700f463e40978522393a03fc10b152100f6552894300fe518c552803d00fe116423989431e9e376400f803508b2208c41088251c4e202476f8d81211244f4736805503e2028c1e3832b049a09243f9877908fe035c04b403d928601fc00f90db00fe250c01e8dd91e9e070c1038a6308b211cc12c88251dbe01fc01a8943003e015405e8e6d041204040db883f007a589c10d8c33177250240a580110032068c201900e843737d44a142078386321403f89431e9e09640db883f08a2546411a807f0b46320a0e1cc5b00fe40144a141b7928601fc0db8207038636d2103c39d00fe06dc41f820712864aec6198287003e42d41348d7f07fa2132103c39d00fe06dc4a182071ad106de0db894300fe32140e1c26d216906de0e182d112860e7403f81b708b2007c41f81bd0b96321c6f4958f043613cc7ff45cba17a0e764a181c300fe007c1ce8bed0b96211c6da88491666522c6db4b339b26052c75b48478b960e745f6807f038620fc143934f016a36cc88b8db68b97250c03f90ef18650e765dc8943038601fc0db839d08b243dc619801f006a00f42e588251dbe42d402a80bd14c60ff471a8eb68b97042c080847122ee15646ad83fd21c206a40a58cce873b2ee441f81c3050e01fc05a839d0b47445c643439d9286070c03f883f08b243dc619934f190509d61ce85548387250c22c807f18b6007c12f90b0836f21244a1407f9532105c0db8c3304ea01fc4a1803d2b2a320442381012c4e356c0e18c7e836f09d403f8943036e31a4a5d963680ff20fc03f8283045632ac01e8943036e01fc2d181710fce222c2708275166641ec2e58c868b4720fc03f82830456168c655d2fb18652c961158f26908f250c0db85a31866211c634828100e22a963c88b24908f01fca3c883e8b4709d44a181b704da54ea13acaa500fd07fe96c806c82f707fc2fc407f98b601fc0bd81b680ff316c03f81b712861164a038001177200fc7958caa80ff01fc13a8101007a1f9c5dc8943036e09e422c9407108e001400088231c9a168c0af8caba83a32022d1d37f068a44fa13ac03d111606dc41f8bb918fe32ac01f8f2b0c46168c640407f836e250c22c807f18b506de6428417107e09d432e81b704ea250c22c8c5b0f33097caaf41e9a02a11220dbc1b70446320c6f48bb8836f0a1c111822b004e1724aad95a703d217bc4298ea7036e0bb42fc82cf0c3e0c4435094d50d8109d613a8c850f32321c6af883f0c560a1c939894319ce30cc6fac10f18d1357e41f894319ce1fea3cccc87107e357c143862b24e61e646738c33007640e4aa78c808f33088c4a184590f322f926afcaa5107e339c63f8c330c56584c7164afba5fe024213acc8504ea2bea653c2a700c52bee6428c5b1666329c040894315f639bc12f8063108d2bee4a18afb1f96356e08a8c6895f720fc2e4823312860a4457d965522060eac1cb8eb71f95329e6538d5a84eb316caa08943107e116413a8d5b986620fc655ccab190d09d66ad8c6904ea52126adcc870c5618a4658c5cd0b8a57da3ccc2690f3132aea238bb8994f250c42388230f22316c3d88c7e8cb3114497645cb907e08b46e6845908e620847139089027652a409285cb2c8d18a6148865889ab13543144c9b88a23f3a629c11d069e03ea613c011236114b6317852c9787189c9c84bb58d8a349a5ccc48909552c1e12d82dd05422c1c04a4b6784b60b725a5d3ab16692cce23684170861241612d890495e716e4568c8231db64a6a553d12b21b12a961118bb8953f097c69d4a81acca208a527c4df089126662cb8938907f20fc4a1c03d164113ce2798470907f20fc623484f8516453a426c45908e648a441082091c4e43fc1764225844a08dc825483f804642ca3fac59328051e8e95294268f072fcc80e8dbc8eff008c2b792768d93008c9d4460b893a459a2efc01f280d128e08a94d8893f4b64812441984e2008c151c5752ac5085e7aa879a840f007c22c8b99108e42c441082d3149d05e696c911c80ff09e43cc403d807a01fc0bc8029040d05e60bc8216846b1c448914179807a048c0bc4217882e01ac10b849f046a01fc01e84530f9e11b495185de846b00f40bc84e108a61dfc09d915101f1085e03f803d02f23d5c008845322aa13847b24207850a496c0bc407f98b600f40bc9221007a05e40918453168601fc568817900d6105c103883f083101fe01e8179024608d4014807f04b2114c814925d0cba13843058cd9186611243108b6718d2321410b8847043220a478993e6842f00f40bc812308a6116420b8b6718d2321442383e310522084041911321723c4c40482a3054a3814170913d109e085c25187f48d13208c32fcedb27c508d601e817924422b4401e817908da105c3058cd91bea08d2305cad1177117863d182a72b2108e6a759030838745342c3814f226e02ccadf404182363e3a01ecc7f0c1617848ac8c850c16178401e8f8f00d6105c4cc941b0236)) (q (ReplayFast.packedGroup 6 0x6de09e81411849042663e8bb9057204240129159085a07fc0db960d2b26553c442849f1ada33446c18dbb13f604142b588870f6e4e6224fd54f004a564cb06849f16e2333c34787b4893f553c01295932c1a45646b58c59093e330a442c45f19f2345c67e8d051a2a08441378cab153d06de08482b9085a07fc61981b71b6615dc4d6888519a126b62bb842d22b235b422a8a91206636ec6c1814102262bbc3de88271c5906de0ff8109186606dc5488c7f0b9715dc4428c1c836f07fc0848c330c56115422484cb22b206dc467845f1bce208c41488210f563c4c71385cb0f6a04f44d680de8f6b32fc3da8cc48b9759fc6b444f39e9243320dbc10908aa40cc0ff8c3322b213cc4158aaf036e35346a78d430b9634ea0dbc10922b207fc61984550c5606dc22444f39c5a46bc6d841b788aa40cc9b88479105220847898e27102e06dc63887b51ad506de22f84cb028245ec29c82a10e3e427a084cc2d0212365c0ff81b71aee2f6c5e78b5f17ad06de6cb8c2d021258340ff8bb317ae2f245f281b72a4a008c08187970f1e15f41a38e571c4613ca616c109160926b600390ce8213365caa7810882d7001c71441099b2e05ac084845f2c1a3ce436489ad1aee35ac661959b18593ce622f8d4f197e0504616d1af020645024d6d60d297606de01195fb2a1e01b20b5c2b9085a2cac6cb816b0212583422f8b5d166a04f44d68b6f1aee2dac0db8211153d26b609e810504c60d1c7ef879d0f7245eca7b82a1268a2e120b5cd97021205ac15c8d97085a35dc4d6416bac1a2cd45be849f16dd042622f810903fe33e479c8d972c1a07fc60a80230d923d2c0b5806d185a1e447b54f4b83fe3da2616d60d182a34747d88d04821307fc6168f391b2e58340ff8c1508be1b247a5810918623da66bb8cfc9e97008c036878f110e345279cc1ff1631365e6cb8bed1e963da479c8d9717ae008c87991110f2e1e4421e8e5710463dcc5fb93450542595a7b4cd9716153d2e6cb81ff179d3ce66cb81ff16162f3c5eb8bed17de3a0e011845b2221365e6cb845f1d062dec6a680230afa49da741cd971642117ca7691109cdf41a42134d9783fe33e468981ff16921dfe22f877e994f09ec77445cb8aee172a5dfc31308152dc62be8479027a0a9c8be882096bf15f443e4a91804a58ba503c0a31ac90e36108838c89e75374774449f820a221c503424d849a2d7c1348d44849b09945b841ff83fe1154012807b04b21f3c0808bbf1816565c8ac82b9085a127c6238c5b049a33346bf8db31b7239bc1088f4b28921f62126cc8318d20934644449f8c5611242168045093e138c2c687271e0657e40c78f390aa9127e3158449078e194437b84f309da122442f42b9814631ea0ffcc7d1772127c0ff960d085a0ae46bb8ca7261a117c741961b1a762a4465f4ca79aee4c344d64a91a2f2208471382a7203d26b65be8b5d16fe2dac2b182111ed211e215cc49f03fe0ae4b06842d194e553c4d6845f1d062a44a328d43197e365c6aa4e839ad61b246a74ca7935a2d745bf8b3516d60844653954f16f9329e22f8143153f0a9c85442b9893e07fcaa7960d085a0ae4a8f9627164201b43c8882322f20fce7b18dc08573326c2c9870508120ae43bb831506171a7436142b99936164c382840907e61ddc0b7869d12ea3afa0ffcb2103fe0c2c15c8bed17ae2f6c2b7887d9eba409215cc2b9093d19b642f831c86172c840ff849f0572117c741830b04ca2a7a185cfcb1a76329c96b42b9885a0a2c42792fb1e4e0ae4712887d0cda0a2c97d83fd061626042cb81ab092a02dcabb4fb1ac9a4d126cbc1091b2d07fe0ff8b209edf15bc7ae4e839a9a1b246b441ff977253b4623845f03fe35fc13d90b083ff356c0ff4e458a96109a126c211049929967898fb08cdb18aca3b8153095217b4336855708864d94386884c86170a2c79392fb239e0c2c741449f9ede127c0518a6516ee2fa46a48d65004640943c888231c8a45e46cd4e4588a218ac7228cc9054e038c9868d7c9b2f117c2b48887218d127e051849f1b2d322e14b8652893f028c5328b7717d235246cc849f1ac929960518c8b1b2e18ac228911f269629945918d492a4a54446cd4fcfaa9e366a7e5c45f26d5322e0518c8b164635247e1c02304ca01bc3c8882317d24b5c6cc4fad84e2558a7cec2652cc53e2618a84ac9edf028c6454e6584223992220c8230f2220847138e4d088201ba7b4c8291e26096c9264f6580463d56132900697fb04344d04a6588b6117c5fe43f3857a1ca41f98a649e4f0af41f882f09e230a1c05a4f038b1a18ac3cd87272bf2080c97e82c49d4718ac84784489d070ff414594d50e0e4c6498d93669ca34c6406b873713c5390620085969c0b1c1c9f641f583ea08fa599c291263918a63148451023e138459986509beb138408f903699971d5c07f4847807600f46658add108e369a6c0c4e31b0137a6392876c9b0318cc75a8e4e9abf302caa64cb1852a49ca655c1411d452cce38586f9296a40c2561cfeb02892a966588c9a95230a5cab245038216140a4a1c15914fd22d63098972909b18cc7284207a962244c0128bbf08aa081c7294849804640d2423c01f02e920fe01194e88eaf225484f45e1824e409a2e5c141242d170e2f091be8b470a9c12d924e878f4c641e344f389da) (q (ReplayFast.packedGroup 6 0x394c27380bb021224cc0dc8fe30dfe1a9cad58241100a046c2ce81bf1c02065468e41bf920223740df8934837317b42d981b904690abe03784551ca6139c05d81090c560c8c157864b00261bfc35385c70c173fdc2f482c3100657e22e3c2411009004e7f185ed0b66004c03c42af80de1154729832304b218ac05d81091266093c57b82af15fe265a191c0eb10e90abe27385b500420abc8bb88230f86320c10a92bd03fd0abe6bc89968177042454c806f204e0404010806f0c5611541468e5326ca1b5432a86a30e2e3a8c3738ff909960abc2768489090a171c7fb85e905420af4afc8617065602ec1918bec8b8f01bc22a8e530c560a349b286d50caa1a8c38b8ea31ff21b9c15783c6817702ec8c943238ade140472d882722ee2fba157c62b09d23f8c75a85a70ce20a84157845f005e021c3ce879f1eda3b7c72c8dbb264e36ca157cbed00ae2fba156c3db224102861af802f004206c41328f4f0f2e1e3c3c98fb90f8e1de476f82a1055e0ab484982650362008477a81c100a60c8c0508696849f171c2e0864d028b3f8c729406f80de31f205ac7931dbe42da037c0a300de182c624406f821202d40518adb016a093c037862b028a02d4084887d110a2b2c5458e6515c52216011806f016a04246bb954f298a401c570487d80de02d408492352a9e2a8422d86c9152902d630580a3016a2c8a305c06f0c56051424fc109087109361328f4e816b02d403780a3093e116c12686c91ac9093622d80211aee0934b31449f816a01bc0518fce816b182c037862b016a05162f495f90f9618ac2288449111e462c64d40b580de02d443e954f04ca08547a78145093e1e4422f85b51046326c7b18c1290fb553c6dd40b58c1602d23f1c265028b008485840b584ca01bc05a81452a9e35e47a7849f0f2216d44118c9b07e502d605a860b88b600847ce40b5a46a553c05a449f9c363f9a05acd7718e257ec3c8882322ea2fba037c10900de2a4c0378c4d00de2c6c03780a3189202d4037801f1a7615bc7ae91e2816b01bc91a801f0ade2f5c22f92d71dd2208441282591c4e3b7ca61406f821201bc56f849f1eca02d21e4c45b111a11c205ac49f00de02d41e492ad1b6200bc7f48d690c1636cc2f495f90e4e3c2a305c45f0046469c7748821104a3bec12c827b1c4e3b7c6c790b7054208247fb82ed1a660ff46ca43c980de02d4084860b079217ec10a877f8482237a1e4c109016a127c037860b17da36c489382a107923d3c3cb8f130efe156478580230e4e57e49d085e919e22bfc6ba80e305b636541ee87070ee51dfe30587e310fa2f7a305d23517d901be24f877f0c1601bc0848a848c17182c08485fb0871182e2b780b500de127c3058bc1105b008cb0e460b8c163fda3f1c60b224d01be24f80b50ade449c1508265004601bc3cb8e571eb210f47744693821613443f1460b854213ce01181b104ca3d3c77484f30f2d127e593882d099a157422d8693016a127c02591771042205c59585e90c1657e2416c56f016a127c1278109105a22147a08b7c910b22141078b6a910b042443a8b930096221446e84390b3217a42a395f8910b0424120823d067a17a4afc84270a9a2d3c2cc9544905b4c4421c460b8c16109a3dac49d0a691a4e2b7849f016a093c10a9235224e0a8458e847910523c4c5b344f3887a3e1a24fc0b5049e18ac585845f005e4ab45bf8f4307770a84aa5424f821229da05ac0b50146323205ac109049e0eec05a856f014621f46b240b5816a127c0518d9b215a4d1c1328c331b463d3c7728f72816b008c22d855d1dd2096405a449f81462a6a127c0a31646028c7e14207805e39620ffc82d1cb1042663e81090446081c0ff81092cba127c279960d2a9e2d7465f8d4f08b6093c67c8103235e15ac442424fac1a00fc111824e89e7353434987b509e633e23d8c7910f612216992882300061eac82747b5a03a3d846a7813b16ba353465f845b0aba097c085932500063b12349d14519f23534279c6930f622d7224fc0a303fe3122127d1331ec213cc80d41ff8212088c0ff82079abe081a0ffcb21049e042415c81ff16be127a349c7911f01127e21682231ada008c11186932a9e35a4879879110463dcc63393450542127a349cd6b198642ec8bc468f980a023a279d53509be152c1ae84f2849f2c8401181ff0212093c80e954f182a344c7b794aa849f2c8415c81090d261ed481282710f2e395c347842d1a2e10b401f82231ec2406c0488db3054206c41279535068a152c27947b59642042401182231eaa35aa349cb210572042427f90250f22208c347842d22ee36ea347d3931e6113fe1118c5a89e754d426e84510c56460c8018fdd0ca2448c355829707f252021ddc0a3164507fe0ff81092c1a088c05183bb02be024c1508c7b085a320c24fc49f0422096c798890505ba2dec21e84f2893f35a45b581110046099403691110f2e10f49ed43bb83fe0424b06803f0446127c21683bb16fe36ec7418db28777583406986370d1e08443da8023204a09c43cb87950f2239847898e571cb6208c1709377235e36c42bb811125b610ec21e8fa309fe06c434983bb04a91ed6b06868f042218ac5bd8b7d0aee116c2669177105220847898817160d1a3e6b58d691d062daa24fd60d01462ddc6cd8e831b3107fe08491451865) (ReplayFast.packedGroup 6 0x1dbc6ac872910be389217cd4470eae0b9e74c88c683f745cc3bb87730d421ca43928c272a0d0696315814d0026069437f86f70872009c0228069045e087c24a8a2b288e08d421182e70d4e07ec75c875d213d0b9e1178ea5008a009cab881370c9e440c0f686870032123a0fdc6ff0c561a9c0d68eb90eb6427a0d2c62b029a004c8b9865304b210e4013804500d208bc10f81d50392074c17c9447046a091c17381ab034a0fd40fd93bd026d0b9e3158013045e087c11a82471e06156417381a3020204dc076832d11810b9e3b182e6848f0af412342f98026074c0e48027043e08bc3158963027223f447f865b0cf607c417c96070ec20f2c33942f98e7a004c0de863705f123fe3bb876d0e52581a47ec62b196e166451d8727086923463b987770e522c32327c62b0c9e23440ea438baae218ac7f1868703e20e2a3f6c7ed1655238e31586ff0dee3f8c0f894b691c311e463648d181de1122401cdfb01fe22540f8867306a20b123abc0270c5648743ab8c27275a0af440180fa8eaf03e407e8dfb1d721d5a1a9c895250a0d4a460cc6d18e2116c23888230f2201c45b748bb81f603f40ad93ad184d223e29589bc911b26bc4d289ab06ce269a443c911129a0d9c48e488591c62304470487d87b65902413c4e527a50de60ae95ce86d30de41b491aa86f323f41ba890686db0db45188a3e86db209c1bc836d1469209e51483671459201615e945710070d440f841cd839a194a301c60311bd1fde98a92990a9a57fa3efd5ff058a19ca196c8ff065a0d9c1bc88fc8f8f1ddc3928fd28d4f06940d18769073a1a9a3bcc3f5274e0f3c84f46a7a74e19ca17cc8bb117a232c45f89af0d960be224cc2bd0e6210d215ec3db07ae19ca0fdc2e9080e3c6c0fd9630829b004c15e8139029a004c14386a70932194a305cfe301f10e0e115860a829b258c0a6838318d91b6636a8ea08d4f1a9c74f91cb1d491a5e393858d0ee905360a685a39d3204dc4634377932e50ec4e7432392a6261c261898c829b18ac00982872ae20c8c81984e71456053c0a685cd06ee2c3c39684358cde108c2ab4377829e139c07c9457112a07c42948351033e168c17a414d829a0ddc21a460b804e51ca2e3c363140a351c5178369147116ce468878e86ef0a1c18883771d4a07643294435850e194c8818ea7086a0bd22d1c2292076384a191c01306460af6673843883cb208c41087911c4e4654000802f00da29ea0a6c1e5050e194c88181e7086a0af40a68cca886b47d436c87f683cb0a1c0088019013202740f281ed241a08a48fa94b9168d0c8e0098139064612641438653086a3a941148ff089330a1c2e681d91d3e0bd221ad0e50ca50c8e09c896306460e0e0098287116e168c45d838306d2232c36c88bc86ef0af4305436387ba0d8c50243238646004c1438c71086a171c5698045045604e424c86a10b6651f41998ff106ed16ce09c8963092a16644db89bf0986255a24cc013004e08ac31582872ae248540f381e50b9a00647f1844901fa03e481b93a507a61a0c18e9315093202ac2d9460ba13e0f3c17645c780a210e22d1c2bd213e0f3c178449f8202116c09d8471104620843c88e271bb238ac58444358ad615746844377a0a63a9432943239e22004a0cace011a6d042674783b880df0a9c0178469216e3bc4043401398fa004c0378481021210d403780132a9e115472984dd093e0654a8a8c9a81cb097407242018dc60d52009c013188d043610886068027004c086806f052a127c22a862b1b021122086c06f0026080408642af805e168a100c29508aa393cac281b98c56394c30795a8821b04340848434821b01bc0868012832b18ac2f495a8821b11547299585052a18ac72791232b521c342f485ed0ba902ee1f28f4c8027028c63d8109017601bc22a8013206606e4100819515a611548198e5309962b7c56582af04de043410887df15d104365478ab7160604348fb41b9821201bc00984551ca640cc02583770871004e08480bb00de004c0dc8201048206542e3860b04de4cac191460b959a2aa45438bfd159d171e5448c7118b22aac10d845f0286096c54f420188aa394c31582008373004c05d806f093e115472984e909d618ac2f495a91d6a06e44994323951e2c040728ab683e32254942835483731bfc0dc8fe28027004c03784551ca6012c1bb849e802701bc084843908aa394c27484eb0c563fdc2f48eb50586440c49995f906aa0c8c0f884551ca60c8c315864b0dfe004a157c62b08aa394c2718633268a1c9c33795ff0bda0b1434383cb0dfe1dbc34e8932832b0abc0ca80bb00de1154729862b093e08067fb85e906ee080411a45b38b32544a157c109017601bc22a8e53032a012c15783778bd257e421386dd20450abe12082ae849f08d40dfc31b095a217a0cac06f0212115472984eb09d2093c03780bb032a18ac22a8e5309ce24cc881825906ee06e47f186ff2b5606fc6348c7f18b61f7c64443778c5601bc499810108aa394c27380bb0212336400986ff0d4e182c2ce8411048216cc10a89ef13ee279c1bb8d0a8b671044630820f0b66380c76a8d948b6731cc69c8d0d13ca0ddc4f641958c5601bc22a8e5309d213ac08481950caa093e75a8438832b02ec0848195049e2bdc157c8df037f54ac10a8d6c832b0abc037862b08aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c05c8291015e560c074859d2ae210e42e68027028a18ac73481d105ce0c641e486fb241a1f2c72987b3090a0c221e4c01301720a44057912286a31674184c0cb12e50b9e00995710b9a05140e88291008a18ac17386fb26264834aff831d01360d744d89053262d0b9e184801283a30a4418882ff03a21bec1ae83af1ce204c2074c0af05ce03a2184c29122450b9e00982498c56196c22440e9817202bc21c80e90026339ca2383ef052218ac23f865681d3004c05c8291015e560c2cb80e883a30a441d8835d0dc6394a074c01301720a4405784390c56195c37d80e903960d42074c0b9015e004c148958308723c142e680e90d7e511c6739571028a0744ab98e530e3e132c37283c883a31d1c63340e99cd20532057c0130b9a10e405c862b0886192405780e903a232dc2d087272bfe0b9c361824907fe10d482f8eb885cf02bc21c80e9002602e42218649004e07442d085cd07f60b9c12441d18b9a011401382912ae218ac0e892310186066403484351c264eb4396965283a301140e881d91c260ec41dc8193086a126460b8e8683a3011401380690932065c71284350a86217a0a6c22f05fe0fe4062834281d310e405786490026173405c862b029a074436180e924620c247878412861302e421c80af002605340e8844304560c221c1c4a90136561a074c0130c92115422185cd052255c418481d901d10c26022802700d2032c123c4a92385074600980b9087202bc0a68027008a192422a85cd052255c411782ff0f1203a61dc83b1092a03a4098852923a63a1a0a6c4431c0a339c4a185d31cd21cb490684a510be154471281d102a64eb418e83f9068502be05c8247015e39042cc40af802617343b084390d8618ac1239231004e19242218763015e104c3b683090e4a1d32057c013017210e43b0824707fe3c1411187630b9a1b0c0138455088655c424a83832c56385c0658019015e053407c8879097d0e0e009838308711d8e00985cd0ec202e421c86c30c56091c918829108023c143abc7570187030c03092151c491d8612380b906760fec1fc83391e0a16743abc4950ce7297452884c312fd091e0098439004e192422185cd0ce61b0c12385970ede0c2439287290e9b125400c81b5241a410418e4247802602e421c80450c92115414882470e9a076470983b1077203b4098474d8026173433980b90d8619243bb8f0529a60a443a686e518cd1d3600980b905220bd2123c0130b9a19cc05c84390d8619243bb8f0529a601143158ce718ce1d1c7098d59084e019c12381aa8e8f0a44372467388720114009867327fa1662339c0130872192401385cd0ce60b9c3bb46e59486284c16c89f68ce7004c21c867301720a4432482ff07620c4422a862b0fde1f7ca2380e910e919ce05c91cd002519b6329870d19f5196e27189d68c9f0cdc599464d9d2e26040f341d185fe07440f18f7e8ba7110c31595ff0a5219cc8558eb88b030864641456190f223121e4cd672b360f246b543e187c2525cab98751129d11fe98987de85ab0b542c08d390ad234c216ac2d51b490e4e74b8ed303cd0c263928729241a40ec00d809b091619b2169c8df11de0b4c47d42f98ac215ac6b942e98846123a0d2c94712961cfc4a4419594c2297c3a18a42829b04c41c994568173004c73880b881f7065464f40b981f6004c2e68439004e0b9c022814d0c56069474f923105d24ff420680b90342009c2e682e71c4a11fc90a40b980260114013806903964eb49de81371d32125405c88c2834b03ec21c814d034a28aa173c975008a174c03441a5808a004c01385cd2ae218aca2393fd0612193c0d28137031e0514221864d00ce0be20d2c64f00ce193c00985cd008a4ff418495710c56069490a81d31c4a2014173464f802601149fe80270b9a55c43158069043e072c3278137028a4ef47f18e130c920c7458780ed0dc9193e01381a3057a3df49d6447f839e19343258de906a30114013801b1032394a17cc1d310050ba6013840b1f1a4cc2124c7772cb21dba0fdc91b121e0d9c4a441ed92362a0c4a441d380224e720d2c5cd2ae219340a282e681f710e40228013004e069431580fb0d4207ec75283090ca619ec0e981ed03e201a43018139033a066c65794d30cb6221c3a5894883f7009c117833300d107b635081d305f103ee21c8013004e06940a6862b01f6194c88181ed0032092409c8137288e07ec40142498ca6440c81882e681f7004c21c8027008a06940a6862b0e8e08bc0e4824901f604dc32793bd0d8a196c1a8832c849310443bc82e881f70b9c00981c9045e082401395710c564ef49d68351057a03ec89b84431fc6194434d874d0dbe4c144b1847f049222fc45e8361111d1d3663c89cd2a4d1d1e12c80130872009c02281a5029a01a40f581b512f228ac7128603018a1fb46578779118e1b7cb1487311e0a0e0446046f7917e23243a388cc8dbf246c4a3874712951a9e538832d18f1196e63c83f59292251c3a6891a8717273463c435183e21b7c1a895ff06390be630187ed118d07ee31582bd029e052c89095ff1d7219ca0d2c1a50872019c21c8013004e069451580c303f63c6c03093c883f706940098a2b05f204dc0ce818f03f61bfc37b838a85f3004c21c814d034a28acab882f911c60b9a17cc04522e61ff417c86a1039a) (ReplayFast.packedGroup 6 0xe0c38880131d560d447539441048e0d3428b820518e2252c3908c7686a3091c36f40c380c2004c061955b06a23a9c14385c90e2208b4429848686a301840618287045a556c0098ea705da537c752801300c20a1c06185c92ab63a9c249822d1fe2214c8818e330df654741cb83511b46091c30f85e70846561c3434351807a0d445cd449381860a1c2e4801300c23aac12381ea86a32fac4238da481870a1c1a880c30871121e17694df25f1120638886f91bea39fa061c0c30861092e47d88ef0496243a1c7ceab071d11fe75994e51d2510d66f7855f1bed07ae78285972ae5018603095a7086a319c00982c903d510d600980610b920e0c228865121fa111c0f684351292252c39f8741128e1dac49c43f18c3a076216bcc6703d7372c15488fa83b3237c48d82d711f501861c18061025240a2030c061086103a6228844701d101860ec81eb07e2004c1c1847f08720c7c2288045004e4ff42068319090201a40cd81a100c21474a738e7d084d12060eb81c90ca2006ca7193fe88ff0c7c00984510ca64d9432b85c51cd618bc21a83c3084e011421c44358a32067c29043f188620a1c0f5843901870fc402280c31bbd07ae0f5835107f7004c1fd42b385663d3a1fdcdaf18ce372c5c292070f3107ae1fa8431002607ac21c4351850e0d421e4caed27f90e3e2cb834c87073c144cc4201840211220f5ce6913023a5c013804503d6105435e86c5084e19fc7c443538e721ccc188867b0d7d076621882910ca617349b2801306a61144939812b1976277480a862f0a3e121c96094f3059207641fc83ef0332541c81d835d20a60eda0ecc3b914e207641698c6686a70a4432985cd06a629541f78f050b2e1d5c21c435386a60a4432985cd0b8a004c35e8f050b2e534c6338439008a1d1c70693ff1c250d4e14883fd06a3483c21c434d9272251c3a2894a86934fbc1a9432b89022b0a0bbc2d102ed0c0e734864c812f172404b42e9a45a004a16ac5c11f050ae639e8a0a830b18940c2429386364d8a13ac2670f5d093e73a80ae848f3fcc71e823103cd088633e86810e2d07ce0138e971d26411c1a0806883cb411c9fe41cd826e22320acc62b08aa21320a9c1572841051601f808f2ada009c18a80ad1efa0724670401380260ae2027c8f111e61cfc47a404d891a1a1a009c013009a013c2f495f90da618ac3e585c92ae20514a3b872703de187c7f9869b208e3e9c34341458c5617a43e595f90b923fdcab8912106561d643ae942d0f8e08c40f784a72c05013e026862b002617243288451088617a4afc9655112a1f2c149804f28ee1c9c0f7861f1fe6309c82384271cce03fc2d1404f809a18ac00985c90ca211448ec82591fee17a4afc9655112a569c3e582a1052610b4ab881450e4a053411a83130442013c42f861f1ab23b8c3af8dfb039a00741968e8518da31c422d85631dd228ac638845b08e206ac0d68101093e079453a414d8bd2012c2f584271ab2075430f86bb0d6e0c742538686828b17a43e587370d0619ec12785e90f96012c2f584271402356418a81d52ab103ee3568518809b004c02684510c5655c47ee844901d3137c26e920d0ca102e629588e110461e445b7962700e102be91887de809b004c31580b90872009c05786d1009a03a407d864f029a08ac0a2414d852218ac0f38ff11d4e0e3c24a932d104e41543d340fb80261b442d0957101f61cc4174814d0d0e12942a7414d85220c0c38683b107a60d2207dc0130da2168407d822f052217bcab8831d0ca61c3437d868709c60e0a07dc013004e0a4402295711666079c181806901963b5c2548275048d03a600980b9015e1b4402680fb0b3a10e4074814d0632054c49d8067258612b4241867282a705341888319009a10e40228013004e4f1a0a6c0e9002602e405786d1009a03ec2ce8439052217bcab886370cba053411593ad02a6194c38686fb0d0e026c881958682a701140de80b7084640b449b893b126a23e40f985fd0d1a16f20a6c013017202bc368804d01f6167421c8027052217bc02295711666079c7f8831d060625bc03480ab0ca60eac305856081d3004c05c8291015e1b44326404d802610e405c8291015e17bc368957101d21254326814d05aa0564712831d02a6013404d866c82b31cc40ac82e90d0e1294a6442e98c561bec1a6882681d303a40098439015e02e414883ef0da21f5c00985ef1c4a125478285970ce503a600980b9015e1b442cb80e885ab0c0c38686ae81d3004c05c80af0da20a4421c8ce705aa03a4a2385ef0c56125403381ab1d7225cc2118e670ced0b5600980e9017202bc3688980849328743a08a1e83a3283c4b240e9802602bc05c82910c5619542218013015e02e424a829103ce0c0c7f895710c5603a40e886fb0d0e0ba43e541d1802602bcad880b881d310e400980b9052202bc0228013004e17bc7128068815f004c057824901d10516918841281d3004c05c8291015e560c07485cd03a22954315814506320c441e783cb0cee1254211835081f70b5407d430986122fbc68a813d199d0c266558ea9179d051600980b9052202bcac185cd03a22954074859d028a3b3c20983391ca60b9c9068489090a25ca173c6830926267a0a2c01301720a44057958308723c142e681d101d21674ab8814522b228341d3856083a3)) (q (ReplayFast.packedGroup 6 0x7c8ea4397a562373a1c7c38f1b750516a00814511dd0e4e0049468871f16e46a7438788be38821c1c2a1041e1fa21c0c57917dd00de414803710410df62be95ec806f00dc789886d0d8d0dee13c932286eb166446b893886a70a6c47743519ec226c48419221028a05a21a6c7a513710c962b289388497092c64043078246114403e424b849631f216bd0fd0e661b74224424b814e1cf42cf8569127108ce025872108b615a441082330cce205c15085db1b1245a42134247a40e1e646df40a7814e32020f9d35f05164d42053c0a70e7a004c0f98739251207440aa8d89086508ce025856908ce1c8441488210cce21b440b85db19da109c21f87b483e74c2408b41eb868e28f20e8c7392512055461141958e7a266208cc84f05760adc8e68fa8822f004c64340a7814e369c053811703d606540e8872117ba1cf4009955518da0f940f992890232292a0f9ca2527e6286a0f5c19508ce1c84053873d16f22fac03082331a95074608b80a71acd06560ca80a7822e1cf4009806103a207ac0f98c0b2aaa31c46df80a707ca091c5ec8a8d04de083c1708f492235091e15595531592492c4e187da814f35045f080a7159d07ce0f5873d00c2004c6df81f30496303c1238bd8849707cc009811703d636fc15582c911f507ce08b8d6b03d7074439e80610ad2116c0f981eb1816555412582d7060e0f949fa8474860f2f543e08a8885af1c8422d8569055611d4414886d0c4e1992125c117176e045c39e806103a207ac0f9955518b2302c22d856908ea2084713824b1f662b020f5c1f303a21cf403081eb05ae555422d856908ea208c4148e4d1e260c1c1f293d0860f49645ea42d788aa5554155872108b60b5cae582ab1afe4a0c8bb8cc5104255247138f0915a50b5e2b48d4d1a8645dca0a926483d7045c0f58bda8497189c15888772c9507ae08b873d00c207440f98d3b08b615a423a88231c9a07ac124d64b18b107ae390856908aa1cf4009829513ba07aa0f9c1d10e7a018408b801318ca315422d95551b0e1b3cae541d18e7a018408b801303e609246b581d116262d9412d8e3f08ed074608b873d00c207440f98013049235ac1258bd9204a1e5c72b92588497117439e80130556353c1389025295e1e5c789924b05be14ac3a787110592288a124cd7b1ac22eac608857b049107ce39e8061022e004c2b4845b03e6092cb3e8117163a092c00981170e7a01840f9872108b608cc5ed424b8026045c39e806103e6310c58d845b0ad2593c23a41f388b615a46a981f30ad235c45c1824980463eb2123cebd221907ce5f194af1629074639e8061022e004c7fa920708ea208c3c881d11ad62df48128d4e83a33fd400981170e7a01840e8920708ea20a4436811700261b3c8a441d19ae22e0c5fa8db70832354a08bc73d00c2045c2f0902722b2046c0e88c6d189632640098c9d177a2a74233802f184206c431382631eb5074608b84550e7a004c14689dd204e178403081d103e631c413188ee83e7115439e8013051a2774813811b21d615a40f98569178a18dc29990d7028630a20e8cc45189e15a462a872114c2285c0cf8a4b03a20df45394117822e2c82053c02f014d07963908232832b004c64e411798fa004c08b82470e7a01841258013240e045c123873d00c215a40ca824903ca008c6538d86832b15a490382d70e4206541838be51dce57ea183c0230ad25494ab142d7a40e2b9c6a98d870042329a125cbef18e236fc6a7827b2bf61e5c72b8dfc8493354c0f2c72103c9091e39e8711269604ac14583fd26ce43f47f98a70832b350c5eb8ac5003e11cc992956310520e1c1bd86f2822f06545bc8195022e369a119c62705624024437866483cb091c4a54117832a1cf40308da51a96045c1188c6c832b065400981e50465074650b82f503a2292a119c24716fa4c245c141e5832a1cf40308013022e091c1198dbf08ba3fd46d88d4f1ab60792119d3090465091e39e93f30e663aac9448e2f0cf60fd476982f2846736dc6a98d87046357ec72e84a2822f065439e94db022d07461ba8307146506560e8873d00c2004c0ca41d18026481c7fa84751042389c0e88a7d16162e0c102c02f056246520e8c0130e7a01847fa920708ea208c3c888211c4e20fc0e841f38e4207ae2cb8a6083cb008c992419596f22b746a58beb109636b208bc117032a0ff40098eab03d507466a98bd71f6a2b120cac3fd0516045c009847e822f004c08b83f527e6069208bc7d70026018408b835303a2165c0ca41d185923fd421a8bdd14461d3c124411780260a2c1fe865326321ccc7348a7080c339c403040c3898a0742030c06101860fea05cc69b048e0e4a030c23300c208c405c81e500263aac0f98ea7288213bc0b8834d0a2e066446389471206243c4a0820511a61a3419281168467018411880c300260b243258481049508c603080b903ca004c1c741f38026018475580b90dbe079611881f3046638f47f981e483e73acc0f94231804e172432586191d263a5c1e4417d8c5a17e205cc0c300260b2416b806107061c440098eab06a209640be8ea728821d9c1a685170332511410280b882fb0d4421c806107061c44061801305923aac36f86a102fa07641188e3c82fb018406186470b920e0c3888c59140e05f43148e7f07010d4621c85c900c2) (q (ReplayFast.packedGroup 6 0xd4e2208b80854b0964181894683a3028c63e800b165a3544011857b295e3eb422d8782814731f400581d101460a94194c42d097d0a962bd84312bda138c58540a38016074415280a3085a2dda152cb5d0e7a2dfc068918d0549074663e803d04f2002c194835303a205145dc435384f20d4a194c38718f9074639e8be9203a511c6cd81d126123682152c6b308ee2604533400b801640741528bc7001631f41528c67203a0fec00982c906510fee2bc8cb287df56944a442a5854a004c005901d07730b2436788fa86530a9c47d42a5854a002c80e8bb8854b316c0058329181631f42c682a50af236d21c9c40118b10ca663e832907262cc463380132ca232d21c9cc5b1642002c1948c7d072610b4009901d077259445fa43b98b1a45d44118791190e0aacad98063000209640368101203229ac3838401077200e43bb439398fa12fc63e803d0652004c005901d1776117c3cc81a68653316c642800b18fa0ca480e83678af22c12194cc7d001640741c38bb885c32fa422f85a0859715bcb12416b87f20fbc18e400382163b14001816a854b15bc49c4247829e08e608e81a881ab20cc3ef400b80b6004c06a84552b2e1f3c0128c0b024e01ec12c8c7d18fe316c99c8c87183a31a431382a90015069e01e8c92829b008c95040d59642316c02d814d01aa31f40099207034e1fd412341a7807a368c36484e31aa9053606a8c7d00b6004c24a92070916249c43a84e3228a53b4b1088c7264a063c9f4412388be534206acc5b00b6004c06a8bef01a636fa06acc7d00b6004c2b18c872c9e11e2069c2ab08d6189c12f8d0110c61e742a740a9a14201c202dcc5b190a131464080d3029a03540918c7d034e497402d8d1d15d256d46aa405ba4ba00f422d805b186615ac8d78829104221b440b80a90c4a4d0c0fcd5b5197d02a692e8aad15b614ac29b804b093a109c2ed85e926fa2b9a02dc70924ba0d7c01e845b08a613bc27095c5289e4b9c2ac84751046393402d80a908921884130803d03d6116c2ac8475104a206c414886d092247b42da91bd0412083ca9580c109921ac430f85db0bd24df46a941ebab6a3522054cadb158a14ac92c8d2f15ce41749ec405b88ea209476f88291e26208c72687c31db62aec67c82730042083c0d891f127c60b8402d913f038216ec19480a8834f31f406a814d01a613146408123153200f4619856b235e20a44158f13155e31ec634816d87c602941508d8902761efa0a1c3931045048e09184b881ab13140a6845301a604a40b680d51686050c5748d55041e00f46d1816fa24e0a843f4414387f61dc206ac16d1902116c262814d03f207ac0a1835f025205c4229806b09de164c94091910e12100424084df09ba1dcc34f868702de1b3c164910f1f7a288c4d18a1913b21b2c06a416fa3221a7c229928109be1004384859324ba04a4394835d0766460419a81a70d8605bc8c2831b1d7107ae0fc816d1902116c0f5814399ae2fdc26b81430a4107ae0fc816d190213142c981eb0d9e0b242b18a2083d7164c1a4857917ca2f242b181ea83f305b4262814d08a6034c27081f924ba4a046aa8ae917ee09cc92841f982da034c640845b03f22ba45fb8c79005e09dc1b341f9898a08e40a6416d898a0534094845301a636bc5a191a307f60a620a6c0d3029a05b45a48af514f905b664080d318fa116ca03801f1531053663e8c8108b6034c26282cb03f20a940a68ae90bbe2e120a6c45b029a2cd426b9164829b1c242c984010ee61c7c095845b04f205b40a68c87183a439c4328bc2829b00f40a694c715b50a9609584e102964d6ca0483452c460a945748b850c4a00f46d18dcf1b121e5c1509152854b164c15241f998fa320422d80d303f2124c57494c71709124e262859318fa127c640435199924e6c6d042cb98fa1314640845b0fea2e147108bf6829b1c242c984010ee604ac394872506ba124c50483b31b9a077c0a642a58902510c1a0896881a713140698c0b0b3a114c1a885a281a731f464084c50ada16f42b180d31642116c23a88230f2209e43f3807081a7158c59080d308b611d44118e4d1db61e441af84ef04f2501400291f1059613540c2913f0d221bd41529171251516f663e803d0b3a131464085a309c61fd46d145a398fa32042b196248b4338845f443b597d235f41da8cc88adb07e42b6459d898a4ee41eb83528973059c18488d287af09cc13c8b5c876b28543c784b8847b132c79b416d853638541da4123a0ee00a422990770246004403e90e90e3a4e940b6831b047a0a641c8929703b105b60b692912bae0f5c0ec456188c23c7a11cc12908a6164c270910125e61c0411c4367aa8628dc2e1879d06ce197a262c4c51909153e0008e48898b131463f4543abda2fa2299cd1b2b6a354a295c24101a214aa262cc81099a31f422d84c485ef0d1417b8127076514ae562847715c5148679b82a70f3a02221e7c777079e1db2245c03d18f50d361a6889281fb122424580fc89c7525443a44c5a81645da25fc03d1645129e83381c6893f158c130829d142512664f389eb06c227ba249c7770ee600e43929232890f045490887f08903164c384963e88ff1ad4b0444778b72463a21ad26d084d0bf617e8812886700bc6f244198c464a921fdc59302561004384945f035a1ddc1a080cc8793) (ReplayFast.packedGroup 6 0x51ec31d41479772051c8688c1c828f117ca0c8c1481434e1c239404188da07fc0118041028e02840bac45f02ea0936a498cc482eb117c721414789de2f5c5e4921912fa13443128be502ea26cc1a3826b028e20e45e64119823211b40ffc1ff044b004c64241ff8bee354a08cc023023232045dc802f207230ca0bcd5df1a0904660118119008301046234119814204646628cbf1792333c3788f8f099a1894080877b10624c9a0bac45717c9046608c845b08ae31145f28f8f0202268208ccc7117de117c22b40a1a432311a011ca9908da008c08c8c33007a02840ba8da102f2364c15f8b9304ce432c09d815f02c6417c6ce8cc9044a041c2f282f31afa0f74378841f08ad0286619803d08da05d46d08d9b02f2364c6eb82bf08b6099c8658625008e2d646ce8da3296643ec14482f3014205747044119823242b4643411999b2008c2368175023205e464380131b26334c6de813b09a2157484341799b42004c91b411982ea33646438dd7001e489405084591fc2432c66884571b0502866cd8cc91afa116c22b4023807a05e41428023006311b421c4023a966321a001cb21000600c408c8ad3158a04544d487971cae028457380232c962a2a011c02301422b9c22e803d03fe2b6a050c11513521e5472d87971cae3bf4011827b08da004c57286f1264e2b840508a8b054600f45748adb0c4a4e8cb3582a115c617a488c420b803e2f5c8768cf882330464018800308ba549465441198062000c2368119041609340098bf51b0e4b64afd424d8416093463a85752bf50936768911d0f22208c8ad801f08be14845f2420b88da354c0098d511da2082a08cc0310006093424f8119003e11b46828d1b2bf609ec00987911a32208c295449f807a007c2368171099248d40098fe11b3e55846ce424d807a05e66a992351a9100c60018031158a0934545817915ce0ad601194e90f2e395c8044179958a11b4009817915c90936011803d15b60284573845d03ff07fc8888aba83ff475c55694ab0c4e5182050c03d09a900c60018031014207fcabd88230f2209320ffcbd703fe55ea109c45d0fc507fea368820814300c401e800308da02846a48be91b42004c0bc8d9e814300c4001846d03fe004c1458bf50142354a0ffcf531e9e1e4441181ff0a9e082c7a7879110461e5c72b84fb27460a8410985e922b6117c22d8bf722322fba109cf4f0f22208c96b8bf484173d3c3c8882325ae2f5a0ffcf4f0f22208c3c98edf03fe082c5f982071b85082e86592d717e107fe8ba8bd68063000c01881ff093e00c20ffc03d03fe30cc6a4803d0c4e09947a787970f1e419472b84d31b3507fe22e91632afa3d3c1328cf923ae32fa018c46d03fe082c0098d5321ea1e543de87931dbe04442bb8081003e347c3e68b97006213ca105c1ff21ea1e543de87971cae04442bb803d0b3a0afc10595811b3d082e0ff8081007a138c6a490f50f2a1ef43c98edf0f2e395c088801f2746347c3e68b970063084c10580310569138e15f81ff21ea1e543de811109c516762bb803d1b42354c6e3950d27e236220ffcc33007a321c6eb9235215a3f840168d491b3607fc6ce45758f22208c2a7456da1da2fd22a7d2d717e514ae8ad85218de23d12264cda11a36361c02591d70122593466a40039642000c2648a991ab637643c8882325ae2ee2264c0031532132422e8d5b255d132654c84c91ab600f487a87950f7a321c15f8c7b09c715dcac044c9807a321c26484d5a46a2b6a264cd5b007a37643c8882322ee48d461990ad1b35127e22e90f6842f007c5f9826d1e8a531a001cb2100062a6408cd0f50f22208c77f40039642046424f80031866132401e8c8518f618947a087a31901000e01e800318f605d691a8c868007046414184ef09aa32146438bb915323074312826d005e117c00f81750006218c1518c8102760a8410b8c8889ab588468c813104da22da24fc119007a127c2648c3323ae31ea264cc8520f62ee224fcc33007a131408c849e898b475c0a58d931b41127e6428bb91532124e136845f298d0466277847f0232222c249411982322ee43668a9889272aec9908dd889031b8c224447f88da045a23bc03f14f211fc03444418e7a016a200d06f12250fee845878f24e10fbe01393ad00d1048e22d81228643158c6df40a780361a140dd40a390be35646fd400b8016028c053901d054b004c1dc41d18556378a0d0c9791fe6260473491ac828b0c843d4843f247611ba086c6b30b72299a051cc5b190a028c005810d18fa302c39e92190e3225240a283ef0dda01142168d9527fa2ed2086cc7d0016028c605873d03a20a94022810d1e8210b4782859701a255b41fd8a5b024e497caf2840111d504360e88c0b17ae2fb42ba86eb0342049c3e7844527c6215c42d8e5f103a4e8c15086cf085a19c48cd8bf10bb604320d0c0451816009439e8be50e320fec1f28a4903420c7c034842d20410a96605873d054a00fc80e8f050b2e0fec093925f2ada3d848338a570802297c3758d99094236c2200c73d29c2480489083e087f71cf415c871914bd0a966058bed17d215d4375845905490d4e7fd8d4c854b1a2423741d18af657b20a2c03d0e7a1c641f789490dda3632051cc5b18fa002c05181d1007a367c216803d1b3e1cf46e186b31ec60a941a9814517e5)))) (q (q (ReplayFast.packedGroup 6 0x2d722c9c8291e26208c3c88f4f05ba083c5ae44878dda0f9431f82df0eaa188424345759dfa4f8a2b6c03d0f8231222aec03d08da004c649454f841e4e4c9da45219c12436228dc02b003503761a38007827a3f7c3ce90cf0012001c06e825489930f7417844c5880a4b3a082c4c515ae2afc0828ab2898b17c4b378ab889270b3c18c80cd25f9080e495820319d5116686f849681ab3dd424185930e4e3ddca1884590e02035222cc4831be21c9c3fe876d080e1a7c41987f6887312942f48afc872741cc347420389b61144224862d0a5a004c89384a507b2405439a8af1058e4304101869f0786187c21c436d87261ff21b2c45b1ad50d8606088ac85db0aec898422588a604a45e8912d1ee2089476040238c4a008a15bc04b10ea1a3c05b8e6f1ef908ce266886a844b114c88f8631025244b42c38bd120e23dc42528f748007316c0018a98842f135c7cd40db868a426204cc56d138d02264b5897106c225b2030c62708b10106158862308be446c8928823104200247268e2722d6095c06d80888007122c03080030131003618686ab0c3d000e0208061000631fc229923512fa2ee40068c4683e74efc04340d9a7be4fbc224406189160104030800318fe0364229897d188e45546f68453009655b410081f3019231a4131821701822274450828d2bc5085e68c95df051a239a06cc04100c2000c63f80d9019222b4109c0c1186503668aa8ded08a604a49af8403009655b41008c87121e231c48d8365198a0364a3841f3a1d63212030c061177104260108c4680c31b3464340418916018491a8b21003e11b40308013021201045f990ed1a3101060848b21003e124c5e7857d008104260308b21003e11b4009810917e6085c13694250dce531c3c8845b10462fbc7b189c917ed04260308b2108da004c2498c8480c3000c03080310916042464341199cae3b7ca564109964231fc084811908a21174025846d03e6092c109822505164d34a8c871126964d942e0862f0056513430784271ab20f0c00d85190376167c15b949c844b117400f857d1dd20964a9285c9220608ca109c01f1a2a3e7410941f388ba136c112934d03e608ce00f857d23663ba441182592a4a1e44329822d1bb23fc40808103021e40c466241f383e63412112c04b2a2a12949fd41f388a2136c224862108ba007c1348f4f1dd21e5c2bd8e5704263d6482682a12ba6305208ccb21297e3212084c03d003e05c41769207021213142648da11b7e33540f982251b8e372c873856921b9042600f803d05da11b408c8d9b297e367c9a781090ac6092c6be836d1b45046600f803d05da11b48eb91270542089411981f3049604640718cd68467007c01e82ed297e36f46e4823322f10bb67a082ed263e4ccc6be82a101c63322084c3fd051604ac9a6871126a204221b6c70506d90bb609583fd0b0e4382112c5930812012c7a0935f26aa1aec7e04061964201845dc86cd003e0892109cd1d0a4233e2030cc870006153c590846d05da084c28d828b261a04ac80c8061188d146e176821308da146c62393211bb20404143901900c1146e17684510b0e4c846ec81012c4e146c5e88e8122950bb600f855d22362084713801f08ba42c412c922b0412363c150857507fa0bb22bac45d14c642c22b6ce3120991576a458bf28a9f2fb43668db68a573c5c23c45218e0a569a27dc31b275d13cea43866286db10242c987730eee3ef493e836c89c70f441004153a5c6054a011c10709a209ac01140038006316a1b8c96d06e2259a26ac54b09a7457c213437186e2260a24fc0c1185d121e15093ca89030ff41234459856233b222bc7910f564eec879441f8de209f613e86428777189c4ca434f8dc212020ffd1771052208443688170cc612740ff420186aa1b84100434b8096449c43a82b702b636a2151ce791d590816857880a82a7055c047801502c2139c42c9507112a1a0c0a940df8f721eec3d58edf2136037a0ffc45b0aba4baa08cc46d049631e203bc281090d0106a4c8478804704642db40039532008c0018077008207fc22e820516ea0a8c6348c4709a2189c790904c8547336460e424d8806472a102c04103fe336422e8e43049907fe66c85e1244a48640078c850c4e02441508f2b08ba07fc2688c470362099c79141ff997e333c0d8826705450286266938922ed01de011800300ee02820bac28d08aa04cc03e40a1983a189c22e80a080ef01dc0ba846d254607fc642906d001e4cd4102845d0c4e31ec0d89127054231a464082630547133479142059ce2311a0ffc12123fa32120bac45d177254dc1024077808201dc619845d219a208c76d8e0b18d1051e7058d4280ef188c22e82892b1a04847c78077001e02441508c47028e4ca468a414795024332020c6cd1771008e54c8c870132000c0a380231772010415181ff02e90a8e017845f07fa0a241dd82f083ff0a8c0ff40418082000c0118bb9255a320a151c11b07fa0a2403e82f51e4e110ca2d42258ada346a0a3cc330006008c02095af177104661a3883880830104643809988da0892020c0030046010408c8c870132051a13dd1b7226e02740e98ff1069e533204ccc47177202640ffc45f292631a204cc28517720484a0984451866189477f8a532556208c150813b1db61e6c8db9137191202641a586eb23ea) (ReplayFast.packedGroup 6 0x21d48af813b084e11cc24e8821102e05e463f88750276080c0ff8c8082f3481c6df8db706424baa095c05d0366083492e80290256114c00182d1040618dc0bc822520ee032406c8003040615e45e78be52a662f220bcd25d0052136c229844904161b3c164907701924fbc44f88f7018205e2106c12b0366136c22984490c42080c31b8251041a04a41128bd125021b9c001820304a609cc010820f0c7e48ac77e952317ed09460d984db08a611242fd82030c6e05bc105c587225a04a43fc86a50daa11620b7c16f041504ae0d9848b0bf609440de925d0256012c26d8453089217a49cb8dcd0bd618cc9ec9477094a3cfc419412b9e82000c01e82030256346c22e816d81f6446a095c57d1bce208c414882b1db63934789886d155e000c101803d02da04ac6c342518006122c7a081b30bf60b2c105804b27b2127412882af841e0aba128cf4109b6114c2248203000633e42be8de70182208c414882510563b6c789881b155e4f8c26382510dce12440968cba85973d040b742afa37a30ca128cf410006080c67c816d1a8505be001803d040609843e082a919f2379c8de942b02de4c020d9c003040615e40d941ef88da0b2a0d9c1ef04a2122c0d982af0006080c5f682610c4a4f744118edb1c163cf45f28bf7024e3cbc92342af80060b4423682030c6e3cd4b1241b384a206f40f785fb00060b443678a5317da06cc5fa425183de09441298003041e00849158003041e0084101827317da18940d8856f27ba3d3441183dd1db61f0c726939527c6070489f8be50dce0bda129c003040615e45eb425183de08360018c47041e0abc8de8bce83df122c001820300963d0410685e9272e4f64a3b82510bd607bc18e825305c235fc7998d1308f20c06414882b1e262abc0b642e18006080c13085e927ba208c76d86251c1638e479e85b527ca31e2129cdcd094a0a3c180843884a308346238003041e080c245804b27b217a43f482a11b12153433a420d89163d042fd8003007a080c10681bd190e11741288f3301f611e2128c45d037a17ec001803d040655ec07dc82310523b6c726886d01f508367a0804b0006080c105820d04e6083c129957b04a220a453291a484a746f46894251aaf62084001820f040646f49e28c14841b06cc6a6420b8a66000a0d9c0030552080c130845d007a4f7498093b5285605be411820d07063b6c34893e28107000c01e8d7d07c6080c16891970552020a095c45d01f738e49f1869116224df40d9838281ab000c16882030c6e11b47fa805a80bb000c01e820300ba2ddc07d80d505c103ee00f803d041503561018003007a01745bb837b1b42373c3c8882301aa379c61940d59b9e1e44411803d27ba3d8c6cc94111b450176001820300ba0d9c02e8003040603546e78791104645d46f38bce81ab080c001805d01aa000c10182791b9e1e444119175298e116c5f740d586f6373c3c8882304f20b448ba94c708f248245fa88070ab21b9c9ee8f6317da2fdc26d80d50a31017600182030c6e0b4407d962300ba2d248938de70542208c41286251c9a3b7c128800525910176025816f01f62e0c9ec800305a2080c31b962308da01745be84411ab2116c8bc8b851046208476d86251e7a2deca0493411669017607d816f1706012c9ec85e900060b4402e82030c6e588c89384a9157a0a848318b851ec615ec312882310523b6c7268f13105e4f8c79e825305be121c3738b7b068a0f745b7812b05fe0eca07dc16f00ba06f4001820301f6449c6e787971e2609e415082dd041a1e444118efd0bf600f4a63843d100e18f4348838306ae17a44a243579bce346a07dc2030006373c3c8882304f20b4407d94c70c6e11b422d844107e503ee0b782030006449c13c8dcf0f2e3c4c15082df02ae1e44411804b0c6e0b44a6384792412201c373874f01f617a42d98abd10fe15bc6dc40fb8ab2055c6e5856f1b6e136c882892b24064bcc07d83571b0e0a741b143838b7e178a0b7cb2104060dec001405d800600f410183d700ba2ddc6a4801f1b9e083c3cb878f0f263c4c7138edf24ae0f741058383186605bc2ae8be8870700f40f5420b8c6e0b442368d9b088251d46d1416f9b9e1e4c76f95510542083c00f8c03285d0176001820302de0e0c02e820b16b90176010805d161643b45a4405d9b9e1e44411917500ba03045e7438387ae449c15085930706379c67c416f8006080c1eb816f0ada2d742988bd68adb083c2b68b0b055f117c157456d841e373c3cb878f0f263c4c7138edf24ae0f745dc855d8042117c0178dd12122558a0b7c55d0006080c0b78b5d1aa6373c2f48791104645e47b18d4f157a35520b7c0030406083c0b7455d800611742ce4203807a15741018ada8abb00f41018c91040615742b68e710b8515b600182030ad9170e101855d0006080c01e9651164516f610885bc8b83096c71f911a8b7b06c412d8f988407080c54c45b788463e122d9d3cf2539168e9d984788b4336c46bf80e5199910e6343872d0871080e64285a11ce2000c16882030b462e04b118bf3054e16cc7a745a388da000c16882a50407321423680130006168c5c1801f23c61e444118203240e0c8423a420388da004c00182d11bce4f7468d82031b6d168e22e80030f322c822d0cc85188e000c23680130f82321a2cec7c10f32)) (q (ReplayFast.packedGroup 6 0x88c01b80a588b6117c5f74037806e000c012922508de208c1a980a5071100de2b785631b61002662d80031816088c91084b8800f00dc003800908da000c00581450ade048c01f8c33007a05bc012842d210641bc7b08cc902c204ec083822700d23bfc05e8aea8247000c2b78147085a048a0b7c3290005051e001803d085a35920a2c003007a10b46cc4123807a150a004c009006e001c09180a1000600fc236800b18fe15bc23c882b155e2c84841906f1ec2058409d83ef017a061c08088cf051e210a091c007006e07bc63f4041801615e45e74009806e001c004804081ab284469d40098012320c05080d518b623bc1398c4681ab15bc12c80d518b611e44118edb024628445eb412388da000c005856f20de220c37440db9ff62f5a06ac46d0ade0204b1240a188da000c018c00b186500262368003001635346d98d131ad2579413982111e66379c41e8823105236dc76d8f130efa00c4004404188da000c01b800b1692379c4118edb008100de5908007006e000c0508c7f0006035409184cf0006088c06d412398fe15bc7c781010de2048a070c45f29250356001897d050a3e3c115802508da489421880451bbe3f540ce819b031e05bca2982eb07b214a201bc0370177000c050c42d091500de5908007014200dc05d8c830006088c06a941b01b72ee42e58c3281ab15bc001822317ca035462240bb8ade320c7a380a58de20d7c76d827d028d00de05095b7000600949128edb006d0286001822317da57946a6845f15a211ca01bcc8318d2107c6234007828a00dc0038b2108a6000c4308453223e136c3198003004a0284022842d0b4a02ec052938f20de26c43e78f611e2a2e4c0b0847706aa0a6482f929d0cd20fbc9d6834111be243c9e0890b0dbe33d2052c46d014902ee0018d05179e4e3c83783552bbe243a052c57d2c49028601e8003004a30cc8cb8d7d1aca0f8c0508be913621f3c23b891a81430a9c0524083a34a04940af80db26fd0106001803d16ee10b45bf8a1116b9001e01b81451642000c012845300f6096488f862124420c3c319835b0f9e04041118c33008210b4001845312fa4884012830f044603440038be51792466c1a3890c800f000c012845300f609643e7810112fa48841878c6908be020caee800719a1020e9788edb0f56393450880e1197d010601e8d7d17d202ec6644037828a010404180370141029605281950fb102860018d1b1ae232f41be8bf4806f00dc92e8003197a316c2d28bcf17ca15f423c88291e261b3c0524037806e000c2298860806f000c0bb842d007a000c01280a11afa00f46b28c33000632f42be8be908f20f7c01b41778006069c65e8177036607048cd8c1883830aac22e911b26024ed4a1588290bfe3c4c0528d8283672914b198bce834f316469d930b1ad9020e00184bf085a2cbc02081451e2e2dac0418b7e8083000c0208b21004a0c3a0a1c22b004e01a406582830456088c189831107ee551a020c0030446051426d8041034e00949108453085a01ec3e7897d0892096408086210286335468d8bf50176361a0a1c00304464c040a1919a834f2cbc0a2800304463c5c58591ff1042298c15881959c4e397ca1a919482870ac4311911b02864492020c003044612fc91081a7007a2fa40208cc882f30114013822b27fa37cca29416f836a4a3ca3e921482db0c6493f41458006302c590412b9c3e10f4a5740dd87fa272434b80dd0e0625d2094c57d1059037606e83fd13921634193412384d6051207dc76905e9037620487270b1a2a9a06ac45f1ff502ee22f80dc814337e469e82771a89020e23c882910da1174154937d04c247c42ff85a280bb498c43180051f55000e0018a98806f523401b40318c0e0b74310900a8007000c0184033832a016a004c2731c31000e02e812b000600f410182d10c6e11b404180091b3611046d185690a850026041812b0006080c168863708da002401985e9088215e4050800304062fdc2b19179104620a476d8f13105e02ec92e8be504c2121a05dcbf7281e2fb2050c0030702080a019c009010604ac2fd82030006048c0198579037a000c01e820317ea03ec8bc403380062fbcaa98dbe8013020c095800304060b4431b846d0882094c010820f014248ac22d8003041e0084101827317ee158c8bc867901763d349da882300120ef41f487c3038a070401985bb0fca0bea050c003041e00849158bee8107122c00182d108da080c31b812b0106110402593d9014204a406a925d0006080c0b68d151a3a34148bc86ed0d1105b600182d1082211b42cf8cc08253114c10191a31f2204a412c81510a9612b4a78844909061b9c3108ad90c7e15647bc40d588da167c24e800301aa0abc67c40d58006379c2be91bd01822084412820f102e206c6a784c708b6124429b910103f1028600182d108da080c31b812b0882165c06a8938810704ac01e80a102da366c6d0816f005249740418f57186505be1018003007a45e441081eb186633641a8416d8256481c050816f037a00a492e8f5702f217ec001803d02da080a0bcc003040636fc1908d1b1b0e0c048bc416f8256481c0d980a108a617ec101863702de3e4427981510a9612b4a7d8448814304ac01e820302f2366c6d080a11b3106ce00182031aa609cc2a74179809604ac903800305a2) (q (ReplayFast.packedGroup 6 0x31ea101d2f5190907fea47933d043a537c24941f985623bca0f7c623050220020f5c4eb18a5036e23580da80b7051c235805b028e2c620e8ceb5265d051e0a380d31641051e0a38c5a829f11ac13985b90475051e00580371642051c0a78c7f085210bc0f581d1109610a456d803b08d6189c69241eb9a9e2b146a484cd0ab6007c4e990870f1a355409d80bd03cb165475f41c5885231ea0a7c14725ea162c2178429183e110c0f294ed188e31ec217858b25ea053c4258ae5038a2ba20a7c58b183e110c214842f25ea11ac2048dd328ba382429082f304b20a840a7872301162ab457284d127ed07966a68adf1b3236d4ad18d5c83a3212c57041c18d661c844a3913b1295051e0e08147188e3a2c2358c8903ca3202086c6eb021a16e49468a68838b188c375827f1f8a3c6463484812c41070697a8147988e051c64141b38eea3efc3bb41af928e4a344a441a793a62e120cac6b30329022e3ce880b0115065624d8ef8829f053c123914b0aa602cc824418588d6205491f41798c4611ac2dc908d0c8105de378850300a905be39088b2828f461c6424145889a004a096c3e304de0b6a095c3cb177d04a60608a92824703240704117a2aa3d7a070c3611531036e1588e472ba1035653885c718f102ee2c7870e814b050409e8b3a8143160c3fc4003800631b2042c0031b5501860018c9e80af000c695403d98fe00de61980339b16002a018d1f9204e4b4c146819f05ea0a8c178400b800631f2004cb8103a22c2a003cc5d000711b40038013190e00cc23680070006015c111800b001201842008374801300240018057044600c40038061004a10b4ac9922118b600f401b406180060ca4018400980ae000c1118008806311b40188117000d00c60188033aca20182018c0850062018416880a1006611b4001800b000e0294012845500ae10044d887cf0b324b8423b891907c6350c2de8d82806300c4042c085164100c603082d1014200f423680030016001c00980a5004a564c0188cbd24420adc01bc2a9006d00c6030803117e22f5c1c68be4814b01845ae85bd16fd0216738800680c3018462d40638d661c844a740618006088c02bcbb90063001c018847e806f35f49c18cc8806705c42bb8f32806300c404080a48063015c019803100c2117c8ba82b1006d01860b887fa806f208c41087911c4e2b54036403180ae00dc00380610b8a4bbc0198007006e0a1c001822b00ae208471382b1136a018c09d813d028209a460e8c81006231a2030c057000e00dc143800304564a3c8a18ff1035e45d44118829104239344368e271912189c15889b500c2095c09d813d19020d14a968c1c80af30cc003846d0006002c01b8287045643640098e33060632246938c82808b02f46ef40419ce22c8201bc03708fe001a01bc0570082011404280370b82117c00380031ad22daca9c90cd004a330c411962f1c9a0922022c085006e117c003800316ba353469d80252a72433465f88292c5e3c4c9f0404188be011404280370082311a052c46d054a001a041c1bb00350106041857d014a11e44118e4d0082001c0b88081060e0c244108e2720fe316a052c17116d614ac1668b7c810715f40b8808108da001c00982c90d9e0294041852a814b05c40038003004a564c052841107ce286a052c58511f10216003803708da004c0428d5308da001c009800322b204a45c1408580ae00ca041c8211c4e208c7268627056206c4b2589b504ae2dbc09d813d068a2cd40929136806700cc001405b877633e201bc03700b611b400380132c3d016e01b805788be01161dd8c46808309646fe40379866000c236800b0067001c8ac8b208063049413d4007990a00dc02b8f5d000e00dc0198bb9008a010413c80710202479c002803124c658dc001803f0916009c23682d1001601ac6438c7f0fce31a46f3837909c218944118edb1c9a38e40418185227e16d405182a1068a50f417f88ba80af15f401840458006122c21680370062001c01b804516be3142022c57d000e00dc0958c468083001cb2880368063000c23682d1006100de01b84ff000500de5dc8033800e0e1c62d8007006609b4312857d08be4bbc77488231042001400087911c9a439c7138255010a498c0388c1d068a04ec63f810126fd00ce019848b006e321c61980030456338c0bc4037a0f6001a019c033000e117ca7690b08067001c0358f52801311b401840078176001c001846d00120b440058b21006600dc001802508da0b44005845324ba01044d880450f9d01061c080410ad611b41689624806f11b400182d1001600dc019c8d7006500de001802508da0b440058453006e26c43e7812d008b11dc02d8d63123500de01b856310f6158c22d95ed01b50106001846d05a2010201bc00308da0b440058d151a9e36ec5798de68013001c001846d09162c84004803700160be46b58cfd06ca35a42cc847510463db476d91f318b20114147888911da040402b404581aa35b201bc009000601142368223014a00dc46b859902463e3c1428ddf020223b405e847110562abc0a280e100af4ca431c805681c3000c1118d1517de54e4667941b01c231c20a2cbed1b6240fc689412388da166400188d70446029406889352bca0e3c2669416806f000c0048045006e3e3c1428ddf0336483a01bcc830006) (ReplayFast.packedGroup 6 0x48840f78c81108a135c60e41ef999235f46cd8d4904ea367a0dec04502da2e1c04080c9022e0c240b38a99018222620c2c5b904ce42fa022cc5b18fe32140c28045037a002a0eeca5d251a297a0decb21085657f48fc81bd18d231ec6408625271906f646a842f2bb204366238c83021a32220c6c7270b123e942948443088a57fc7c2842b0cde02dcad04185990a31fc005816d23f2032408f8185153203040848f7b1901061622791f91f4a18cc0c2842901a206345628ae9021a2b8a0c6c0c11156311c2dc8c82830b2a6424a80c1021222946f0878518f6322440486eb235222c425a87130d3622ba0b6c0451641050eab3866e808b321400580450286061462d808102da2e1c25c416d831a08ac21581bd02da36620dec13d020615cc1b584d108ae01dc3dc8d7d03120a0c82d418d885606341b58c7a831b35344248d98830b011460e416d84da3f220a3c7dd156901160058143008a2e1c054c42b00bb32045018c7a808b31fc005814300d613bc2b98111028e316c115842b18f609b431284651d6202a4931805d190204ec3ca82a109ce1ef4179950307ba0054022818c828f002c0a18c47085e034464185b91281050e54c80c11dd9047e0008c8680c7127c54a405b9d3a01c2021cd5d15f2081a018c0252ce24712013ca0318d50006000865d01020ee2004cd4908523142000c001153200c402d80c108d607e2002c0c10ae62e2a000c05100c60024040865d001610ac0008027000a10bc6e1402784560a1c17782f5004e05b41f68043028500162ee8d9e800300c423582b1198e09b4002800103e5018e01880630016047c2178147006105e67f18448829f10bc54c4147856a314208fc2b51589018e031800b010f10ac54c406380c60ad401840638bba3522018cb21006247e4005403180c62c84146803100b611ac005912902120404060802f20561e143c58e270f7a4b4c0438559054213240c640db89d213ac906910280c732140188b21001647e401780db188d016e0048c32804f0f2ca6f802680833ad4809403dab7231e2018c00b15322c848ac842b085e3214158827c8013002401e8030801300240b8803100d6051c14382030cba002c2268e8b13ba080c6409309191100c6004804100620854235814f099a316c4e88c4680630024101865d0016113401891f9050e034c745830313ba2df45bf8063170900c6004800b042a080c0b880810cba016c8138031023610a46408c7b2b3a3072018d1590061034e2268ba08087010c167403d81a6316a013c22b050e009c0ee900e801332140058009023e10a40b8803d0c462a640a78ffd18f5053e1018c80823f02040b8811f007a002c00482030cba06140bc83bf04820b24367814f0416316a0a7cae115c62b2c56284cd029d05e60b8803d04062a640de84cd0ab605e442a949b04b204040f78d831e1a31620f7c4cd0de2140441b8efd2b12316a0bcd63d02f2428c6a141bd9b7631c46b582771e19061608f8009030a002a0cac127051244a20bcc6f1188e05e4641418582e200f48fc8a9924de065208fcc85050a047c0048184823f07fc0b881470012002c101846b045a4814142811f09de06f400f82930e3207bc266855b00ee51bc63c41ef9f8a31c20dec20315c210842148ada823f0a140058171028e07fc11692050bf6188c0de8009040611ac1478a99003e0a4c08f8d7f09ea0a04794411f88d61644214811f03de0c9463c411f8102202c10692b3023e0ed2149c40921b20bcc12c883a851f2b84638828105650a16005817103fe188c0048203007a2df453e8ffd08522dda0ffc6230012080c10a81ff051e06160c28284851f11ac5be8a7d16d6133484e8f08850b034c56541ff842a05c404081470012002c101865d16420a140ff828f030a156c266862308d62b8c57486eb0e421acc3a987f311210a3e6dd8dc10dd61acc0d741ff850616540ff42859642002c10a800904060a142ad828f030a2ba456984a31e3a53fa147c59512710a163118f2518e109fe5e98c7e841b007c67241ef9db61e4414094ff1e9e2ba20c2c01f198d0026642800b085e05c4004803d001600943e4844f2a92080c2158623244e09648e28101030a13342ad83c1054506166cd8ccf09b231c2004cc85030a08541018009085a32042668c5b069a31ea004c00b085608540c280810406002414284cd041a09fa004cb7716fe00245b54185842a002c101842b085e07bc6de8d9f1b861334313818483df002c0b88147085607bc59282a104f907be0058215051e188c215820303de133414982a39afa488c6c142938ab613343f88831257231ea0f7cc711b3636ec91f8ecb03dd0a3e31180810856080c5be8b772b320892142c46b1c4235aa13fcd6d2446359213ecc7b1bc6320a10ac1710079080e1018cb90015082ea9588da83bb07f41674195988e320c2dc8215032a3222010c5b9004208540ee42039642082c101427b874611da0a9d1c702a5068601381a084e7111cad44145828a560a04bc145012d09be0a2966684d70c4c1494269828a283212bc145224509560a28fd884a713a48e842519a22004a124c8810025091e0a2903284774b4c00942279caa004a112c4611a49087616a932e8407002c101862308d62a6400f9458841b31ec7258c828417082c217800a8417002c641842b0bba))))) (q (q (q (ReplayFast.packedGroup 6 0x294337865b0281018e022862b0026113402984490152136c24a8f930c66009c04091c502ca03240318129027a050c34d8717052a07420a1c01302ca18ac2268f930c66112404080a5213e57fc3378eb50bd2092414a80af058a0f9c18c84af03dd04f6009862b089a3e4c3198eb5126504a6009862b2b0a162439390850406184c3ba4063802647140648165205218ac226844909b61254120812905d204f4052866f0282092414a80af00c5050635195e8814b14fc052413d802647140b2902904820324315844d0892136c12b82950406018e1f38063020a4a7c3c080c10432256a094c013238a18ac2c48727086e19bc10385ed0dfe0562054c0450c56004c22680530892009c09480a9027a04cc14a95850492183c139413d8c56004c2268143089102a60298045002604a421780c90c56113422480a9092a04f42cd82730852184c5cc8972827b020402280530252004c21780c90152125401381670c5611342249585027a0504a2a84ed091205cc4a98989096e261a0b9c027036d050602280530252004c21780c9015256140a0813d804e233a054c62b0026113422484dd015209cc21484ab027a144c28688b4827b18ac3078932825301143158013089a014c22480270252125409e8133052a5614124922704ae166c174827302260324a33413d82521254040802702ce01143158013089a014c2249029238a05941e380c90482092449982950daa13b462b88cf027a1d943b38172825301143158013089a11240a1804500a6051c06480a905d204a41158436825318ac65880a9002605941f38081089a112426f824f205209cc49985a70baa0174354827680c709040648955132204a4551806282cb0a3489441478c56004c2268449238a050e285823a814b15244b94053804e014c43c8131008a004c226862b0102029410a828f028e032414082a31c7a1d9c0b281730c26050a0b9c17312a6060c4c242a38026113431586170ca10a060228053004e04c443c828101490a4e4468c78851f011401380a5042a0ba4029887902620a06009844d0c5608ec22484950a7a230a10ad4f90025081e009862b0cde113432887730eda183c19d830a814b014c02280a5040d05feb2d8448827b0c8c1bb89fa814b04f406480a50102009c0b38053092a21e4098804504761d941474147885e004a052c0a5008a004c226862b0ca204f4064802700a621e409881418102009c0b384950c2e0c24191413d808a004c21780a5804e014c24a8045002611343158215014a1124009862b2bc210acaea875b04750296040802702ce21e409880c9014a0c8c4a989870eca1d9c260817e814b04f40a080a5028e33ba10ac081004e059c02980450026113431582570ca2085414081e10b8a073c2248293086e028c11a842500361234276809f0dba0c64816909e8527112421589e301ae1c94276848d003626749ab8694842b18ac009844d0ca249ec10a428f836e0c8a140c02700a6011413ec013089a18ac10ac3c70891044e4f180d72241014e0228013170e01143158013004e014c089812f01520854226827d0e160a02142ce7505ca427a140c44922da09ca13ec0450c560854009844d0ca218ac009844d2316112210ac045004e014c089812f01520324009844d0c56085420883e7047610dc22482730a0e09de21181ee842b014c10a8436845b004c226862b24f639443284215808a009c0298113025e02a417480c9042a08ae009844d0c56112428982730a1a519a10ac0450c56004c93d844d0ca24c640138053022640440158349025e02a4174844909ba09cc83484250036027c18a8319081e1cdc3534113802611343158d770e2249cc328829104762f4c0158113041b183c337867104e64a72089cbd3086e044c105c50b0891044e98c844909ba09cc2f6842520d2175400d86ab013e0c64767923280bb01744f140a98026113464d87050b1e147c28e917f090a125a02ec73704e60c5c74a4053808a004c21594d700b9009e08f8027008a18ac009844d089213841238c7f00a63204089903d1531014e02280a90025009e1058027008a004c1238052841708341058b210fba2a62106c0450c56004c226844909c231fa105c0450c56004c226844909c2091c022801318fe32043f589ca804f0114009844d048e009c105821518b231c4146807d0202083210ac01310ce316a105c027008a18ac009844d08921384123820b18e2258c106d03d152d082e022862b0026113422484e1048e03240228013089a18ac24a8c5b24f20a2c2cd82730492183c21b82e928cd009e022862b0026113422484e1048e01140098c5b0856082c0138c708417004c226862b24f2081e2cd823a80b7044402d4183817a060c0bf40bb889602ea101c41117f24dec39385890aaa154c2448d851e0d07fe22584430e4e16247c28529106a02dc71b41f38e4e16247d2866f088616da0f7c8a3122e12dc48a417f92b2276c0bf898a808b07cc00581ef008a048c22782d1238a489c7d28c8924d634820fccb87001507ce0f7800b008a014e2278c810ace05040548a99005e0304966903d0f3e1e840808edf0f7a062c1f18c69248e311c107805283df002c0228c85164209e4153961518f610a46418e63010d06f6b0a8d9882db2964650404598b6002c022816d23f245545c381bd0856) (ReplayFast.packedGroup 6 0x1bc174803b09de020412b804d052e00bc009844d0c56194433785ed010200ec277806f05d2010c02685d50d5657fc84f8027252e02bc1d9811d04f90136009844d0c56194412b95ff213e17340ef8291252e02bc2248a711fc60e2c0e68c78808700bc03782e9007613bc00980270856010c02686d30e6e3c9c1438062809b009c017803b09de01bc1748043002610ac226862b213e19bc2118425009a092412a828b05c600ac83480d109de125430187ed11850136009844d0bda192c351814103b61b64137809a8087004c215844d0c56095c3288269051600ac98c901100c607c4142873714e257fc337838b18f216ac21280d1111900ee094802f002618ac0458429009a10bc62f80431b3200ec8068785189a47a454c404d811601bc0178013089a18ac01380d70ca2585c037802f002618ac0458429089a04a406b865104920a2c026909f05ca028a06bc02f016b004c22681b8811701bc0218129005e0ba404580b50482328c5638db90d6627f205ac08b00de010c01780130c5610ac7288249052e00bc009844d0c56010c037842b1ca21944124808b05d204a41d280b522420f6418b8311047e180c0ec8d74816b00bc3158043002601bc226842b1ca2092432883a505d204a4051408b805e01bc17480430252004c3158027016a10ac65180630116448484f866f02820924171860281a304dc22480ef0035022e009844d0c56095c3289319050a1cdc04540b58c5608b4728824905160342037c02700de00ba021c129005e004c226862b008610a47cf8c5f1b323eec3cf880d02d9028e7f686df1bb901367db804c808704a40408027005e01bc05a804305d2328c05180d718ae1254009844d0c5610dc0df80dd049208d4211842501ca04dc22480ef03aa180a072c0e51d32230a072c4490daa093c3018e7303aa03cc0d140dd8026113436c40d78026113436c8254814700bc0948081004e01bc05a82e900861bec31582910492044c0ed870d0b8a026c343802f05220924009844d0c56020422480a304e612342128e13049e35a46dc82d31d921b7a04dd205239a3c9c0e591f50d0e40ec04d801a808718ac009844d04ae194413482910b9217342e281e103be073c73484370892010c27586e30dba04dc74c80af14e20a4a05ac02f002618ac217842b016a044c124829101a30884aea8395224102d601780130c561134215842f0ca202a64f180d72c8101be7458012809b184cafc40438892028c11a8425009a006a017cc85016a002c021802700de10bc2148cb9015200bc63d81af190101be0058043004e113c6c8806f016a034408640a995b602a457040b5825231fa045ca711b7101fe06681a280ef01fc280406f8086002c2278027077e00a4ae08d912936040403780771972022c64080e51839022e6388c791ea21bac03fc575106d01de0138043001601bc1df80292b823d5c65c85a080df47e462d40639cf2338a021cc851642018c0058043085206dc63d404380de2c8409e80630016009c021858b00fe01dc62d80b5190501fe0378b21027a018c021807f1212009c6f8808b0f2a396c3c98edf1dd6037466181730a05037600f802f004e37c477580b519a2140c0bb86e727da360a045c01f2956373c661407f804e37c4565807f04f201c43cb8efd1e260a9c9f182df0dce0f743fe406f80162c84031808b01ba10a403740dd964204f4031800b008610a4b1180dd1e9e1e3ca358c7a81bb2b2cb0a8ada81172c8409e80632c4603743c98edf153200bc736858118b5018e64280270016010c2c58c1f027a2c840318429011609b406e408b98f61e3c4048791088a022c805852281bb3d3c54c4063804e002c02180631b1604f40c68b2080ef2b8c03b8ae880c7307c222858b0812060c06e806303fd04f664281291642009c0058043027a050c2c5842b036e36646d185711271050e642800b004e010c2c5842b085e307c22281430bb648e46c5813d037a1194291880b10221df40d08edb03ba3cdc21f81d083bb09649838f5283a33cf464441a19b6636e435986090c0a0824af282f3240a0bbc0d0920109ea29ba0decd9d1b32368c03bc57100ed06deb0a8c5a80df06f46b440438086002c0138d8b00de36f46da8d9f08d213342ad84a10076106c112880f0c422104160853480df010c005806f190202a463d41af8c4a0892037c0271b1631fa021cb21001604a4214842b008601bc5718dc31b7636cc2198d6c80df010c215806f008610ac0d7406f95ca36f40378d6e835f2a6405a8c5a808710ac021818d831a320a03bc6eb0d660772021c42b035e010c6dd8db30ab624e2021c42b035e3214021827f0ab63202021ca99008609fc6408c47099a01dc634826d050623b20d7cc83004e16540c6cc8519121acc54c8043128e06bc73486c50dd613d4a448d4c80df086400f806e80c7018c23e418388124214309869682e71b9c378836c82cf19fc2eb41598896447a0a1cc1f247219c209ec42f031904a60198026816b007c6e78219016902a631280a8823f084477a40dbabe63052013c027186502a601d8224814b036c99f4063888a07ca029c013089a18ac2a08448808b18ac0898e510522095a013c11f008a18ac009844d00a6112401380a909b63e4c24a806302660a54ac292270192087412b8013049218ac226844905d2)) (q (ReplayFast.packedGroup 6 0x535c28b800f0ca6023c34795c7238202dc70382f50c3610da029c001002227549628053004a00fc0a38c0b191e03ea029c0111b16004400089d5170e31c462c8bd3258a39c422a841100f210a405f810501f6014c024816d2bae237c083813f11a602340ec41079572083c67b41058c56089c5c982730a26041203cce710022275403c40fb8726024203cc21b0efd014e2088c1507ce246a008c01118d10106887873b007b0f6404940118002002c01e862d0c56111c22a955523fa4b840908011001e024404780530d1e02dc8398a4d084e01e4ac3804080f325bc21b4075990632245368c7a80a700f4000800b25c2003c04780910c5a18ac22a8053085244e4213854508f9014e005800125c2003c048803d011e47f40909287002225bc223845500a64b4c2a28495086e123c020405380a60004970800f011e004414a8455017e194c2a2870d2bce442a029c0010c564b840078afb0626023caaa82951ce2191474795d91d5e0ec201ec00b000211547388449007a19fc3428f9309d203ec63780bf00a601e42ea82491266315c1ce926f2baa341415b8075118e041c60d407980022e4c22a844909d23e4c214807918ae09cc082d16f0ca101e60008c71085e10a422a80bf0ab21124265926f026601e4007808f0276231c082908718d5014e22a8001089200f47c984e901f6014c05f8489025205d421b8177001e45740bf926f026505fe62b8c790e663b34328861714e105de33f956d0122023c57d873b20e60c4c3478e8b0332315c63c86c114e105d602584d282db2bec02381690a5d03eeaaa829508aa02fc32b87070b35014e000822302ca4b4c07d8175241610da01ec455089200f40b68c6e807b1154000844900a605b409484cb1ce205fc21480bf0ab203ec75a89330dce05dc39e95d90eca00f42768c7708ce060c0ae80eb00f2003c0488afb15e2532a0c1c08f0126303400a802d273e0b1c07b95d70202187c2ed9269101610746be4177800202fc21481291ce205dc2cd87170442150434d8093181a383c16395d70c3d03ee05f8455051a4cbc32b861b01f63a820bfc45500021124029812902e605fc146906d04d610dc00786552b8e391443a417f800205b46be804b09aa21d2094c0011ec247148ac803f1e2a04a420080eb072505de000845519b2307c2764173882e10da0b6c00123fa4b84090800f09da023c2a080be80a711540008449047631a48fe92e10242003c2768053011d028e1a380a2829319fc9e1412b82564cea000c0011771029e05980a7095d050e48a891d096a245a0a0c141125212f44524141896e12d44574081a1ea1e543de8080827b2e4c15f9119246a43ec049879b0b5a0bcc82f82370be904b6135914716c2056c2cd8229247904a67b0803f238a00940c792dd00d1047601490768237486c182832f05e90436107812c81df1394ae140e58c4633b206ec6d50e29035e04e8fe303d103462669156816b13347ff40af8c461982054c6c30c01028e26b82fd2565026e26b8560811715cc87a80c1285102062b98cda80ff4c7c79582bb002a054a037c39910b204c2026c04b1e82449c43a95e10a9657d2021c8c7075a252201dc65b049100be1248ea104ad009e27b8d2280030004643802f002611343158027010200ec224823b0086194403f808a8087004caaa8d8b24de32e4226862b0daa315c75081f102fe0924ae0811b2b2e0a34008806f01ee013415e80428117004c226862b089232e493782732aaa362c11d8e7104ae194414690110b4e183c2ea93191ca20f1c33f824f03e210ac0df95c102362bdc00880f7057a065c0a48c2a80ff004c226862b0b161654af7860d04e501be95a80ae80873b7484f403b805e004c01392f5005e00ec02180638026113431586130c2e57e43e587590ca1010e0378043004e00bc01d80630476067c013802f00de00ec0218013089a18ac03f820d0ca244843e583d90c2a076462d407f8026113431580b52c2e1942031c0130c56113403f8013089a10bc315804d016a1942026d121055a018a021c02f0c56020484f80430492013417280ae809b00bc009862b007601bc21486df1fda3252021c03b005e183cafc403b805e004c226862b007613bc0378043009a1944045912106220c5c12487cb0bea19f47468221052208fc6238c5b2656320a045c02f007601bc17480430026113431584ef009a194412495d504420a2c84f808105223aec3018c82809b004c226862b0151010e017806f05d2004c226862b008610ac026808b0ca2448495a91dd07b2180c0ec8d6c8117013401780130856010c037808b04ae44848ee83d905a6316a045c04d005e004c226842b008601bc174864b15ee022cb2083d903b20fd4633408b80261134315807fa4625902026c043005e18ac04080af00de00bc009862b009a57fc84f842b00860ba404082c523ba180c36f8cae809b0134017862b002619bcaff909f004e10ac021803b09de02043258141014a022c09b80af00fd022e026802f008601bc315802701021bec04d824f0115026e017862b002601343378141008610ac37d920d0dce57fc84f806f05d200ec27784950102040416283190622033411384cb091225cc2ac8b212c0a2a62045c62b002610acaff909f00ff3ae4162806386320c4403f404d805e18ac33785ed0086) (q (ReplayFast.packedGroup 6 0x52c09d815d02be4b4c2ac844d04a209ac1118bd3086e4dd489380890892132c075854b02ca109cae386550ca2096417186e70eca04b40f981fd1afe043c3018b9e83fb044458f41f386ee07ca096c00104462a646898b49022a3412044c001044605740af843726ea2f4c226815303e2052c0ad80ed04a209ac22394e3084e356425684051f5e19fc096813900220c3461980010446032454c80c1011104b600081f101da4b4c143812c83e700041118a991a2e36cc0408b7e83e300040ae815f011e06ee9ba800082cf0004128822302ce47d4a85415d80020aec0ae809282bf000421480d302be023c0ad844d04d6088c18e8e0903e206ec0f94115822a06820ddd2f70c5a18bc0ab802b0376006c04e80d71d6a1ae20f9c00103e2057c047815b04d610a4069813b063a3824a9080910542451c07692d30ab209441118a9903e607f468a8db126b202020fec1fd1a263cb46cc41fd899a421c6878d7d021e02020f9c1ef16fa1f845bb41f18002057c047815b04d60c747049521228e03b496992c5051a13142cd415f8002011c00a92d3089a09ac18e8e092a42057c0a981f11d16052c20180ff01ee111c27484eb033a3ad432888710e2e1a6c1a141f180021134023826b063a3824a90815302be003c836801501da034c21492d30ab209441118a990b36101435d82f3259e0a84046825901fe03dc22384cb09d213ac0808eb50c3e19442ed86e703e207bcabc879103e634d46ff8f2d1bb507ce405922f1b3107be5ce8b8916c62dcc0f78ba283e306845be8b8316de2ddc5ae81ef8c4e53d4a4141a1803e4db20afc001089a54840a9801501da10a425392d304d64bdc27090e902ae03fc288808d04a60bcca8a940c814f3b1c3bb4017800209ac15f8dd7014e0bcc007801722de4b42053cce9000100c6000815f007e056402a842b004a058405991c502660efc1118c8f1726029c2278fa50062489c1d6827b000223542178495007e07bc03481a11d86050449184c3126107be0658341067a0fd43018cae8343000401f8069114e3b0c0a0415f9532057c0608055186505de259895e82c7341c000415f80aa2ac20acc159164105160a2800082b30154619805500d602cc0988c7f0222231a091c0010446225a090c00109ce11240af91a10aae06842c483d51a5102ce02f80ed2b16000202fc0010166017c8378055024502ce8e3800080bf000402a80ed048e0484035816301664184005805f027205640af84e701fe0e6447741638002058c00584e702be46842ab847b2539048600081630016139c0af80550242155c0bb929c8243000402a80b320c207bc0908b1883df00040b1815f09ce03fc161800b00aa08040bbc44f1691058e000815f0125056661f826d1689017e00084e702be112c2c1925502b2468453f929d0c624da40bb805e81db002c00080ed03de011c00a84e702be01540b1814503e23824a8141f180024dd40f7405997222eb45b48059175d03b6000885910ba03b40009061024a057c27380ff02a6225428a852883df4cd400041e98e2259520f0c289026645720efc5130ca1077623095312565076ea198fa083a3590453841cb84da072a0e6c14b047103d61e980f502d105d633d950081cb1c84233804b10ea449c214813b054205d443480e483530d3c1ae417d8f3611147d2417ba3ea0bd20b3c26b0e0e0a2c93c83ff2a163a443178243067e3bba0abc62b02f9054e100815d07a2024a06ec0dd0a2501f6229807d0a2e171a03fc44d25a609ac02588750a8a150421394e30891015602a800080bf21cc241907080ab002c0b0858b1e82017c02a8157183e110c29485511c6e00f202fc00b02ae16347a08161263e017c39583d91f2d017e2c6815702c2477c98f8f2b001e005436b834102a63cac00b8015001e017c0b08f4100fe015480e84af0d0a05ec745843702ce187a03fc1570b1a054c0058f41170e3cac6068161263e00540078f1b03523e548558dd32c860734428926f240a01fc09b41cda63e055c6068055058d05aea538dce82a716340ab85510886042e23e800a80ab002c02a8443183d0156005931f0b163cac00a913302a6055c05f82a117f6089c0fc8047009200b4856901d1532588c590801f00aa335c7a780e30f2631e476f816b1801015600f80551ad2330c0858d6f03971894a1f4055803e3d3c3cb87931e263b7c16f8f3b00a906fe0c88b50837b31040878b308373030462041b78a2603a20d7c447228e052c00a809301fe0f44a8341a1888e19ac0778556831b0c6c0238afa8307409c83681931f1505fe2b28d2c82c7058c9b04177824a08020bac5390a76132c24e843508910516227815f10b256342718092807b1cd40b1803c808b05140228248828f09e4311801f09e2373a094c0510191041e1258060812b41cc046868f15f6039c0fe801a80a70f64b20401188aa004431786d51266004431784550002014c04a800308921b7427586d51ce214b498c80bf0cae185c307828d0cde041c07d859b00921dbc1e6816c820f00040088095000639c498c8617017e18bc22a84490dba1b547458c7914e2067c0cc8be6812b115437d862f052a195a029c0110d0219ec34190028023004402989d5000501e6943835d07a60252029c011000227549628bd300a60a34111825102ca43ac969826b20da) (ReplayFast.packedGroup 6 0x4142064c0010c46012c390817e816b1cec36d8a4e815f534c057874f0e96291a057ca490ea229ba044c8750001005e00b800a804300041118a991b7200846cc404f9b3236cc010cdb1015e36da00ec00104462a6465684cd1b46405c6e54017800202d4044808d01da005c0278429224e21d402591d717a605741358405063a03242138a4d24da19f43408041003a25dc19f95c905c611ec3b7844902e61c6a00ec001002e2f4c02780b5224e022404680ed009603242138a4d0d0210a4936826b02ba0c7420288750276475c17a80e108f61124075801d23f24cf44b180d50245007600080b5009621d48938089011a03b400b804f08520324213926d23ae04ec135840502ba0c74ae38a4d0d022f4c17a80e108f6112407984150036007407a80eb04b2010433e85db0542088c54c80f70dce1d9438d88670042370c68c8b811b6a04441bb402181ba00846db8db116f635342339240804303e40108cf902222d7207cd5691a2d037606e837716fd03de3b78335076603e407b8c6881f300041d9822315320cb463a8c450042360a07bc88d06fe0e141b98a2681c3000412c804117a6088c54c80bf106a1dcc8e686e702122a644458b2101bb01cc3ca87bd01ba34540408db081bb037466e8d1281bb156c26681a081930004046801704d6101404480ed0852449c5e9815d095a108c33f86830d0a033c020817908f625dc41a877305ea0eb41cd80fc816b000400b822301ba02d493780c8816b0004027801717a603b41118a9901c22ddc5be8b832566202c05a8b7a81c3000400b804f01da088c0708bd301122a6407b8d9b021e05c407c40f78002038400b8bd301da088c54c8f2d23c236c2070c001009e005c5e980ed011a02240ae826b01c2451c0a585950812024c07b81ba821f00041118a991e5a368207ccf2d08ce043c6cc8623099a2f2c87a40e19a363454687800104462a6401a810f1a26188c11240dd8002005c07082231532084c06e40f78d3206ca070c0010296079206ec00101da005c5e98223086e129c046815d04d61254453869902810356000822304262a62027c001002e02340ae826b1bae0afc2028dd50375005e00080ed009e0afc049814b01aa48d4046808902ba09ac18e94b31c12179406e80ff0b360a7c23e8445002d037600082bf011a09ac0ae831d0bca52cc04980890896045c23e829f256e183c5b640d5800206ec6eb40cf8002012ca7e842680b315942bf8c3a809f0004076804f02ba1ce402c80cf195a088c54c80d51b16475c6d192b3101636e405a8dca81ab000402c82230191033e00080ed011a088c06a8443089603742cd80cf06820ce41f040dd8002451c0a5801501f20334708819d06820f8206ac00101da02340ae822308fa3bdc06a859b228e052c0ce8015012603dc704800104d60bd41cd8a7106823ea206ac00104464ccc06440598002013c0ae80ed0e72023402c80d5266610a425880dd1a2a000411180e081bb00041118a992612346c0608da1094225ea06ac0d501b9043e68c8dbd1b3e3cb45c040dd8112321206ac05901aa013c643800101da03742cd8429127222b425384bb125d0376000862301da03fc04482231532052c9a884030346096471a81011642007c15c8f1880b303b40278cad01aa022406e8dc9085203fc02c8da281ff000466c859b017d0166000822315324acc405846100b236e468e91e117090166000815d228e052c2018015035611ec11e805881bb000499981170852368c0008223153234747968b8481ab00040ae808d04d60c72046c001008e056c047405981fe0d3ca83404f8002013c43a898e809f00040ad804f0002112c97b80ed011209ac11194fd0259013e000804f23f2052c0ad815d01da1ce4044826b063a473438c813912c6059c2cd899b0fae27042bf8c32809f00040af814b02b6088c064804f00b206ec22592f7011202340ba86bc811b000408b844b011202440b182e305ca0a7c1a183a925cd01660008223019203b42cd80bf26ea10dc02c8090809f0004111814b0192057c0ad80ed04d64c3c046804f0b3602fc21b8059821e02746ac8427149a19f435e899e809f0004111826b01920574076873901122a6422592f7022e11f4a71816302ea1af4027812507ee55ac31a8685095a109c36f80010446032454c8cad0372016444e868b1e5a355a027c00125ee05d435e85d102a6037418680d5066e27e40d2804f0372259a0d2cc5104c62d6a0afc00102b603b413582230bb2057a0b3c00104462a6463c81bd0372048a0afc001025a33cc2f981a4825b000422592f7086e538c9ae408980020574135822304a21134969815f01da07c40ad814b025a02240b3859b25ee4d3432c862d29c60f0c0d2c43726ea109a0b9c0eb01ea0eba096c44d09d64002044c00103e2052c0ad80ed02ba057c969844d04a209ac04482d70b3604b40b9828723ea0c0c17a943703a60f140d28c4082e700040b9825102ba057c07681f102960224226826b25a6166c97b94e3025a045c61a800100960004076815d02be09442138d59021d05ce000815d02be088c0b9412d8002088c0f8814b089a4b4c07680890b3603240ae815f04d6094497b94e3022e054c54c843726ea109c6ac83c5021e0a1c06083711b06361c63881c118f1043e00082230696146a044c00103e2)))) (q (q (ReplayFast.packedGroup 6 0x88c54c801f002e00749a88d8b04b23adc039878f038a0004404822325662a6200ec06d1b160004036826b019e0154072800d1f52100c18a806b002e088c03e804d035a06ac09d801d12ee43648e681bb075a00ac3b9808300810076642800d00da005c75b80e5003a00846448001099a00341118a990abe1bac13681a08043005c6dc8db7199a135c064401d8002321403680e500aa005c1118a99003a20c440480210c4600d40278db8806b119c40b80d11bd6335a010c00104462a649598da0803b321403680e500aa00d40108f51003901f6000800d00da005c13580cf1f52100c0358137035a0136000806d04d6033c7d4831508f60132036c00100fa2f4c0068c8504462a6400f80171d12022c6898109246a449c0368db705421e5c3c9862304da0462045c001002e003403e8bd31d1232141118a99003e022c60a84d101b6035404982bf01c2346a06ac001011601f400b80ed1a36037409e80d481db000404582231532321400b800d00fa2f4c7448c1509a2036c00f80e188c60fea06dc001002e305468780fd224e21d431182a1027603b2045c001002e003403e8bd31d12088c54c80db011600041118a99001a43d43ca87bd04d6005c66484d119be020400285731b3604ec1ee83c902c2023c2c486e72a0a06ea06dc00104462a648f0800c80fb00040068c85002e088c54c807d1d12038408480db1b46478468e41098002005c0068e8904462a6400f8d1320ae366206dc001001a088c54c801f24e200041118a99001a007c00b878f0f261e544048edf1cb6036ca2883590a0a10ec6048cc881b7003400b80da81c3000400b800d00fa321474482231532007c43a813b01c2344c0e58d1c81c3000400682231532007c03687950f7a030404081870afe36e203ec0010896003400b8223153201f466b8c1501822e1c6678f2d199248d443a8cd505ae46e40b7407d80023214084813b10ea024c15f8b8700fa34540708d1a80fb000400682231532007c081806d208601f2084c44b190a04245c38001001a088c54c801f195a529468a410981c22cdc00084d704462a64006801f210e03f408180c1294503f60008d0f246a346a070c00109ae088c54c86230136038468780c91a39038600082231532003400f80e081bf003408182231532007c26b8cdf027e037a06ec00104d60afc07292350126417c07e810901ba185433a40ed8002088c54c800d003e09b493887970f1e395c711907881c3040c0ed407d800200341118a99003e005c6648d9b1b42188c0ed40359b76370c6e28f511b6500360068001001600d46eb800f057e024c0729235044602fc07080f517a6045c21b400d800201f401a82bf012604ec6eb802d04a2039491a800d04d6005c59f8b8d16a6417c10b8ba880fb000400580351bae003c15f809301ca005c06a8b8701c2056201ac00b006a003403e8c84806b0034596800b006a535c0ac40358002002c969826b002e088c01a859101da03e621b80f38002012c43a91270d1e008c05b8e0681db002c2148b230002002c214803517a64b4c2c88559002e088c54c8b2901f22cd4959880f1082128426b944b13a62d5a01ac00b006a10a40768b7716fa000400b822315324acc407884116962d22076c00104462a64005803501a610a41358e8b019e3ea42019351046e096414582f316de0a840f78b770002005c1118a9901da2cec26c8baa81db13340d38b82806b03b401a8b2e81db000400592d304d6005c0258875224e55b40118427016e356498a868f080603b4143817a81db0004005801704d6113411185b10a3500d6591800100164b4c2ac844d002e088c54c8035173a2ce426b89d3210e2e9409f8d91169900d6000801704462a6401a8b3b04662cf201ac4d1006a189c4358225174d01f600091f9089e005c969801102ca41b414680f503060d7c007813301b2046c0478bd3238201f2011c44d2b8e538c0ef80f2801b008c00680cf85da0002006c00b0046362c31b80e500aa005c076810f062a100c0268e0916420bcc8fc819501e6033c19a800c819f002c0118d8b01da11f42ca8637021e2c840ca80cf18f2005c38c840303520cb2067c6370046002c076847d0b2a362c0878b21032a1c6400b8055080606a40e88ff3065a31a2026c00101ca015400b822326ea10dc048804d01e6033c224410f8002008c1358fa881071a0c340809f010503b6acf800a81cb00046eb8fe126e9008e011810f01d9008e0728022822f037430a92b6821f03940058b870047008c59440dd8002005c06e40e58002008c005810f246a045c2258bd308fa15645c18001001603945c241178002005c292800b021e21d406a804b0d1e02dc214826b246a381c2f9867d0d86449c4f480f319e611ec4b9410f80462ddc000810f09ae088c0ee8a98821f008c00b8b168213000400b9649012103e65aa856701f103f6000826b002e0afc6eb8093008e34fa07cc001002e088c54c8b4116aa54bc5c740ed82b2008e005802301d903de0608cf881eb2e1c01840f3949a16b4af0844881db47e462340238016005c0119155170e320460e8c6904ea30ca011c0bf0ab2008c61940e1802e078470e40238002005c01882670362189463f8c1d190213440118c690512387400780911bae0a8464384671e45037604882f30126011c5a840d5862a) (q (ReplayFast.packedGroup 6 0x1da00ec01d001501de0628172808304a461b401d808200740a7802900ed01ee1c88fee80ef0104619402982520d82010c0310b350076020844f003a008401f8025011601ec83b81e08043007402080212c5a0474a4d804b021202240a08b8702d202fc05b80b124da06ca010c04100410076020801d010a00c403b802181be54ac04882130252226a00ec041089e0efc06c80990062113c05f81bb0106022ca4d8855077e00a4099812901d6039c224801b03aa49b40e7801d0382008200ec129003a22b204cc855005200fc04580ab0282113c043949b008202647d2816901ce006c0ea85af039e01a476b8341013727e46414099877e526c07f8132810b016c04c8e1d004a074c06f4077889e00fc012808b0282457403d80ab26f101066c5810f00aa3214227805b0c4a03e404d8b43077e0404042804124de061403b84cd09a2333a0c2c559017d01de06f95a500ed026e64280f9089e043c02a809b004a01ec3e48098813718946408c1d013631ea07cc4290212021c15080f9188e4e8c3e887c5030a320a07cc44f168603e405f4085889e2d0c01f8085011507860a080ab170e05a20ebc0df07c6228a0e9d52b012223620b9c1d300d102160c980be80b7096402d808510aa037c1309422810b001c130808480b705cc136817304be016a03cc34f00f107261a095da8307075c30880908163112c10540ab862a02c40558f7d00d207240c141a1806a0672095c08d01da0c72053c58300aa0684382812b014d07760fc81dc83bf0ce4aed41dd8062002a0edc31306220372066c03f0105014602880cc81270144049409180a20242034c069153103160628a9883a708bc54c406780ce2a620e8c21f153101960328a98804b009454c403f807e2a62082c1050475073639e81d0814b192c05241a19d160682037c06f027103fe0a280fe807b00f416b41538382347a06cc15301b1072e4ff80de838f096c06f41a58c8a0692050c44b014101a601f8068838b02040f541c18432037a0d9c04b084d03be19b80d0807b03bc01e41b18a7e151c94e808e835f4674944808e835b04ec04441a9888e11348c581df08f9069e113819c834b16a42e740d582ba0cec06a406d803e09c403641a18b1e472438290c880db01b40a64001839a00020b6d19f00010036006816d000102560068095000103ee00680fb0001054e0a98000807b00f4000412b801a04aa0cec00d15f6000203cc0790001065e0d78000820b04140004195894e0002037c06f000106368d28000830f003499d4183801a07d20bfc00d191505eeadd800082f31a3c0004177865600020bac00d07cd05ce00695cc82df003471d4167801a358a0b2d3a10001058e0068af082c3003418f415f801a3b3a0aec3cd0001056e8a3800082b3071c0004155981a00020a8d1a1000102b6056800082973f940004141aada000209fc00d273d04f60b08000825b38d40004123a812000208dcfa9000104666c48000822f2f9c000410f99b20002084d127000103f6006926a81f3482c00040f3a2660002076cb930001039642e800081c33c04000404980920002023c0470001037e0068c5a800f003400340dd801a0b1a06dc2c300010356006840a81a7003420840d1801a104a067c00d08190326006829c8147003414b4099801a0a62049c00d048900fe01f800081230034120408f81260002045c08f0001020e04880008103052c000407f82a2000203ec1550001012e025800080db1e5c95f879280b70034631404f809e016c03689f280e701cc25984b7115101ce49684c1114d01b625b89f4809f013c4b0405b898212ec4f8404f82ee2572026c34113d100e6000800d031900d6000804903ee0242015c00d06260c5c2094023800221f402980928043226c00e80c113f230c48ed8039093100760608c3c802f0a6c006c02b001a0084619400d800209ac00e80cf004600341459352801b000400e803504a2003400b8c47190e31a404c8c1c808333346d88d7f01463662011c001006a263c000800b04d6007422680171b1616c49698251001a01ac111804b0852449c01184271ab2146a01ac001001609ac00e92d304a2005c14380d3006a03cc126935e806b000400e800b01a6263a010c001001609ac00e92d304a2005c11181710042034c07c802b803a002ca6b8030804300ac005801d0042535c01a8d4c804300ac0208021189d010600b8cbe806b00041118a99001a05c400f801719fe43d4040879302763b7c965808e805700ac01a8001002e05c41118a99001a0994020801f01821f34016808f237222b2020c00104462a640068171003e01ac00b87870f221f9c03940358002002c00e8429001a09941118a9902e2007c035801729ae00d43c3879121ea13f403940358002088c54c80c1003a002ca6b800d04ca4b4c2ac801f0f9a2e54016808f0276016c6cc402b800205c4005826b003a4b4c1288017044610dc03f80f2803b0074005402181be000200ecc85002e01b4072801d004200ac01a84cd1b16333201ac001002e3354311802104d6033c02a8fa90682100c1118a990ac2332443a80c9032e3f0466b402b8002321403680e5003a008413580cf00aa3ea41a0840304462a6426b8c870c46026c63d88750192065c7e08c8880430154640401d80da0154640800100da09ac067800d1f52) (ReplayFast.packedGroup 6 0x5540d78c87033226ea00cc00b004611ec001802100161cf402a803100ba06bc011844f11de1134079873701920714b1080188047008402a873d004607b4018c00b0042037c02a88ef0e7a00c434d8ed91c7a4a3419f803300a6018c0ed81d880a7000c38c83ad025a0106b1088c68067000c02b844f0daa1c5a018c0210e7a015403086de804323bc02080210006002c01880030016113c02b873d0b36008c029805c8043000c020873d004200cc2cd805902ce2462029c00325a61c62019c003016604d40294021808223bc01080330202000c39e859b00310086001806500421cf4029859b0fde0ecc7f980ae80a7000c02940658006008439e83ad00c2014e072887900a5018690982ad011d014e45f80df07d630ca010c00300161cf402983ad00421cf406f8c3307d60f8445f89191db20604451405380061cf4029859b00bb0174490891f0e82246202ec05d12a21d3c49f405d8e861d2449e4053800600cc0728879119a22fc3a188ca808323bc005873d01fa034c05883a5067601040ee805280af0a5400e40538006125439e859b018e13e42bf8c388083000c018800301620ce419d815f0b360b9c73a403d804600f40d8847c806f02040e1815a8067000c02a806e8033246c021874f1271004e1d380d2801b09e43ff400780f20eda001c033000604a445680370182000e019800b029e001c01f8141011603342258003003a2e1c23e8bd3010e019403381952a12014c4bc816f25ee1b7c93693b1033a18c4006801917a625e4225847d015a032c199801301b20f14353401389c2112c092801304a65842009c0031cee026a006ce1700360ccc07880e7013a231c0de8c790dfa0eca003c03f02820334001801d000e058c034800d13c2005a003cf670b0600fc0458003003a003400b800713c202ac0bc400d8006016c4774007807e0504001801d002e04ac4f081728007002c5e9800700060d7c0088b310016114423e8057002601040058d8b00060d7c0088007163203042c1800d115a00e40e4405780261cf40058d8b005b0cec05840138016362c001835f0022001c0208b190afe030439e871108a2004c0af81df12fe1cf42c18023116622bc39f88b080271cf400580030e2202bc538858302da003639e80030e2211440bb82e900b9001e003804101be1cf400580030e2211445c3847d00460034315822704ae441c0bb82e90cde06dc0c1952b11090036003805700162e1c02080df0e7a362c001871108a200e400981e9033a0054016815d0132061c006807b05a500b60ce802d00721cf45c380231b1629c41f88ff303b604fc1d983b12bb6040412c88ad1dc2083c07b405780161cf42288b870046362c00187110626055401584fb14e21f5432c401388a2002c5c3873d1b16000c388801280831cf40058d8b00061c44228814f019a2e1c0438057020a00ac0c34013814600ac02b400781be002c22880130082001c5c38087020a372a003c013000e0104001871108a201840e08dcb044e583488380e919ae16d46aa8103018201b2030c0130082372c0bb8dc4800f004c0058d8b00061c4422880611a3605dc8838aa5000e16d408f8cf880c3002c6c58d1c80832f4c00540138016000c0098c890176072c0058d8b00060d7c00887e719063f340f48c46802719740058451007e053c0668141170e2f4c01e803903b65804656808700e9000e005803702e2000c22880410026160caa7852d0142018404a812f037604840c68165014e55d2009c037002605d40b880d31235028e0dd817909c2069a009c041000611442c780130eda0f3c05a8257154a028a009c4510006031402080d508a2163c55280e908920344317801281ab05fc051869d11c9034622880e91cf61462062c095006e05c45e980d502ea246a020c03702e2000c2288b8717a6034c0ba80c50082053a062c01102e206ec02b8025037204a40eb40b7837603ea030c58320b202847638151025d01760e68a7107b60f640b6872f023218ac113805d220d015e01181bb14e2020c17481db0d89004e188833b1f8d001e6c58d1680071c1405b8003018a034a001c0b70026034438286f90006025471e81db0e0a02dc00986f901a2000c04a8e3d067e0764003400380064a34030800707ca0f845218a470e6615fc359805500ad02de05b80d18e0a1144284851703ba03bc63c80611b16112499f80d30c8e0344a4f8e3d21c60dba077c1dd0a12089c28b870b0e0a11440778d8b08924cfc069864701a238f4189831104024dbc00640ef83ba092a068c45101f2025407784510492195438580ff01a1024e024803f226a301c198809281ff362c00180ff06de3a9419881db180e020a077c4510e1603bc6c58003061a03e41b780ff9cfe3f6c0918015029503e628b810a81df11440858451012a092432a870b0a2e034606c803903764dbc0bc40c580aa041a04ac00b17a610a404a8451016e160c0ca80c50e1614242878513267e191c30f8035034e005488540c582ee160c6c580d302da29c463c845101b207ea05bc45108f9025604a800b085205dc70785f90092020a04ac60f0c5a3f4404a806108a218b488f824b012b11440d48448804b020c045802522ba387404a80ab044e03ac0bc40b182ba034204cc15d01dd00ee01d822681230574203811a810b00d4049407793c2))) (q (ReplayFast.packedGroup 6 0x118c3118204802b015400880df0012346c58c816b1a1d004606f80311906004400a800700120704000800f163201540168b7d0ab623740238337010900560048637006a000400e801a8023002400887b90f22373c3dd8edf0c6e00c400e815316fd004e00280068023001c2b980c1035a00e2003c0090c6e0074003803301be00240098001006200ea003c00901be0044003803d00aa014c00a957f0025004606f8009001e0e5c009400f801218dc00e4009990a013c00b800f003e05c4590801106be0364004806500d6034c0158036801339c400880df24921edc3dd88091dbe054c68f820f00124acc6a7402b868e0122005d2d300150036015800a800300040064025804a002a001c0030a4d01ae0a2800a80cf05f40054065a9f2002a031c14f001501860008142800b000400240098012002a02ec0032c410166745800a80af000c3fd4053abb2002a028c001172d013e226800a809b000c24a404b80020622024c001120d011e0008918808b0004474404380022902020c003027100f60018db08077000c6d940078006001c6dc40398002062a01bc00719ad00d60038dc48067000c6cc402f8b12002a016c5950015007e0038c8900163a2c619400f801e002c00180071b723a2c689400f8006003c5bd80070016000c7388db91a9a53e4a77400f800e002c00180df16f636e46cc80111ce23a2c0848429001e353468982a11a3e2ffc0864017800e002c0018c85003e00b401780df1b7236647458d130062005c6d940318852002a00bc01723c500be642802d005e00040028c32805f002c0038e8b1b460224214813b0102371466b81c10d2500b6003800b190a00b47458c88805b00b48f08c32805b000c68980df003e47945ca40018002002a014c03f028204ac013401380062dea000c00102e200a400940178f263b7c0a94013800205c401f80f5002e004c00e401781ea00fc045813b010e005c59080010042498c3c7881718f64f3464040178006096400b8087029e03d401f800102e2037c16c88df145600d4022819c802f016c016801711dd00b6000817101ea053c01189e1019a016c013802d118e000c0b8888a805b000c00c808d007e022c000817107ba04e407580e711de00ae07689e1007e022c06683ad03aa01a402688d108f64a743b74027807e05040ce8163276201a2011c00313c200fc045813110f205e4055805b116d006e0038b308003001c6448003003601ac619800b01be01541ee8e8b0b2a000401f808b0046063c02d8495004e082403489e1010e053c0ca8c8300e608444928d4d0ab6353a013c003007e056c09b84950116063c2ca8055004e00d4070833f01860eb43bb4027809e021c0ca4023800630cc000803f02b6006c03580408003000c619800b0b2a006c1ee8023010200040d58a6b0055008e619800b1d1632140018c7f000630cc00580df003609e42ca806b2c42008c4778939004e010a015cc33003637643c98edf003e02f4463818f0f5a022a011c0031866002c00d806b2c42037c745825f026e032445b401b9866002c590926f0033001c64440158006344a009c14f0049003ea9580de800f006400380df00b6008c12e8010800f001c00c82590026194c02d40078032096400580130e7a016c22682570b9a172401e801b002a003c0f18083011606740ed802d005605840c8815b000d00b639e86bf0dbd006e39e800b0032016c226803d0026096412b80351da6067401f8085066e29c200ac0030016004c00c825900b6095c2e4844d10aa1cf400a819d0fa6037c74b801b02ba0cbc0c380cf0162023c1cf80812c4222e200dc73d005e002a00ac0030016004c00c825900b6095c01c873d089a00f42e285c90b9a2154024831302aa06d400d86bf01ae005402a962114e206fc64b40158b9a1cf42e483130d7e002c226803d002600ac5384013805a1cf400983131d260054015800b0032016c226802f807a1b7a009c00b0032016c22686d50e7a0964009802d0062069400a920d014a00bc7c980b680630924049819c805b1cf4005801900b6113401e82590026005421485c901724cbc01686de805f000c11d803b0b35004e00c8013004500b60158099005a055c30f40138006002c00c805b089a1b5400a82590e7a38748948011001e004c4ef835f01063f6c1b44021800631fa00ac0190016008400a802381be071c12f8b5c802b1cf400580190042008c02a8259005e056c04081c500960054024808f00b6065c97280dd012e044c124402f8006002c00c802100b600bc0458041089a064c23e402f8e7a002c00c80210046016c37d805500c20964018802f075644d42e481ba806300fc1d083f9226a1f4c2e48084805f000cb10801904b21cf4017807d06ba0ebc7f986f6805f00fc023808f03464a1c0288333075d008e00182590e32586422686d510e23a8401781e7226a0682010c25910aa44a40938ca48033000c477873d0042015400c815d092a008c1d181910336067c06781592375008e00c80210046002c08b8199017d008e590800318fe008402a8c81000615c4010801901be23bc0118c8500620fe41c8829102f600dc6239639190d00c6266801902ba008439e80cf18d21bbc08a823100ee311a011c0030ae2008400c88ef0e7a18dc375920100460fe4064402382ba015439e811b02f6) (q (ReplayFast.packedGroup 4 0x5c0088573002601c2004c00b002a000400481dd00450026002800900020054003800b1906278403f807701c21b5cb0081d100d2027c02e818f0cfe0524054401d8016016a00dc00b1909005e5908015803a002e0018019000201640318065004a2c8400580de80273a6c025400b8042004400f800b0ab2044402587b10f71004609d8006801f0a84002400980060502003c0030115001600080cc800700fc000c01903ba000c00880df0012003c0008dcf1b3a4ac46dd4003800603b400280090c6e007400880070026065400a8b1916ee2df401680910ab6128402140158022000c0028013032a002406f8dcf0f1e202400a80ed02f6024402686bb00c100560088d031a1d004e07680090c6e007402a805f005e1c9c033813d16322ec460a82a101b60c7407186bb28723412002c1dd000e0014007c0090c6e00740088009000e2df4a488b768007000c0078013002200240038b7d16ee27145c140138022037c00380091b9e1e3c0098da10832366a009c007000a037c0048dcf0f1e20249598dbf1a2a051c016893880070154029802f00260544001801101be00246e7878f00aa001c0028d1b182a4fe46874003802200240038b19166a2ddc0018b8309a2118c0288623103d004e24e801500220024003801301662ddc5c18b352692) (ReplayFast.packedGroup 2 0x280150012001c0018019001e000400b800b13c2007400881730672009c02b88c7008203ac073800d0089004600280090002000c014400b8016000c02b80168017008400a800b00060042007c08d0011000e004800302b500260008063002a017400d8009188e003c00b80df13260532008cf531866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35938 : (runProg 6 (evenMask 217) (s35938,get4 s35938 0) p35938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have good : Claims4 f s35938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z5431,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1648,Z7143,Z1648,Z1648⟩,⟨Z2656,Z7836,Z2656,Z2656⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1115,Z6723,Z1115,Z1115⟩,⟨(R u57 Z2083 57),(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2939 121)⟩,⟨⟨Z671,(R (R Z4831 u8 8) u72 72),Z671,Z671⟩,⟨Z1348,Z6874,Z1348,Z1348⟩,⟨(R Z2353 u38 38),Z7428,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3196⟩,⟨⟨Z790,Z5039,Z790,Z790⟩,⟨Z1517,(R (R Z6998 u34 34) u98 98),Z1517,Z1517⟩,⟨Z2455,(R (R Z7692 u34 34) u98 98),Z2455,Z2455⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R (R Z5568 u56 56) u120 120),Z1019,Z1019⟩,⟨(R Z1791 u33 33),(R (R Z7180 u10 10) u74 74),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2700⟩,⟨⟨(R u27 Z515 27),(R (R Z4739 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1148,(R (R Z6759 u10 10) u74 74),Z1148,Z1148⟩,⟨(R u44 Z2175 44),(R (R Z7278 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z705,(R (R Z4858 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1396 27),(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,Z7455,Z2380,Z2380⟩,Z3219⟩,⟨⟨Z822,(R (R Z5098 u56 56) u120 120),Z822,Z822⟩,⟨Z1539,Z7024,Z1539,Z1539⟩,⟨(R Z2487 u108 108),(R (R Z7739 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5725,Z1038,Z1038⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7201 u10 10) u74 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u44 Z583 44),(R (R Z4759 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1193,Z6794,Z1193,Z1193⟩,⟨(R u44 Z2236 44),Z7318,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z733,(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),Z733,Z733⟩,⟨(R u91 Z1430 91),Z6930,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2412,Z7507,Z2412,Z2412⟩,Z3267⟩,⟨⟨Z904,Z5176,Z904,Z904⟩,⟨(R u27 Z1564 27),(R (R Z7049 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2568,(R (R Z7762 u34 34) u98 98),Z2568,Z2568⟩,Z3475⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3817,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u21 Z1099 21),(R (R Z5849 u56 56) u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1969 37),(R (R Z7234 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2827 u56 56)⟩,⟨⟨(R Z642 u5 5),(R (R Z4796 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6843 u34 34) u98 98),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2311 101),Z7369,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z768,Z4945,Z768,Z768⟩,⟨Z1501,Z6951,Z1501,Z1501⟩,⟨Z2439,Z7559,Z2439,Z2439⟩,Z3297⟩,⟨⟨Z928,(R (R Z5323 u56 56) u120 120),Z928,Z928⟩,⟨Z1617,Z7113,Z1617,Z1617⟩,⟨(R Z2616 u59 59),Z7789,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,Z5452,Z989,Z989⟩,⟨Z1652,Z7149,Z1652,Z1652⟩,(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3876,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1135,Z6737,Z1135,Z1135⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2946⟩,⟨⟨Z679,(R (R Z4840 u8 8) u72 72),Z679,Z679⟩,⟨(R (R Z1356 u74 74) u89 89),Z6890,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2358,Z7438,Z2358,Z2358⟩,Z3200⟩,⟨⟨(R Z801 u8 8),Z5065,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,Z7003,Z1521,Z1521⟩,⟨Z2469,(R (R Z7696 u34 34) u98 98),Z2469,Z2469⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,Z5591,Z1026,Z1026⟩,⟨(R u100 Z1850 100),(R (R Z7186 u10 10) u74 74),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u91 Z541 91),(R (R Z4744 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1152 21),Z6767,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2214,(R (R Z7282 u10 10) u74 74),Z2214,Z2214⟩,(R u121 Z2980 121)⟩,⟨⟨Z712,(R (R Z4873 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1400 27),(R (R Z6912 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,Z7460,Z2389,Z2389⟩,Z3246⟩,⟨⟨(R Z827 u72 72),(R (R Z5123 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1544,Z7028,Z1544,Z1544⟩,⟨(R u121 Z2519 121),(R (R Z7744 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1043 21),(R (R Z5748 u56 56) u120 120),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z7206 u10 10) u74 74),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,Z2796⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4765 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1197 u85 85),Z6801,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7353 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z751,(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),Z751,Z751⟩,⟨(R Z1470 u25 25),(R (R Z6936 u34 34) u98 98),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2420,(R (R Z7522 u34 34) u98 98),Z2420,Z2420⟩,Z3274⟩,⟨⟨Z910,Z5180,Z910,Z910⟩,⟨(R u91 Z1580 91),(R (R Z7058 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,(R (R Z7767 u34 34) u98 98),Z2580,Z2580⟩,Z3496⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3822,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1103 21),(R (R Z5858 u56 56) u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1973 37),(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2845⟩,⟨⟨Z647,(R (R Z4802 u8 8) u72 72),Z647,Z647⟩,⟨Z1238,(R (R Z6847 u34 34) u98 98),Z1238,Z1238⟩,⟨(R u101 Z2320 101),Z7374,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3166⟩,⟨⟨Z773,Z4963,Z773,Z773⟩,⟨Z1505,Z6958,Z1505,Z1505⟩,⟨Z2443,(R (R Z7646 u34 34) u98 98),Z2443,Z2443⟩,Z3306⟩,⟨⟨Z932,Z5354,Z932,Z932⟩,⟨Z1624,(R (R Z7128 u34 34) u98 98),Z1624,Z1624⟩,⟨Z2626,Z7803,Z2626,Z2626⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z5478,Z1002,Z1002⟩,⟨Z1656,Z7165,Z1656,Z1656⟩,Z2677⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3888,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1139,(R (R Z6748 u10 10) u74 74),Z1139,Z1139⟩,⟨Z2117,(R (R Z7262 u10 10) u74 74),Z2117,Z2117⟩,(R u57 Z2951 57)⟩,⟨⟨Z686,(R (R Z4846 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1379 91),Z6895,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R (R Z7445 u34 34) u98 98),Z2368,Z2368⟩,Z3204⟩,⟨⟨Z806,Z5077,Z806,Z806⟩,⟨Z1528,Z7008,Z1528,Z1528⟩,⟨Z2476,Z7702,Z2476,Z2476⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1030,Z5636,Z1030,Z1030⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R Z7191 u10 10) u74 74),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u91 Z550 91),(R (R Z4749 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1164 21),Z6771,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7290 u10 10) u74 74),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3052⟩,⟨⟨(R Z719 u74 74),(R (R Z4880 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1422 91),(R (R Z6916 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z7474,Z2401,Z2401⟩,Z3257⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5141,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1548,(R (R Z7037 u10 10) u74 74),Z1548,Z1548⟩,⟨(R u121 Z2532 121),(R (R Z7754 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3449⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5798 u56 56) u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1939 101),(R (R Z7211 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2800 u120 120)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4777 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1201,Z6826,Z1201,Z1201⟩,⟨(R u37 Z2285 37),(R (R Z7358 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3124 57)⟩,⟨⟨Z755,(R (R Z4903 u8 8) u72 72),Z755,Z755⟩,⟨Z1489,Z6942,Z1489,Z1489⟩,⟨(R Z2430 u103 103),(R (R Z7528 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3283⟩,⟨⟨Z918,(R (R Z5189 u56 56) u120 120),Z918,Z918⟩,⟨(R u91 Z1590 91),Z7073,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2589,Z7773,Z2589,Z2589⟩,Z3521⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3830,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1107,(R (R Z5870 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7243 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z656,(R (R Z4810 u8 8) u72 72),Z656,Z656⟩,⟨(R (R Z1251 u72 72) u120 120),Z6853,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2332,Z7384,Z2332,Z2332⟩,Z3178⟩,⟨⟨Z777,(R (R Z5008 u56 56) u120 120),Z777,Z777⟩,⟨Z1509,Z6983,Z1509,Z1509⟩,⟨(R u44 Z2447 44),(R (R Z7650 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3313⟩,⟨⟨(R u27 Z941 27),Z5382,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,(R (R Z7133 u34 34) u98 98),Z1640,Z1640⟩,⟨(R Z2641 u123 123),Z7807,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R (R Z5528 u56 56) u120 120),Z1008,Z1008⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7176 u10 10) u74 74),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2688⟩,⟨⟨(R u65 Z443 65),(R (R Z4734 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1143 u85 85),(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7267 u10 10) u74 74),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2956 57)⟩,⟨⟨Z695,(R (R Z4852 u8 8) u72 72),Z695,Z695⟩,⟨(R u91 Z1388 91),(R (R Z6902 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,(R (R Z7450 u34 34) u98 98),Z2376,Z2376⟩,Z3208⟩,⟨⟨Z813,Z5085,Z813,Z813⟩,⟨Z1534,Z7014,Z1534,Z1534⟩,⟨(R Z2483 u108 108),(R (R Z7735 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3749,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1034,Z5661,Z1034,Z1034⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R Z7196 u10 10) u74 74),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,Z2762⟩,⟨⟨(R u91 Z558 91),(R (R Z4754 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1181,Z6782,Z1181,Z1181⟩,⟨(R u44 Z2229 44),Z7298,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3093⟩,⟨⟨(R Z723 u74 74),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1426 91),Z6926,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z7482,Z2406,Z2406⟩,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z872 65),Z5165,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1552,(R (R (R (R Z7043 u10 10) u34 34) u74 74) u98 98),Z1552,Z1552⟩,⟨Z2554,(R (R Z7758 u34 34) u98 98),Z2554,Z2554⟩,Z3470⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3811,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1095,Z5820,Z1095,Z1095⟩,⟨(R u37 Z1959 37),(R (R Z7227 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2804⟩,⟨⟨Z628,(R (R Z4784 u8 8) u72 72),Z628,Z628⟩,⟨Z1212,Z6835,Z1212,Z1212⟩,⟨Z2299,Z7362,Z2299,Z2299⟩,(R u121 Z3138 121)⟩,⟨⟨Z760,Z4930,Z760,Z760⟩,⟨(R Z1497 u85 85),Z6947,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2435,Z7543,Z2435,Z2435⟩,Z3291⟩,⟨⟨Z924,(R (R Z5231 u56 56) u120 120),Z924,Z924⟩,⟨(R u91 Z1597 91),Z7090,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u98 98),Z7784,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3859,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1111,Z6719,Z1111,Z1111⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7247 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z666 u69 69),(R (R Z4819 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1329 u25 25),Z6858,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2342,(R (R Z7401 u34 34) u98 98),Z2342,Z2342⟩,Z3192⟩,⟨⟨Z783,Z5029,Z783,Z783⟩,⟨Z1513,(R (R Z6993 u34 34) u98 98),Z1513,Z1513⟩,⟨Z2451,Z7678,Z2451,Z2451⟩,Z3317⟩,⟨⟨(R u91 Z970 91),(R (R Z5404 u56 56) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1644,Z7137,Z1644,Z1644⟩,⟨(R Z2646 u123 123),Z7811,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z5432,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z7144,Z1649,Z1649⟩,⟨Z2662,Z7839,Z2662,Z2662⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3873,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1132,Z6729,Z1132,Z1132⟩,⟨(R u121 Z2093 121),(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z673,(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),Z673,Z673⟩,⟨Z1351,Z6880,Z1351,Z1351⟩,⟨(R Z2354 u38 38),Z7429,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3197⟩,⟨⟨Z796,(R (R Z5052 u56 56) u120 120),Z796,Z796⟩,⟨Z1518,(R (R Z6999 u34 34) u98 98),Z1518,Z1518⟩,⟨Z2463,(R (R Z7693 u34 34) u98 98),Z2463,Z2463⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,(R (R Z5582 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u100 Z1799 100),(R (R Z7182 u10 10) u74 74),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u27 Z518 27),(R (R Z4740 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1149 21),(R (R Z6760 u10 10) u74 74),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2179 44),(R (R Z7279 u10 10) u74 74),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z706,(R (R Z4868 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1397 27),(R (R Z6908 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2381,Z7456,Z2381,Z2381⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z824 u72 72),(R (R Z5111 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1540,Z7025,Z1540,Z1540⟩,⟨(R u57 Z2490 57),(R (R Z7740 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,(R (R Z5734 u56 56) u120 120),Z1039,Z1039⟩,⟨(R u101 Z1891 101),(R (R Z7203 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨Z596,(R (R Z4760 u8 8) u72 72),Z596,Z596⟩,⟨Z1194,Z6795,Z1194,Z1194⟩,⟨(R u44 Z2239 44),(R (R Z7333 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z739,(R (R Z4891 u8 8) u72 72),Z739,Z739⟩,⟨Z1446,Z6932,Z1446,Z1446⟩,⟨Z2414,(R (R Z7512 u34 34) u98 98),Z2414,Z2414⟩,Z3268⟩,⟨⟨Z905,Z5177,Z905,Z905⟩,⟨(R u27 Z1565 27),(R (R Z7050 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2571,(R (R Z7763 u34 34) u98 98),Z2571,Z2571⟩,Z3489⟩⟩,⟨⟨⟨Z181,Z3818,Z181,Z181⟩,⟨(R u21 Z1100 21),Z5852,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1970 37),(R (R Z7235 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2829 u56 56)⟩,⟨⟨(R Z643 u5 5),(R (R Z4797 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1228,(R (R Z6844 u34 34) u98 98),Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z7371,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z770,Z4957,Z770,Z770⟩,⟨Z1502,Z6953,Z1502,Z1502⟩,⟨(R u44 Z2440 44),(R (R Z7633 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3300⟩,⟨⟨Z929,(R (R Z5336 u56 56) u120 120),Z929,Z929⟩,⟨Z1620,Z7116,Z1620,Z1620⟩,⟨(R Z2618 u59 59),Z7794,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z992,(R (R Z5460 u56 56) u120 120),Z992,Z992⟩,⟨Z1653,Z7150,Z1653,Z1653⟩,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R Z326 u5 5),Z3879,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1136,(R (R Z6738 u34 34) u98 98),Z1136,Z1136⟩,⟨(R u121 Z2106 121),(R (R Z7257 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z680,(R (R Z4842 u8 8) u72 72),Z680,Z680⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6891 u34 34) u98 98),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2359,Z7439,Z2359,Z2359⟩,Z3201⟩,⟨⟨(R Z802 u8 8),Z5066,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1524,Z7004,Z1524,Z1524⟩,⟨Z2470,Z7697,Z2470,Z2470⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3696,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1027,Z5596,Z1027,Z1027⟩,⟨(R u100 Z1851 100),(R (R Z7187 u10 10) u74 74),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u91 Z544 91),(R (R Z4745 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1158,Z6768,Z1158,Z1158⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7284 u10 10) u74 74),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨Z713,(R (R Z4874 u8 8) u72 72),Z713,Z713⟩,⟨(R u27 Z1402 27),(R (R Z6913 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z7464,Z2392,Z2392⟩,Z3247⟩,⟨⟨(R Z828 u72 72),Z5125,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1545,Z7029,Z1545,Z1545⟩,⟨(R u121 Z2523 121),(R (R Z7745 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3786,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1044 21),(R (R Z5749 u56 56) u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1933 101),(R (R Z7207 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2797⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4766 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1198 u85 85),(R (R Z6819 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2276,(R (R Z7354 u34 34) u98 98),Z2276,Z2276⟩,(R u57 Z3112 57)⟩,⟨⟨Z752,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),Z752,Z752⟩,⟨Z1476,Z6937,Z1476,Z1476⟩,⟨Z2421,(R (R Z7523 u34 34) u98 98),Z2421,Z2421⟩,Z3276⟩,⟨⟨Z913,(R (R Z5183 u56 56) u120 120),Z913,Z913⟩,⟨(R u91 Z1584 91),Z7059,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,(R (R Z7768 u34 34) u98 98),Z2582,Z2582⟩,Z3508⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u21 Z1104 21),(R (R Z5863 u56 56) u120 120),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1974 37),(R (R Z7239 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2847⟩,⟨⟨Z648,(R (R Z4804 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1248 u72 72),Z6848,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2322 101),Z7375,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3172⟩,⟨⟨Z774,(R (R Z4987 u56 56) u120 120),Z774,Z774⟩,⟨Z1506,(R (R Z6972 u34 34) u98 98),Z1506,Z1506⟩,⟨Z2444,(R (R Z7647 u34 34) u98 98),Z2444,Z2444⟩,Z3309⟩,⟨⟨Z933,(R (R Z5359 u56 56) u120 120),Z933,Z933⟩,⟨Z1626,(R (R Z7129 u34 34) u98 98),Z1626,Z1626⟩,⟨Z2627,Z7804,Z2627,Z2627⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R (R Z5490 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1657,Z7166,Z1657,Z1657⟩,(R u100 Z2681 100)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3890,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1140,(R (R Z6750 u10 10) u74 74),Z1140,Z1140⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7263 u10 10) u74 74),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z687,(R (R Z4847 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1380 91),Z6896,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,(R (R Z7447 u34 34) u98 98),Z2369,Z2369⟩,Z3205⟩,⟨⟨Z807,Z5082,Z807,Z807⟩,⟨Z1529,Z7010,Z1529,Z1529⟩,⟨Z2477,Z7704,Z2477,Z2477⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3743,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,(R (R Z5649 u56 56) u120 120),Z1031,Z1031⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u91 Z554 91),(R (R Z4750 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1167,Z6773,Z1167,Z1167⟩,⟨(R u44 Z2224 44),(R (R Z7291 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z720 u74 74),(R (R Z4882 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1423 91),Z6918,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2402,Z7475,Z2402,Z2402⟩,(R Z3258 u123 123)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z5144 u56 56) u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1549,(R (R Z7038 u10 10) u74 74),Z1549,Z1549⟩,⟨(R Z2537 u97 97),(R (R Z7755 u34 34) u98 98),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3456⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3795,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5799,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1940 101),(R (R Z7212 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z2801 u120 120)⟩,⟨⟨Z618,(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),Z618,Z618⟩,⟨Z1202,(R (R Z6829 u34 34) u98 98),Z1202,Z1202⟩,⟨(R u37 Z2287 37),(R (R Z7359 u34 34) u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z757,Z4904,Z757,Z757⟩,⟨(R (R Z1494 u85 85) u89 89),Z6943,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2432 u103 103),(R (R Z7529 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3285 u56 56)⟩,⟨⟨Z920,Z5199,Z920,Z920⟩,⟨(R u91 Z1591 91),Z7074,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u98 98),Z7774,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3835,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1108,(R (R Z5871 u56 56) u120 120),Z1108,Z1108⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7244 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z657,(R (R Z4811 u8 8) u72 72),Z657,Z657⟩,⟨(R (R Z1252 u72 72) u120 120),Z6854,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2333,Z7388,Z2333,Z2333⟩,Z3180⟩,⟨⟨Z778,Z5021,Z778,Z778⟩,⟨Z1510,Z6986,Z1510,Z1510⟩,⟨(R u44 Z2448 44),Z7673,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u27 Z954 27),Z5383,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,(R (R Z7134 u34 34) u98 98),Z1641,Z1641⟩,⟨(R Z2642 u123 123),Z7808,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3666,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1011,(R (R Z5538 u56 56) u120 120),Z1011,Z1011⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7177 u10 10) u74 74),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u100 Z2689 100)⟩,⟨⟨(R u65 Z447 65),(R (R Z4735 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1144 u85 85),(R (R Z6755 u10 10) u74 74),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7269 u10 10) u74 74),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z699,(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),Z699,Z699⟩,⟨(R u91 Z1390 91),(R (R Z6903 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,(R (R Z7451 u34 34) u98 98),Z2377,Z2377⟩,Z3209⟩,⟨⟨Z815,Z5089,Z815,Z815⟩,⟨Z1535,Z7015,Z1535,Z1535⟩,⟨(R Z2484 u108 108),(R (R Z7736 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3750,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1035,Z5677,Z1035,Z1035⟩,⟨(R u37 Z1879 37),(R (R Z7197 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨Z560,(R (R Z4755 u8 8) u72 72),Z560,Z560⟩,⟨Z1182,(R (R Z6783 u34 34) u98 98),Z1182,Z1182⟩,⟨(R u44 Z2230 44),Z7303,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3096⟩,⟨⟨Z724,(R (R Z4886 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1427 91),Z6927,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,(R (R Z7502 u34 34) u98 98),Z2407,Z2407⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5171,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1554 27),(R (R Z7044 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2559,(R (R Z7759 u34 34) u98 98),Z2559,Z2559⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3813,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1096 21),(R (R Z5839 u56 56) u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2805 u120 120)⟩,⟨⟨Z634,(R (R Z4785 u8 8) u72 72),Z634,Z634⟩,⟨(R Z1222 u8 8),(R (R Z6839 u34 34) u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2304 101),Z7364,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z761,Z4941,Z761,Z761⟩,⟨(R (R Z1498 u85 85) u89 89),Z6948,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u44 Z2436 44),Z7552,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3293⟩,⟨⟨Z925,Z5261,Z925,Z925⟩,⟨(R u91 Z1598 91),(R (R Z7108 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z7785,Z2594,Z2594⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3860,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1112,Z6720,Z1112,Z1112⟩,⟨(R u100 Z2048 100),(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),(R u100 Z2048 100),(R u100 Z2048 100)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z668 u69 69),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6860,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2345,Z7408,Z2345,Z2345⟩,Z3193⟩,⟨⟨Z784,(R (R Z5032 u56 56) u120 120),Z784,Z784⟩,⟨Z1514,(R (R Z6995 u34 34) u98 98),Z1514,Z1514⟩,⟨(R u44 Z2452 44),Z7680,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3319⟩,⟨⟨(R u91 Z971 91),(R (R Z5408 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1645,Z7139,Z1645,Z1645⟩,⟨Z2647,Z7815,Z2647,Z2647⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z982 91),Z5441,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,Z7146,Z1650,Z1650⟩,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3874,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1133,(R (R Z6731 u10 10) u74 74),Z1133,Z1133⟩,⟨(R u121 Z2096 121),(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z674,(R (R Z4836 u8 8) u72 72),Z674,Z674⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6884 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2355 u38 38),(R (R Z7434 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3198⟩,⟨⟨(R Z798 u8 8),Z5062,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,(R (R Z7000 u34 34) u98 98),Z1519,Z1519⟩,⟨Z2464,(R (R Z7694 u34 34) u98 98),Z2464,Z2464⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1022,(R (R Z5583 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u100 Z1801 100),(R (R Z7183 u10 10) u74 74),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u27 Z524 27),(R (R Z4742 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u21 Z1150 21),(R (R Z6761 u10 10) u74 74),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2207,(R (R Z7280 u10 10) u74 74),Z2207,Z2207⟩,(R u121 Z2978 121)⟩,⟨⟨Z707,(R (R Z4869 u8 8) u72 72),Z707,Z707⟩,⟨(R u27 Z1398 27),(R (R Z6909 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z7458,Z2382,Z2382⟩,Z3239⟩,⟨⟨(R Z825 u72 72),Z5115,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1541,Z7026,Z1541,Z1541⟩,⟨(R u57 Z2499 57),(R (R Z7742 u34 34) u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3757,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z5736,Z1040,Z1040⟩,⟨(R u101 Z1892 101),(R (R Z7204 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2784⟩,⟨⟨Z608,(R (R Z4761 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1195 u85 85),(R (R Z6796 u34 34) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2242 44),(R (R Z7343 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z747,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),Z747,Z747⟩,⟨Z1447,Z6934,Z1447,Z1447⟩,⟨Z2415,Z7513,Z2415,Z2415⟩,Z3270⟩,⟨⟨Z906,Z5178,Z906,Z906⟩,⟨(R u27 Z1566 27),(R (R Z7051 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,(R (R Z7765 u34 34) u98 98),Z2574,Z2574⟩,Z3491⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3820,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u21 Z1101 21),(R (R Z5853 u56 56) u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1971 37),(R (R Z7236 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z644 u5 5),(R (R Z4798 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1229,(R (R Z6845 u34 34) u98 98),Z1229,Z1229⟩,⟨(R u101 Z2316 101),Z7372,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3155⟩,⟨⟨Z771,Z4959,Z771,Z771⟩,⟨Z1503,Z6954,Z1503,Z1503⟩,⟨(R u44 Z2441 44),(R (R Z7643 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3302⟩,⟨⟨Z930,Z5345,Z930,Z930⟩,⟨Z1621,(R (R Z7118 u34 34) u98 98),Z1621,Z1621⟩,⟨Z2621,Z7795,Z2621,Z2621⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3645,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z995,Z5462,Z995,Z995⟩,⟨Z1654,Z7151,Z1654,Z1654⟩,Z2675⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1137,Z6743,Z1137,Z1137⟩,⟨(R u121 Z2109 121),(R (R Z7259 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z681,(R (R Z4843 u8 8) u72 72),Z681,Z681⟩,⟨(R (R Z1358 u74 74) u89 89),Z6892,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2361,Z7440,Z2361,Z2361⟩,Z3202⟩,⟨⟨(R Z803 u8 8),Z5070,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1526,Z7006,Z1526,Z1526⟩,⟨Z2471,Z7699,Z2471,Z2471⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3727,Z88,Z88⟩,⟨Z1028,Z5601,Z1028,Z1028⟩,⟨(R u100 Z1854 100),(R (R Z7188 u10 10) u74 74),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u91 Z546 91),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1160 21),(R (R Z6769 u34 34) u98 98),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7286 u10 10) u74 74),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2982 121)⟩,⟨⟨Z717,(R (R Z4876 u8 8) u72 72),Z717,Z717⟩,⟨(R u27 Z1403 27),(R (R Z6914 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,Z7465,Z2394,Z2394⟩,Z3251⟩,⟨⟨(R Z829 u72 72),Z5127,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1546,Z7033,Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R Z7746 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3789,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1046 21),Z5789,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1934 101),(R (R Z7209 u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2798⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4767 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1199,Z6823,Z1199,Z1199⟩,⟨(R u37 Z2278 37),(R (R Z7356 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z753,(R (R Z4901 u8 8) u72 72),Z753,Z753⟩,⟨Z1477,Z6940,Z1477,Z1477⟩,⟨Z2427,(R (R Z7525 u34 34) u98 98),Z2427,Z2427⟩,Z3277⟩,⟨⟨Z914,Z5184,Z914,Z914⟩,⟨(R u91 Z1585 91),Z7060,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z7770,Z2585,Z2585⟩,Z3517⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3824,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),(R (R Z5865 u56 56) u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2011,(R (R Z7240 u10 10) u74 74),Z2011,Z2011⟩,Z2850⟩,⟨⟨Z650,(R (R Z4806 u8 8) u72 72),Z650,Z650⟩,⟨(R Z1249 u120 120),Z6850,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2325,Z7376,Z2325,Z2325⟩,Z3173⟩,⟨⟨Z775,(R (R Z4998 u56 56) u120 120),Z775,Z775⟩,⟨Z1507,Z6976,Z1507,Z1507⟩,⟨Z2445,(R (R Z7648 u34 34) u98 98),Z2445,Z2445⟩,(R Z3311 u120 120)⟩,⟨⟨Z934,Z5366,Z934,Z934⟩,⟨Z1634,(R (R Z7131 u34 34) u98 98),Z1634,Z1634⟩,⟨Z2632,Z7805,Z2632,Z2632⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z5491,Z1005,Z1005⟩,⟨Z1658,(R (R Z7173 u10 10) u74 74),Z1658,Z1658⟩,(R u100 Z2683 100)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3891,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1141,(R (R Z6752 u10 10) u74 74),Z1141,Z1141⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7264 u10 10) u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z691,(R (R Z4850 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1381 91),Z6899,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2370,(R (R Z7448 u34 34) u98 98),Z2370,Z2370⟩,Z3206⟩,⟨⟨Z809,Z5083,Z809,Z809⟩,⟨Z1530,Z7011,Z1530,Z1530⟩,⟨Z2481,Z7719,Z2481,Z2481⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,Z5656,Z1032,Z1032⟩,⟨(R u100 (R Z1867 u98 98) 100),(R (R Z7193 u10 10) u74 74),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u91 Z555 91),(R (R Z4752 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1173,Z6774,Z1173,Z1173⟩,⟨(R u44 Z2226 44),(R (R Z7292 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3074 u59 59)⟩,⟨⟨Z721,(R (R Z4883 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1424 91),(R (R Z6922 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,Z7477,Z2403,Z2403⟩,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z859 65),Z5146,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,(R (R Z7039 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2541,(R (R Z7756 u34 34) u98 98),Z2541,Z2541⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3799,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5803 u56 56) u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R (R Z7213 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2802 u120 120)⟩,⟨⟨Z621,(R (R Z4781 u8 8) u72 72),Z621,Z621⟩,⟨Z1203,Z6830,Z1203,Z1203⟩,⟨(R u37 Z2290 37),(R (R Z7360 u34 34) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z758,Z4910,Z758,Z758⟩,⟨(R (R Z1495 u85 85) u89 89),Z6944,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2433 u103 103),(R (R Z7530 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3288 u56 56)⟩,⟨⟨Z921,Z5201,Z921,Z921⟩,⟨(R u91 Z1592 91),Z7084,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u98 98),Z7775,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3525⟩⟩,⟨⟨⟨Z290,Z3841,Z290,Z290⟩,⟨Z1109,Z6713,Z1109,Z1109⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7245 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z660,(R (R Z4812 u8 8) u72 72),Z660,Z660⟩,⟨(R (R Z1253 u72 72) u120 120),Z6855,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2339,Z7394,Z2339,Z2339⟩,Z3181⟩,⟨⟨Z780,Z5022,Z780,Z780⟩,⟨Z1511,Z6988,Z1511,Z1511⟩,⟨Z2449,Z7674,Z2449,Z2449⟩,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z964 91),Z5390,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,(R (R Z7135 u34 34) u98 98),Z1642,Z1642⟩,⟨(R Z2644 u123 123),Z7809,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨Z1016,Z5540,Z1016,Z1016⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u100 Z2693 100)⟩,⟨⟨(R u65 Z450 65),(R (R Z4736 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1145 u85 85),(R (R Z6756 u10 10) u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2170,(R (R Z7270 u10 10) u74 74),Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨Z700,(R (R Z4856 u8 8) u72 72),Z700,Z700⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6905 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2378,(R (R Z7452 u34 34) u98 98),Z2378,Z2378⟩,Z3210⟩,⟨⟨Z816,Z5090,Z816,Z816⟩,⟨Z1537,Z7022,Z1537,Z1537⟩,⟨Z2485,(R (R Z7737 u34 34) u98 98),Z2485,Z2485⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3752,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1036,(R (R Z5689 u56 56) u120 120),Z1036,Z1036⟩,⟨(R u37 Z1880 37),(R (R Z7198 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z565,(R (R Z4756 u8 8) u72 72),Z565,Z565⟩,⟨Z1183,Z6784,Z1183,Z1183⟩,⟨(R u44 Z2233 44),Z7309,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z726,(R (R Z4887 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1428 91),Z6928,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,Z7503,Z2409,Z2409⟩,Z3264⟩,⟨⟨Z883,(R (R Z5174 u56 56) u120 120),Z883,Z883⟩,⟨(R u27 Z1558 27),(R (R Z7045 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2563,(R (R Z7760 u34 34) u98 98),Z2563,Z2563⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3814,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1097 21),(R (R Z5847 u56 56) u120 120),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1961 37),(R (R Z7230 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2806⟩,⟨⟨(R Z639 u5 5),(R (R Z4792 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6840 u34 34) u98 98),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),Z7365,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z764,Z4943,Z764,Z764⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6949 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2437,Z7554,Z2437,Z2437⟩,Z3294⟩,⟨⟨Z926,Z5282,Z926,Z926⟩,⟨Z1606,Z7110,Z1606,Z1606⟩,⟨Z2600,Z7786,Z2600,Z2600⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3861,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1113,(R (R Z6721 u34 34) u98 98),Z1113,Z1113⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z669 u69 69),(R (R Z4826 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1331 u10 10) u25 25),Z6862,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2348,(R (R Z7424 u34 34) u98 98),Z2348,Z2348⟩,Z3194⟩,⟨⟨Z787,Z5033,Z787,Z787⟩,⟨Z1515,(R (R Z6996 u34 34) u98 98),Z1515,Z1515⟩,⟨(R u44 Z2453 44),(R (R Z7688 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3326⟩,⟨⟨(R u91 Z973 91),(R (R Z5412 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,Z7140,Z1646,Z1646⟩,⟨Z2649,Z7816,Z2649,Z2649⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z5443,Z985,Z985⟩,⟨Z1651,Z7147,Z1651,Z1651⟩,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3875,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1134,Z6736,Z1134,Z1134⟩,⟨(R u121 Z2100 121),(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z675,(R (R Z4838 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1355 u89 89),Z6887,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2356,Z7435,Z2356,Z2356⟩,Z3199⟩,⟨⟨(R Z799 u8 8),Z5064,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1520,Z7001,Z1520,Z1520⟩,⟨Z2465,(R (R Z7695 u34 34) u98 98),Z2465,Z2465⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5587,Z1025,Z1025⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7185 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u27 Z531 27),(R (R Z4743 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1151 21),(R (R Z6762 u10 10) u74 74),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2211,(R (R Z7281 u10 10) u74 74),Z2211,Z2211⟩,(R u121 Z2979 121)⟩,⟨⟨Z711,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),Z711,Z711⟩,⟨(R u27 Z1399 27),(R (R Z6911 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,Z7459,Z2388,Z2388⟩,Z3245⟩,⟨⟨Z826,Z5116,Z826,Z826⟩,⟨Z1542,Z7027,Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R (R Z7743 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,(R (R Z5747 u56 56) u120 120),Z1041,Z1041⟩,⟨(R u101 Z1901 101),(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2788⟩,⟨⟨(R Z612 u74 74),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1196 u85 85),Z6800,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7349,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z749,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),Z749,Z749⟩,⟨(R u21 Z1455 21),Z6935,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2418,Z7519,Z2418,Z2418⟩,Z3271⟩,⟨⟨Z909,(R (R Z5179 u56 56) u120 120),Z909,Z909⟩,⟨(R u27 Z1570 27),(R (R Z7052 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2578,(R (R Z7766 u34 34) u98 98),Z2578,Z2578⟩,Z3495⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3821,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u21 Z1102 21),(R (R Z5857 u56 56) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1972 37),(R (R Z7237 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2831 u56 56)⟩,⟨⟨Z645,(R (R Z4801 u8 8) u72 72),Z645,Z645⟩,⟨Z1232,(R (R Z6846 u34 34) u98 98),Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z7373,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3158⟩,⟨⟨Z772,(R (R Z4962 u56 56) u120 120),Z772,Z772⟩,⟨Z1504,Z6957,Z1504,Z1504⟩,⟨(R u44 Z2442 44),(R (R Z7644 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3303⟩,⟨⟨Z931,(R (R Z5348 u56 56) u120 120),Z931,Z931⟩,⟨Z1622,Z7119,Z1622,Z1622⟩,⟨Z2623,Z7796,Z2623,Z2623⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,Z5474,Z1001,Z1001⟩,⟨Z1655,Z7158,Z1655,Z1655⟩,(R u100 Z2676 100)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3883,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1138,Z6744,Z1138,Z1138⟩,⟨(R Z2112 u97 97),(R (R Z7260 u10 10) u74 74),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2950 57)⟩,⟨⟨Z685,(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),Z685,Z685⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6893,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2367,(R (R Z7444 u34 34) u98 98),Z2367,Z2367⟩,Z3203⟩,⟨⟨Z804,Z5072,Z804,Z804⟩,⟨Z1527,Z7007,Z1527,Z1527⟩,⟨Z2475,Z7700,Z2475,Z2475⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z5606,Z1029,Z1029⟩,⟨(R u100 Z1863 100),(R (R Z7190 u10 10) u74 74),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u91 Z548 91),(R (R Z4748 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1162 21),Z6770,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7289 u10 10) u74 74),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z2998⟩,⟨⟨(R Z718 u74 74),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1421 91),(R (R Z6915 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,Z7466,Z2398,Z2398⟩,Z3252⟩,⟨⟨Z830,Z5136,Z830,Z830⟩,⟨Z1547,Z7036,Z1547,Z1547⟩,⟨(R u121 Z2529 121),(R (R Z7747 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5793,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1935 101),(R (R Z7210 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2799⟩,⟨⟨(R Z616 u108 108),(R (R Z4776 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1200 u85 85),Z6824,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2281 37),(R (R Z7357 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z754,(R (R Z4902 u8 8) u72 72),Z754,Z754⟩,⟨Z1483,Z6941,Z1483,Z1483⟩,⟨(R Z2429 u103 103),(R (R Z7526 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3280⟩,⟨⟨Z916,(R (R Z5187 u56 56) u120 120),Z916,Z916⟩,⟨(R u91 Z1586 91),(R (R Z7072 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),Z7771,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3519⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3825,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1106,(R (R Z5869 u56 56) u120 120),Z1106,Z1106⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7242 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z651,(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),Z651,Z651⟩,⟨(R (R Z1250 u72 72) u120 120),Z6851,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2329,Z7383,Z2329,Z2329⟩,Z3174⟩,⟨⟨Z776,Z5005,Z776,Z776⟩,⟨Z1508,(R (R Z6982 u34 34) u98 98),Z1508,Z1508⟩,⟨(R u44 Z2446 44),(R (R Z7649 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3312 u120 120)⟩,⟨⟨Z935,(R (R Z5369 u56 56) u120 120),Z935,Z935⟩,⟨Z1635,(R (R Z7132 u34 34) u98 98),Z1635,Z1635⟩,⟨Z2639,Z7806,Z2639,Z2639⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R (R Z5505 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1765,(R (R Z7174 u10 10) u74 74),Z1765,Z1765⟩,(R u100 Z2687 100)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4733 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1142 u85 85),(R (R Z6753 u10 10) u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7266 u10 10) u74 74),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z694 u10 10),(R (R Z4851 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1387 91),(R (R Z6901 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,(R (R Z7449 u34 34) u98 98),Z2371,Z2371⟩,Z3207⟩,⟨⟨Z810,(R (R Z5084 u56 56) u120 120),Z810,Z810⟩,⟨Z1533,Z7013,Z1533,Z1533⟩,⟨(R Z2482 u108 108),(R (R Z7733 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3747,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1033,(R (R Z5659 u56 56) u120 120),Z1033,Z1033⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z7194 u10 10) u74 74),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,Z2753⟩,⟨⟨(R u91 Z557 91),(R (R Z4753 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1180,Z6775,Z1180,Z1180⟩,⟨(R u44 Z2227 44),(R (R Z7297 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3089⟩,⟨⟨(R Z722 u74 74),(R (R Z4884 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1425 91),Z6923,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,Z7478,Z2404,Z2404⟩,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z866 65),Z5158,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1551,(R (R Z7041 u10 10) u74 74),Z1551,Z1551⟩,⟨Z2548,(R (R Z7757 u34 34) u98 98),Z2548,Z2548⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3810,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5819 u56 56) u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1957 u98 98),(R (R Z7214 u10 10) u74 74),(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R Z2803 u120 120)⟩,⟨⟨Z622,(R (R Z4783 u8 8) u72 72),Z622,Z622⟩,⟨Z1206,Z6833,Z1206,Z1206⟩,⟨(R u37 Z2291 37),(R (R Z7361 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z759,Z4914,Z759,Z759⟩,⟨(R Z1496 u89 89),Z6945,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2434 u103 103),Z7536,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3290 u56 56)⟩,⟨⟨Z922,(R (R Z5204 u56 56) u120 120),Z922,Z922⟩,⟨(R u91 Z1596 91),(R (R Z7085 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),Z7782,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3854,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1110,(R (R Z6714 u10 10) u74 74),Z1110,Z1110⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7246 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R Z2858 u103 103)⟩,⟨⟨(R Z665 u69 69),(R (R Z4814 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z6857,Z1307,Z1307⟩,⟨Z2341,Z7400,Z2341,Z2341⟩,Z3186⟩,⟨⟨Z781,Z5026,Z781,Z781⟩,⟨Z1512,(R (R Z6992 u34 34) u98 98),Z1512,Z1512⟩,⟨Z2450,Z7675,Z2450,Z2450⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z967 91),(R (R Z5399 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,(R (R Z7136 u34 34) u98 98),Z1643,Z1643⟩,⟨(R Z2645 u123 123),Z7810,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z5541,Z1018,Z1018⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7179 u10 10) u74 74),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R Z2695 u120 120)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4737 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1146 u85 85),(R (R Z6758 u10 10) u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2172 44),(R (R Z7271 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z701,(R (R Z4857 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1395 27),(R (R Z6906 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,Z7453,Z2379,Z2379⟩,Z3211⟩,⟨⟨Z819,Z5091,Z819,Z819⟩,⟨Z1538,Z7023,Z1538,Z1538⟩,⟨(R Z2486 u108 108),(R (R Z7738 u34 34) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3753,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,Z5691,Z1037,Z1037⟩,⟨(R u37 Z1885 37),(R (R Z7199 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨Z570,(R (R Z4757 u8 8) u72 72),Z570,Z570⟩,⟨Z1184,Z6787,Z1184,Z1184⟩,⟨(R u44 Z2235 44),(R (R Z7310 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3100 u123 123)⟩,⟨⟨Z728,(R (R Z4888 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1429 91),Z6929,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,Z7506,Z2411,Z2411⟩,Z3265⟩,⟨⟨Z898,Z5175,Z898,Z898⟩,⟨(R u27 Z1560 27),(R (R Z7047 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2565 u34 34),(R (R Z7761 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3473⟩⟩,⟨⟨⟨Z175,Z3816,Z175,Z175⟩,⟨(R u21 Z1098 21),(R (R Z5848 u56 56) u120 120),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1962 37),(R (R Z7232 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2824⟩,⟨⟨(R Z640 u5 5),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6842 u34 34) u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),Z7367,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z765,Z4944,Z765,Z765⟩,⟨Z1500,Z6950,Z1500,Z1500⟩,⟨Z2438,Z7555,Z2438,Z2438⟩,Z3296⟩,⟨⟨Z927,Z5292,Z927,Z927⟩,⟨Z1608,Z7112,Z1608,Z1608⟩,⟨Z2604,Z7788,Z2604,Z2604⟩,Z3548⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,Z6722,Z1114,Z1114⟩,⟨(R u57 Z2076 57),(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z670 u69 69),(R (R Z4827 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1344,Z6870,Z1344,Z1344⟩,⟨(R Z2351 u38 38),Z7426,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3195⟩,⟨⟨Z789,(R (R Z5038 u56 56) u120 120),Z789,Z789⟩,⟨Z1516,(R (R Z6997 u34 34) u98 98),Z1516,Z1516⟩,⟨(R u44 Z2454 44),(R (R Z7691 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3331⟩,⟨⟨(R u91 Z977 91),(R (R Z5414 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,Z7142,Z1647,Z1647⟩,⟨Z2651,Z7835,Z2651,Z2651⟩,Z3599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35938 ok35938)
