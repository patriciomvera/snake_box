import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 102266258800686) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 120955406614536) (lf 1794243) (lf 1794243)) (node (lf 1639370194860933164) (lf 8191345250811324891172) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 774704907278172292) (lf 774704907143184412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130854635823270) (lf 139654889193596) (lf 130854635823270) (lf 130854635823270)) (node (lf 6510272537) (lf 114358605185036) (lf 6510272537) (lf 6510272537)) (node (lf 7852433461) (lf 8560289163674697580624) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477261) (lf 131954483036212) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 1080987067146305576) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 127554355527716) (lf 122610245099679) (lf 122610245099679)) (lf 8523849825)) (node (node (lf 123708011454621) (lf 138554572365948) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 1144050658216755320) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 7674638252865355120666) (lf 1892455) (lf 1892455)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 116560715481146) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712209) (lf 8191345235418162102280) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 129754989428796) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080579607) (lf 1116978478823964700) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607917) (lf 9150539907251877609496) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853147) (lf 8117459182130410602508) (lf 14832853147) (lf 14832853147)) (lf 136905574121656)) (node (node (lf 121508719763613) (lf 1008913531800387648) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 9150611975841031946284) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 122057602613296) (lf 6510338129) (lf 6510338129)) (lf 3252619)) (node (node (lf 55528357437477) (lf 125354526933016) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362543137) (lf 1080990369707769956) (lf 4362543137) (lf 4362543137)) (node (lf 1044962122311188646) (lf 8560027928508030550048) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408193))) (node (node (node (lf 73735) (lf 12080734260) (lf 73735) (lf 73735)) (node (lf 33538124849165) (lf 15034024032) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 120955675049996) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374702) (lf 127558247841886) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 88520954929289) (lf 878296496611885096) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675520925860) (lf 9150395794262824747036) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12839492372788973043740) (lf 8707908114877520871436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16846250171)) (node (node (lf 86441664369572614550798358) (lf 16107765955) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570810909) (lf 8265006135112823734324) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 130855172161606) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211535)) (node (node (lf 125905692565637) (lf 16107405340) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 8559919828922833928200) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 8560136014899087638560) (lf 132506789404841) (lf 132506789404841)) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 1966219) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877965025444) (lf 125359358771296) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16376365269) (lf 8117288045344570212364) (lf 16376365269) (lf 16376365269)) (node (lf 1085497268139327664) (lf 8781650074967428808752) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120409073885339) (lf 1035935128222482476) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543145) (lf 1117024659453181980) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 96767761055776) (lf 69825498701911) (lf 69825498701911)) (lf 1139548161054703804)) (node (node (lf 35736342749209) (lf 131956428857440) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 1080987068756918336) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930430971941) (lf 7674566195271317061658) (lf 59930430971941) (lf 59930430971941)) (lf 3326241)) (node (node (lf 15503515811) (lf 126455112319016) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 6936669400828223897608) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 7674638258362913259556) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342685)))) (node (node (node (node (lf 1161947396767268868) (lf 3342701) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 97318121824421) (lf 117659421818926) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925259) (lf 130851011411976) (lf 1925259) (lf 1925259)) (node (lf 132507057873125) (lf 8781650068370359042084) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 774704907278172292) (lf 878304192388087836) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 8264852997332330070040) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 129751768203276) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 8707863122861712195676) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478164998020239958042) (lf 878307492936286266) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105016045559963) (lf 1144046258022760488) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973726) (lf 1540156) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 8523620417)) (node (node (lf 1008911880453079196) (lf 1135043458626453624) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 9298167936022699835476) (lf 12819325087) (lf 12819325087)) (node (lf 13208364209916567371814) (lf 8117414153830718210074) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3309953) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 138550948364346) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 184724396580942) (lf 8707863076682223829000) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 127556637229126) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671562903) (lf 1144000076588236828) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328744) (lf 7084261378811794538524) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569883) (lf 8781541968785162420236) (lf 14698569883) (lf 14698569883)) (lf 2056315)) (node (node (lf 990895282853224602) (lf 131954483134528) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860085) (lf 131954818531374) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 108864268189756) (lf 6510321697) (lf 6510321697)) (lf 3178761)) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691421857) (lf 1117024664419237990) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 114359947362336) (lf 66527500755045) (lf 66527500755045)) (lf 3227973))) (node (node (node (lf 581639) (lf 13087801408) (lf 581639) (lf 581639)) (node (lf 11068532865974057410596) (lf 16644636792) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14430134419) (lf 130851279847436) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 8117459201921619902512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165808427158) (lf 1008913530189774888) (lf 101165808427158) (lf 101165808427158)) (node (lf 1396149973103722518) (lf 9297996768450533867548) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 123709890977949) (lf 1261594) (lf 123709890977949) (lf 123709890977949)) (lf 8389615725)) (node (node (lf 122606352326807) (lf 1008922877850550356) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 1135017069340753972) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709823778976) (lf 129756331606096) (lf 123709823778976) (lf 123709823778976)) (lf 3326223)) (node (node (lf 8412490009117514285188) (lf 92369580261406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 21743960068) (lf 1114120) (lf 21743960068) (lf 21743960068)) (node (lf 132506789388489) (lf 8560280130087163756576) (lf 132506789388489) (lf 132506789388489)) (lf 3211601))) (node (node (node (lf 900803497552822404) (lf 16912572540) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 6493992581253686394892) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 8560280145480326545468) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 1144008872681259052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 8265006123018195828766) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 120957017227296) (lf 69825364418591) (lf 69825364418591)) (lf 2089087)) (node (node (lf 53328528777241) (lf 1135030260728823904) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401632412) (lf 1117024661869101120) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 107598678076773038304280612) (lf 6493992588950267789338) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375401)) (node (node (lf 8486285992611741450374) (lf 139649252048936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 6493974564656153624584) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960547) (lf 8781442902787499622436) (lf 7449960547) (lf 7449960547)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 139649654702126) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 8117414143935113560072) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639725) (lf 120958090969136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 148439304618014) (lf 109964250284060) (lf 148439304618014) (lf 148439304618014)) (node (lf 1369129474381430824) (lf 9150395792063801491480) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 8117360102938608271372) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 8781695136252470034526) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521223397517) (lf 1135014320964337722) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222637210) (lf 7084387488397454164012) (lf 104466222637210) (lf 104466222637210)) (node (lf 1843297) (lf 1818718) (lf 1843297) (lf 1843297)) (lf 8120967233)) (node (node (lf 11208532131) (lf 1144052856904466556) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 9150593984532266614870) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643271) (lf 8117504225823265783834) (lf 128108608643271) (lf 128108608643271)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 10604339230) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 123158187999296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131956429430984) (lf 84671790792716) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735787) (lf 122059750096976) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642899) (lf 878307491057238046) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286629) (lf 6641602571436743295004) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294557) (lf 8707800028486463782924) (lf 51133398294557) (lf 51133398294557)) (lf 8523833403)) (node (node (lf 2214846491) (lf 1135014321366990912) (lf 2214846491) (lf 2214846491)) (node (lf 35738221977645) (lf 1135039059170656302) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510223393) (lf 127555966140476) (lf 6510223393) (lf 6510223393)) (lf 3326217)) (node (node (lf 125906229436579) (lf 95667980976156) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557105825) (lf 76974940848136) (lf 106115557105825) (lf 106115557105825)) (node (lf 1621361843598311524) (lf 129753110380576) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 123159530176596) (lf 103915728511117) (lf 103915728511117)) (node (lf 696403) (lf 7674539165976971395084) (lf 696403) (lf 696403)) (node (lf 132507191877809) (lf 8117504237917893689392) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 9371810766343270563868) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 114359544709146) (lf 123709890928797) (lf 123709890928797)) (lf 8389369917)) (node (node (lf 8191210140627843104918) (lf 1135023667417153620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021021) (lf 8265006138411358617658) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 130856648556636) (lf 15772475619) (lf 15772475619)) (lf 3195163)) (node (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 1468220762757849094) (lf 114358336749576) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136905372803273) (lf 108862657576996) (lf 136905372803273) (lf 136905372803273)) (lf 3342673))) (node (node (node (lf 900812294652502148) (lf 878287699444989976) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (node (lf 122060220809366) (lf 8117306059743079727116) (lf 122060220809366) (lf 122060220809366)) (node (lf 137455329886418) (lf 8560280150977884684358) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 8043618172539877081226) (lf 131954482987054) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 1117024659587399710) (lf 12416622761) (lf 12416622761)) (node (lf 105785658223678075989245982) (lf 130852622024736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 140204578824415)) (node (node (lf 10625756967207516209176) (lf 131956697751652) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 1026937276695609428) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 8191093043734633545754) (lf 134706081112293) (lf 134706081112293)) (lf 3440943)) (node (node (lf 26940786663433) (lf 13423181868) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 90169080578056) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846266603) (lf 8781496945983028166692) (lf 16846266603) (lf 16846266603)) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 123157382692916) (lf 128104984289445) (lf 128104984289445)) (node (lf 647239) (lf 8707754990291166740488) (lf 647239) (lf 647239)) (node (lf 139104127590573) (lf 130853695766576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 131954818351128) (lf 106114751783081) (lf 106114751783081)) (node (lf 104576584825608357357961242) (lf 8781442889593360089100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 991337)) (node (node (lf 121506572230797) (lf 954868683447631936) (lf 121506572230797) (lf 121506572230797)) (node (lf 137451705688218) (lf 1008916279237279788) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332690051105) (lf 103365904662576) (lf 53332690051105) (lf 53332690051105)) (lf 1729450434685042752)) (node (node (lf 55528088969251) (lf 105563317338136) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592289) (lf 1144046261780856928) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526599) (lf 8560289133987883630618) (lf 131407143526599) (lf 131407143526599)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 11543863340) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430984) (lf 96766418878476) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773485231) (lf 122060555403356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7895918115861830975622) (lf 131954482855966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 1080959578549895196) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718556701) (lf 8781641047976964751372) (lf 68725718556701) (lf 68725718556701)) (lf 16980598971)) (node (node (lf 6375612447) (lf 117661167542358) (lf 6375612447) (lf 6375612447)) (node (lf 68723839311917) (lf 8264979113515059462196) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212065) (lf 120959567364166) (lf 123710025212065) (lf 123710025212065)) (lf 3260685)) (node (node (lf 125906229469349) (lf 13423050780) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305118368) (lf 6936606350433440595976) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608659657) (lf 8781442900588476366880) (lf 128108608659657) (lf 128108608659657)) (lf 3293511))) (node (node (node (lf 1188963496369373188) (lf 15301959780) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 138552693194836) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283858) (lf 6051252709085342334988) (lf 134155184283858) (lf 134155184283858)) (node (lf 132506789224625) (lf 8707854091473201627184) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404368998033204142098) (lf 878304193461829676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 1080987066340999196) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520860) (lf 129752707727386) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664527069)) (node (node (lf 1318945) (lf 1135024766928781398) (lf 1318945) (lf 1318945)) (node (lf 106115557073053) (lf 9298167921729048674362) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 129757942218856) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 11745435815) (lf 136350046027806) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 129751499767816) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579048063144) (lf 127554355527716) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178845))) (node (node (node (lf 147336437276676) (lf 954870333587488792) (lf 147336437276676) (lf 147336437276676)) (node (lf 104465417232550) (lf 16913399932) (lf 104465417232550) (lf 104465417232550)) (node (lf 6510272597) (lf 8781388846397831544844) (lf 6510272597) (lf 6510272597)) (node (lf 8389566549) (lf 8707863110767084290118) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521691) (lf 109964250480692) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 1080966176425066536) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 108862657576996) (lf 140202833862871) (lf 140202833862871)) (lf 140204511707326)) (node (node (lf 123705863954585) (lf 1117019164512288870) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 1135030264822464608) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021611234) (lf 114359544709146) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211569)) (node (node (lf 31338833158153) (lf 125355869110316) (lf 31338833158153) (lf 31338833158153)) (node (lf 745551) (lf 8707601867903835865096) (lf 745551) (lf 745551)) (node (lf 68726792478821) (lf 8117504231320823922724) (lf 68726792478821) (lf 68726792478821)) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582308) (lf 105564793733166) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925315) (lf 122054918258696) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517228) (lf 8707854084876131860516) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 85771370446980) (lf 878296495806578716) (lf 85771370446980) (lf 85771370446980)) (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 120955675049996) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 8781650092559614853200) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521677) (lf 1116999922052169780) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 1080989266169593896) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 129753378816036) (lf 140202699612319) (lf 140202699612319)) (lf 8523849793)) (node (node (lf 123708011454617) (lf 138554572824700) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 8265105231896812109908) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 8191147086930162090010) (lf 61029942616135) (lf 61029942616135)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 128105521225897) (lf 123157785346106) (lf 128105521225897) (lf 128105521225897)) (node (lf 184724396580942) (lf 8560280116893024223240) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135039063399366828) (lf 130854501072956) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607913) (lf 8265105198911463276568) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070931) (lf 8191246158425383026700) (lf 14967070931) (lf 14967070931)) (lf 16712106168)) (node (node (lf 121508719730829) (lf 1026927930309902400) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 7822284274044454305838) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689952801) (lf 127555160834096) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 55528894308389) (lf 16107372568) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362477601) (lf 1117024664285020260) (lf 4362477601) (lf 4362477601)) (node (lf 1071984270166769830) (lf 8707601881097975398432) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 12483387450) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 15302459492) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698586323) (lf 122055186694156) (lf 14698586323) (lf 14698586323)) (node (lf 1144046262788341934) (lf 130856782774366) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 101715631349897) (lf 878300894658461736) (lf 101715631349897) (lf 101715631349897)) (node (lf 134153036562613) (lf 9297969746852769595420) (lf 134153036562613) (lf 134153036562613)) (node (lf 12839492374438441811996) (lf 8781713105571002810380) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846119099)) (node (node (lf 88521357615255) (lf 136352865214584) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570745373) (lf 9298023803242437673012) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709958095008) (lf 120960238452816) (lf 123709958095008) (lf 123709958095008)) (lf 3244303)) (node (node (lf 125906229436549) (lf 136349911810076) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 84671522357256) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 8707755003485306273824) (lf 136904835915977) (lf 136904835915977)) (lf 3260747))) (node (node (node (lf 110511187370117) (lf 1966275) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062946280693858444) (lf 126458870415456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 8191075021639542636556) (lf 1761367) (lf 1761367)) (node (lf 1666398940121808978) (lf 8707908134668730171440) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 102815008776339) (lf 131954482970668) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 1144046257217454108) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 103364830920736) (lf 53332690001951) (lf 53332690001951)) (lf 1139548161054572732)) (node (node (lf 53328528793625) (lf 131956429316192) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084401006900703232156) (lf 9150593972437638709312) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7047258149) (lf 8117288053041151606810) (lf 7047258149) (lf 7047258149)) (lf 3457315)) (node (node (lf 11745419399) (lf 16107503656) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 8117261021547782684680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 8117360116132747804708) (lf 1925227) (lf 1925227)) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 123156980039726) (lf 92919941079177) (lf 92919941079177)) (node (lf 128657491771530) (lf 8117360100739585015816) (lf 128657491771530) (lf 128657491771530)) (node (lf 139104396091627) (lf 103365904662576) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 148437157003270) (lf 864776899690758172) (lf 148437157003270) (lf 148437157003270)) (node (lf 35737416605737) (lf 8412426949922274918424) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967193) (lf 130851279847436) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 8781650099156684619868) (lf 16980549861) (lf 16980549861))) (node (node (lf 85837127663781805736280076) (lf 109964250529850) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001528627387) (lf 6862999537914772619308) (lf 138001528627387) (lf 138001528627387)) (node (lf 1144037465621479582) (lf 1622086) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 8389599329)) (node (node (lf 1008911880453079192) (lf 1144050654123114616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 9298185950421209350228) (lf 17114325179) (lf 17114325179)) (node (lf 13208337187768711561254) (lf 8560136011600552755226) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3408183))) (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 13423345728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 184724396580942) (lf 8781650052977196253192) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 129755660517446) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893319) (lf 1144021518205829148) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880044) (lf 8264852999531353325596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16846119067) (lf 8117504218126684389388) (lf 16846119067) (lf 16846119067)) (lf 8523849851)) (node (node (lf 990895282651873420) (lf 1116998270033264704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33539064438813) (lf 8265096203806836424750) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 114361826410556) (lf 6510321745) (lf 6510321745)) (lf 3211529)) (node (node (lf 99517145063587) (lf 86871887822876) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691323553) (lf 1135043461646352504) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 120957017227296) (lf 57731273498665) (lf 57731273498665)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 1638539) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 16913072252) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 5903651734897633214476) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 8191246178216592326704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165338640520) (lf 1026927928699289640) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564857) (lf 8265006121918684200988) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 96767358402586) (lf 139103053766869) (lf 139103053766869)) (lf 68727732019261)) (node (node (lf 122608365609119) (lf 131955623551060) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665309) (lf 9298167918430513791028) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 130855843250256) (lf 6913040483) (lf 6913040483)) (lf 3391763)) (node (node (lf 8412526037914533249156) (lf 95668115193886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 21744091140) (lf 96766150443016) (lf 21744091140) (lf 21744091140)) (node (lf 136904835899593) (lf 8707908125872637149216) (lf 136904835899593) (lf 136904835899593)) (lf 3244369))) (node (node (node (lf 900812293645844612) (lf 16913031292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 6936714439023520940044) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 8781641074365243818044) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 1144021519279570988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 9150449838557864919070) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 122056528871456) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8523735135)) (node (node (lf 53330676293657) (lf 1135030264486920288) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298010295745849426076) (lf 1135039060378615872) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132963) (lf 6936714446720102334490) (lf 130307766132963) (lf 130307766132963)) (lf 3457321)) (node (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 6936696422425988169736) (lf 128107132035209) (lf 128107132035209)) (node (lf 8255299691) (lf 7305757420083579682852) (lf 8255299691) (lf 8255299691)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 102266661453876) (lf 128104447402121) (lf 128104447402121)) (node (lf 663631) (lf 8191201120230085984264) (lf 663631) (lf 663631)) (node (lf 139104396091621) (lf 122057602613296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1216014783430770694) (lf 954848892238331932) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1369129474381414440) (lf 7084387477402337886232) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376104027) (lf 8191147079233580695564) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 8781713150650979549278) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638235) (lf 1144016569262653498) (lf 103914654638235) (lf 103914654638235)) (node (lf 137451705696443) (lf 9297996777246626889772) (lf 137451705696443) (lf 137451705696443)) (node (lf 6510338141) (lf 1900648) (lf 6510338141) (lf 6510338141)) (lf 1729451534465302624)) (node (node (lf 15235063971) (lf 86871619387416) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 9150612004428334268512) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777095) (lf 8560226083593100328986) (lf 131407277777095) (lf 131407277777095)) (lf 3326265))) (node (node (node (lf 106501) (lf 13087522846) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (node (lf 15034097864) (lf 87970325725196) (lf 15034097864) (lf 15034097864)) (node (lf 140203907735783) (lf 127557308317776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546503) (lf 109961767116830) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966136868) (lf 6862963500321660567580) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 68725987057749) (lf 8191345237617185357836) (lf 68725987057749) (lf 68725987057749)) (lf 17114833147)) (node (node (lf 52229017165851) (lf 1144019867797536832) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977629) (lf 1144046258425413678) (lf 35738221977629) (lf 35738221977629)) (node (lf 794657) (lf 129754989428796) (lf 794657) (lf 794657)) (lf 3178765)) (node (node (lf 99517413531813) (lf 98966515908636) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 6051162634893771505672) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621353597059760168) (lf 7305703374689027883040) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 125358553464916) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241820755) (lf 8117261023746805940236) (lf 6241820755) (lf 6241820755)) (node (lf 132507057856721) (lf 8191291214212866113584) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044376608787) (lf 878297596391964716) (lf 17044376608787) (lf 17044376608787)) (node (lf 1564823) (lf 131954818383900) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 120956614574106) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 999903581619609754) (lf 1144030862913814612) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557138605) (lf 9298023806540972556346) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 127558247841886) (lf 15504007331) (lf 15504007331)) (lf 3391773)) (node (node (lf 3154452519) (lf 123155906297886) (lf 3154452519) (lf 3154452519)) (node (lf 1468229558850871302) (lf 120955406614536) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136905372803241) (lf 114360215797796) (lf 136905372803241) (lf 136905372803241)) (lf 3227993))) (node (node (node (lf 1155211) (lf 878296495538143256) (lf 1155211) (lf 1155211)) (node (lf 11142328850567662002214) (lf 16108011622) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 118211594469526) (lf 8191093036038052151308) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121131109) (lf 8707854103567829532742) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1080958479843557416) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1343524) (lf 123710025195735) (lf 123710025195735)) (lf 140204578824383)) (node (node (lf 88521357631641) (lf 1117018065000661092) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 1035944475950366804) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132901) (lf 96767358402586) (lf 130307766132901) (lf 130307766132901)) (lf 3457327)) (node (node (lf 31339370061861) (lf 116559775957036) (lf 31339370061861) (lf 31339370061861)) (node (lf 127556839325832) (lf 6936714436824497684488) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846282987) (lf 7674737337554715590692) (lf 16846282987) (lf 16846282987)) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 16107601972) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 8117504215927661133832) (lf 7449862223) (lf 7449862223)) (node (lf 1135039063399416036) (lf 108864268189756) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161240211) (lf 1008892087766876188) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 1144024266716463128) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 7305757406889440149516) (lf 14967087323) (lf 14967087323)) (lf 8121032761)) (node (node (lf 121508719730843) (lf 954870336271843392) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 8412670155297269645356) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 108863462883376) (lf 6510338129) (lf 6510338129)) (lf 3162371)) (node (node (lf 29140078338083) (lf 13423018008) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738221944865) (lf 9298276029010826690656) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143297191) (lf 8707863086577828479002) (lf 131407143297191) (lf 131407143297191)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 139650862661696) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 103363488743436) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 127558113624156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 1116999920575774750) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 6862999529118679597084) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861204) (lf 8560289126291302236172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816747)) (node (node (lf 6375596059) (lf 123158725681248) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311901) (lf 9297996781644673400884) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025113761) (lf 122059079008326) (lf 123710025113761) (lf 123710025113761)) (lf 3293453)) (node (node (lf 125905424130181) (lf 116558702215196) (lf 125905424130181) (lf 125905424130181)) (node (lf 869299194305052832) (lf 7674476113383164837896) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108608659625) (lf 7305757417884556427296) (lf 128108608659625) (lf 128108608659625)) (lf 3342663))) (node (node (node (lf 1188972292462395396) (lf 15302418532) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 123159664394326) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765695186) (lf 87970325725196) (lf 14765695186) (lf 14765695186)) (node (lf 1085498367919587536) (lf 8781641067768174051376) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87421711769747) (lf 954870334929666092) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 9150593952646429409308) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703452) (lf 130852219371546) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104664527037)) (node (node (lf 18144022470681) (lf 1144031966183538774) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472877) (lf 131954818678848) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693667) (lf 130857453863016) (lf 7315693667) (lf 7315693667)) (lf 3178785)) (node (node (lf 11342766215) (lf 139648580960286) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575462789314) (lf 130851011411976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8855486620552901755048) (lf 129753378816036) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195229))) (node (node (node (lf 147337511018500) (lf 131954482806808) (lf 147337511018500) (lf 147337511018500)) (node (lf 130853696299174) (lf 17047617662) (lf 130853696299174) (lf 130853696299174)) (node (lf 8120885333) (lf 96766418878476) (lf 8120885333) (lf 8120885333)) (node (lf 8389566517) (lf 8707908146763358076998) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025421) (lf 954870335466537012) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711688377) (lf 1080969474959999016) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 114360215797796) (lf 123710025162911) (lf 123710025162911)) (lf 140204511576254)) (node (node (lf 123708011454623) (lf 1135033563021803622) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 131956697792612) (lf 4228243487) (lf 4228243487)) (node (lf 1062977070778040484) (lf 122056126218266) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309873)) (node (node (lf 57728185999397) (lf 16107536428) (lf 57728185999397) (lf 57728185999397)) (node (lf 876623) (lf 96766150443016) (lf 876623) (lf 876623)) (node (lf 59930565189677) (lf 8191291207615796346916) (lf 59930565189677) (lf 59930565189677)) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 89464347790445215167578120) (lf 13423198254) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1925339) (lf 127552476479496) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845590572) (lf 8781641061171104284708) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 94567463469188) (lf 878300893853155356) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941189365801) (lf 7084252369413516525592) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967253) (lf 122055186694156) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 8781713142954398154832) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384602653) (lf 1135014320561684532) (lf 51131384602653) (lf 51131384602653)) (node (lf 1414197357364871227) (lf 1080990365681238056) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202699579551) (lf 130852890460196) (lf 140202699579551) (lf 140202699579551)) (lf 8523817057)) (node (node (lf 864779649745649816) (lf 139654084452478) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114341567) (lf 9150548947436481200212) (lf 17114341567) (lf 17114341567)) (node (lf 57731273252903) (lf 8560081968405024210970) (lf 57731273252903) (lf 57731273252903)) (lf 3506485))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 128104984289417) (lf 16107651130) (lf 128104984289417) (lf 128104984289417)) (node (lf 184724396580942) (lf 8707854069482969071624) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 120959567364166) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 1134992877333479452) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 9150548914451132366872) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846151899) (lf 8560181039900245147660) (lf 16846151899) (lf 16846151899)) (lf 136905574121656)) (node (node (lf 846764701413228684) (lf 1035935129564659776) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064504365) (lf 1080969475362652206) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321745) (lf 129754184122416) (lf 6510321745) (lf 6510321745)) (lf 3547567)) (node (node (lf 55528894341157) (lf 136349643374616) (lf 55528894341157) (lf 55528894341157)) (node (lf 96716463925156082222497824) (lf 9298276031209849946212) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1071983720075411622) (lf 96767761055776) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178821))) (node (node (node (lf 188423) (lf 13087752250) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 15436677222) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 127552744914956) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 129757942218856) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 828750302635278472) (lf 878307491728326696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134152768102564) (lf 7084387479601361141788) (lf 134152768102564) (lf 134152768102564)) (node (lf 123709890978005) (lf 87971265249306) (lf 123709890978005) (lf 123709890978005)) (lf 9372081034554964132026)) (node (node (lf 105014166282395) (lf 138551888470140) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187765) (lf 1008916279774150708) (lf 106115557187765) (lf 106115557187765)) (node (lf 1013431976714698912) (lf 122059750096976) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 138548935098396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 87970057289736) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 8117504229121800667168) (lf 128108608430249) (lf 128108608430249)) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 16644137080) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025420) (lf 16107962464) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839151175) (lf 8560009903114404757516) (lf 5839151175) (lf 5839151175)) (node (lf 2056437) (lf 8117459208518689669180) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 1116999921515298860) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120705081) (lf 9372062967922403770396) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 108862389141536) (lf 69825498701855) (lf 69825498701855)) (lf 1139548160517701820)) (node (node (lf 53330676293663) (lf 1117015862219309152) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 9298167925027583557696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7852630117) (lf 8560009910810986151962) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 15503581351) (lf 136350717116456) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035271) (lf 8707556831907562078216) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 8191147092427720228900) (lf 7449976939) (lf 7449976939)) (lf 3211615)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 16107552814) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 8781442887394336833544) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639781) (lf 108863462883376) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 148439304486918) (lf 878307490923020316) (lf 148439304486918) (lf 148439304486918)) (node (lf 1369121227842879528) (lf 7084306412609045069848) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1549291054145634328) (lf 7305703363693911605260) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549845) (lf 8707908158857985982556) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164998020038606860) (lf 131954483085370) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138001394393243) (lf 7084360466799689891884) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465621446814) (lf 1704016) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 8389599297)) (node (node (lf 1008911880453062808) (lf 1144050657881211000) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 1117024663211278420) (lf 12819226783) (lf 12819226783)) (node (lf 13208364209916567142438) (lf 8191246166121964421146) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 116561118134336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 22549364817) (lf 8707908112678497615880) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538449985582) (lf 130855172161606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429659287) (lf 878300893987373086) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880040) (lf 7084306414808068325404) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9224371956933029675162) (lf 8191291194421656813580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389615675)) (node (node (lf 990895282853224588) (lf 1116999922857476160) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570860077) (lf 9371900848231422787630) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555735073) (lf 120958896275516) (lf 53332555735073) (lf 53332555735073)) (lf 3227913)) (node (node (lf 125905424130211) (lf 92369446043676) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171377) (lf 1144050660901109880) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500754985) (lf 122056528871456) (lf 66527500754985) (lf 66527500754985)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 1638595) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 17047289982) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 84671790792716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 8560181059691454447664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 828750302635278472) (lf 131954482937896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 9150449837458353291292) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 103364428267546) (lf 121510733455517) (lf 121510733455517)) (lf 8389501021)) (node (node (lf 855771900802187414) (lf 131955624009812) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399599773) (lf 7822284280641524072506) (lf 103916399599773) (lf 103916399599773)) (node (lf 7181492323) (lf 127558113624156) (lf 7181492323) (lf 7181492323)) (lf 3424531)) (node (node (lf 8412526040113556504708) (lf 13423067166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 178127595274244) (lf 103363220307976) (lf 178127595274244) (lf 178127595274244)) (node (lf 136904835899561) (lf 96768029491236) (lf 136904835899561) (lf 136904835899561)) (lf 3260753))) (node (node (node (lf 7379454317793297612932) (lf 17046790270) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228259887) (lf 16107995236) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 7305649320498383061004) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 8707800060372300988486) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539944263818) (lf 878307492130979886) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94300641436780481642561560) (lf 131954818400286) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 105784551419033653416149022) (lf 127554087092256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8523735103)) (node (node (lf 10625756967207516225564) (lf 1144037459983581280) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808193998979228) (lf 1144046259633373248) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108474425509) (lf 7674584209669826576410) (lf 128108474425509) (lf 128108474425509)) (lf 3522857)) (node (node (lf 26940786663461) (lf 102266124582956) (lf 26940786663461) (lf 26940786663461)) (node (lf 127557309112518) (lf 8117288043145546956808) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 8117414159328276348964) (lf 16040960235) (lf 16040960235)) (lf 3342687)))) (node (node (node (node (lf 1138823) (lf 3473779) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 105565196386356) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989319) (lf 8560136001704948105224) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823917) (lf 127555160834096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1234031379621265427) (lf 954870333855924252) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 97318524526761) (lf 8265006119719660945432) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241869851) (lf 8560081960708442816524) (lf 6241869851) (lf 6241869851)) (lf 16443416757)) (node (node (lf 121506840682651) (lf 1144021520219095098) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261210) (lf 900825490133614636) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332690051153) (lf 1933420) (lf 53332690051153) (lf 53332690051153)) (lf 1729451534465105984)) (node (node (lf 124255955353763) (lf 92369177608216) (lf 124255955353763) (lf 124255955353763)) (node (lf 1581121) (lf 1117024664016584800) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 8191345245313766752282) (lf 131407277777063) (lf 131407277777063)) (lf 3359035))) (node (node (node (lf 303109) (lf 11275427880) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 16107700288) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107839688) (lf 90169349013516) (lf 16107839688) (lf 16107839688)) (node (lf 132507192058031) (lf 129756331606096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429708439) (lf 109964250300446) (lf 14429708439) (lf 14429708439)) (node (lf 1387172460931514421) (lf 7084324429206577840156) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 53332555767837) (lf 8560280119092047478796) (lf 53332555767837) (lf 53332555767837)) (lf 16980599019)) (node (node (lf 2214846487) (lf 1144021520621748288) (lf 2214846487) (lf 2214846487)) (node (lf 68723839311925) (lf 7084387492795500675124) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510223393) (lf 130854501072956) (lf 6510223393) (lf 6510223393)) (lf 3195149)) (node (node (lf 95119098552453) (lf 102265050841116) (lf 95119098552453) (lf 95119098552453)) (node (lf 7121298999747529801888) (lf 76974940848136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361843598295080) (lf 8191147090228696973344) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3227975))) (node (node (node (lf 1122313) (lf 15033524320) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 16107864148) (lf 130304007577741) (lf 130304007577741)) (node (lf 761941) (lf 8191048000041778364428) (lf 761941) (lf 761941)) (node (lf 132507057856689) (lf 8191345257408394657840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 878300894926897196) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 1135017067730141212) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520916) (lf 122056126218266) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067180253)) (node (node (lf 999903581619609750) (lf 131955758227542) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557138589) (lf 131954818629690) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772442787) (lf 129757271130206) (lf 15772442787) (lf 15772442787)) (lf 3490077)) (node (node (lf 6912548903) (lf 125354929586206) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 122054918258696) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 120957285662756) (lf 132506789159081) (lf 132506789159081)) (lf 3277145))) (node (node (node (lf 1269899) (lf 878307490654584856) (lf 1269899) (lf 1269899)) (node (lf 131403519221927) (lf 136354877866086) (lf 131403519221927) (lf 131403519221927)) (node (lf 122060220711062) (lf 8560027917512914272268) (lf 122060220711062) (lf 122060220711062)) (node (lf 8121131061) (lf 8781641079862801956934) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 1135014320159031342) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 1080959579355201576) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 96768029491236) (lf 140202833862875) (lf 140202833862875)) (lf 140203773386943)) (node (node (lf 106113677910173) (lf 1135032463510175844) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 1117009269243183188) (lf 4362592287) (lf 4362592287)) (node (lf 134705812644005) (lf 103364428267546) (lf 134705812644005) (lf 134705812644005)) (lf 3506479)) (node (node (lf 26940786647049) (lf 117659287601196) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747592) (lf 8117306057544056471560) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1126030764565946594) (lf 8117459195324550135844) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3457381)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (node (lf 778319) (lf 8191291192222633558024) (lf 778319) (lf 778319)) (node (lf 1080994218402152620) (lf 120958896275516) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 115459056910483) (lf 131951865454620) (lf 115459056910483) (lf 115459056910483)) (node (lf 106114751766697) (lf 7896161310237346398232) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853203) (lf 8117414146134136815628) (lf 14832853203) (lf 14832853203)) (lf 136905641238713)) (node (node (lf 103914654638221) (lf 963877535526600768) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 8412724198492798189612) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 114361021104176) (lf 794719) (lf 794719)) (lf 3195139)) (node (node (lf 55528357404707) (lf 116558433779736) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362575921) (lf 9372063005305799114848) (lf 4362575921) (lf 4362575921)) (node (lf 1071984270166999238) (lf 90170691190816) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3350935))) (node (node (node (lf 90169349832837) (lf 11678081070) (lf 90169349832837) (lf 90169349832837)) (node (lf 59927477755949) (lf 14228717652) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107603027) (lf 108861046964236) (lf 6107603027) (lf 6107603027)) (node (lf 1144046262788374758) (lf 129757136912476) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1677910025) (lf 1144001176099864606) (lf 1677910025) (lf 1677910025)) (node (lf 134702859460773) (lf 7084360458003596869660) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839366271999406669852) (lf 8707863078881247084556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816731)) (node (node (lf 6375596055) (lf 125357748936804) (lf 6375596055) (lf 6375596055)) (node (lf 33538661785629) (lf 7822284277342989189172) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890896033) (lf 127556637229126) (lf 123709890896033) (lf 123709890896033)) (lf 3326221)) (node (node (lf 99517413499013) (lf 117658213859356) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194036617376) (lf 8117197971152999383048) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136905372803303) (lf 8117414157129253093408) (lf 136905372803303) (lf 136905372803303)) (lf 3162443))) (node (node (node (lf 1188972293469052934) (lf 15436177510) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304812884109) (lf 136353804124246) (lf 130304812884109) (lf 130304812884109)) (node (lf 16376307922) (lf 6936696424625011425292) (lf 16376307922) (lf 16376307922)) (node (lf 8892402629997261095088) (lf 8560289146082511536176) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120407194837147) (lf 1008913530458210348) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 9298167905236374257692) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471708) (lf 90170691190816) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104127525053)) (node (node (lf 35736342749213) (lf 1026943873429831776) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472861) (lf 9298113881832055013440) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806309) (lf 130857722298476) (lf 6778806309) (lf 6778806309)) (lf 3211553)) (node (node (lf 15503532199) (lf 13423149096) (lf 15503532199) (lf 15503532199)) (node (lf 963880284776317062) (lf 6051225685288554807304) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150634525732254580904) (lf 130852890460196) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244381))) (node (node (node (lf 147337511141389) (lf 1116999920173121560) (lf 147337511141389) (lf 147337511141389)) (node (lf 130854635831471) (lf 138555109113976) (lf 130854635831471) (lf 130854635831471)) (node (lf 5839167513) (lf 103363488743436) (lf 5839167513) (lf 5839167513)) (node (lf 7852564565) (lf 8191345275000580702288) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069837) (lf 1008913530995081268) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 954873083440300072) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 120957285662756) (lf 140202833862815) (lf 140202833862815)) (lf 140203706269886)) (node (node (lf 106113677893785) (lf 136355549110392) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341855) (lf 136355549610104) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 127553684439066) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3375413)) (node (node (lf 57727112224777) (lf 136350985551916) (lf 57727112224777) (lf 57727112224777)) (node (lf 876635) (lf 103363220307976) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 8707800041680603316260) (lf 68726792429613) (lf 68726792429613)) (lf 3539303))))) (node (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 89464347826474012186542088) (lf 116559910174766) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794187) (lf 129751499767816) (lf 1794187) (lf 1794187)) (node (lf 1639378441399468076) (lf 8707863092075386617892) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 94568470126730) (lf 837755301926486044) (lf 94568470126730) (lf 94568470126730)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510256153) (lf 127552744914956) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 8560289170271767347292) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569869) (lf 1144021519816441908) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104751533025091610) (lf 1117024660258488360) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1144037465621479638) (lf 1441840) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 8523817025)) (node (node (lf 1008894837821505688) (lf 1135043454868357240) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325103) (lf 9150593983432754987092) (lf 12819325103) (lf 12819325103)) (node (lf 13208364209916567371846) (lf 8707655920994969059354) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 3277185) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 136351925076026) (lf 128105521160329) (lf 128105521160329)) (node (lf 22549241934) (lf 8781641045777941495816) (lf 22549241934) (lf 22549241934)) (node (lf 69826438324271) (lf 122059079008326) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320616) (lf 9150593950447406153752) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070875) (lf 8707754992490189996044) (lf 14967070875) (lf 14967070875)) (lf 16712007864)) (node (node (lf 990879889489084556) (lf 131954281373760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064504349) (lf 954873083842953262) (lf 33539064504349) (lf 33539064504349)) (node (lf 794717) (lf 130853695766576) (lf 794717) (lf 794717)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421873) (lf 9372063007504822370404) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 103364830920736) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 319495) (lf 12886040640) (lf 319495) (lf 319495)) (node (lf 59927477723149) (lf 1966280) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 129751768203276) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107241) (lf 130857453863016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87971199107208) (lf 109964250382376) (lf 87971199107208) (lf 87971199107208)) (node (lf 134153036538020) (lf 900822190524940316) (lf 134153036538020) (lf 134153036538020)) (node (lf 139103322218715) (lf 90170288537626) (lf 139103322218715) (lf 139103322218715)) (lf 2072701)) (node (node (lf 122606352326811) (lf 139651400097918) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187757) (lf 131954818580532) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709957996704) (lf 127557308317776) (lf 123709957996704) (lf 123709957996704)) (lf 3293455)) (node (node (lf 8412526040113757855906) (lf 139648446742556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 21744091220) (lf 90169080578056) (lf 21744091220) (lf 21744091220)) (node (lf 136905372803301) (lf 8191345248612301635616) (lf 136905372803301) (lf 136905372803301)) (lf 3178833))) (node (node (node (lf 756688309476966532) (lf 16644595832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763625100) (lf 136354475212896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376054855) (lf 90169349013516) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 8191246184813662093372) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 1135001673426501676) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825541145) (lf 1080956280149180446) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451359) (lf 114359947362336) (lf 69825364451359) (lf 69825364451359)) (lf 1139544861982818492)) (node (node (lf 35736342732825) (lf 1117015865977405536) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697948) (lf 9371954901322555981888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315693605) (lf 90170288537626) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 15503515783) (lf 138549740404776) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 8781343808202534502408) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255283307) (lf 8707655926492527198244) (lf 8255283307) (lf 8255283307)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 136351119769646) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 7305757404690416893960) (lf 6376005711) (lf 6376005711)) (node (lf 130307900350637) (lf 114361021104176) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 148439304617990) (lf 109961632899100) (lf 148439304617990) (lf 148439304617990)) (node (lf 1369129474381430828) (lf 7084360455804573614104) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1549304248956256280) (lf 7674638245168773726220) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549813) (lf 8707908159957497610334) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020239958028) (lf 1135009370007896122) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138001528610971) (lf 9297969755648862617644) (lf 138001528610971) (lf 138001528610971)) (node (lf 1144036915530088606) (lf 1802332) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 8389402689)) (node (node (lf 1306097770557636643) (lf 1144052853146370172) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 17114325167) (lf 1144046260975550548) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777123) (lf 8707755000186771390490) (lf 131407277777123) (lf 131407277777123)) (lf 3473719))) (node (node (node (lf 73733) (lf 13087506460) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 117660629778496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 132506252353737) (lf 8781713103371979554824) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503584176538181550126) (lf 120960238452816) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671546515) (lf 864777999202385950) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564863656) (lf 1080956280014962716) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1810525) (lf 8560226075896518934540) (lf 1810525) (lf 1810525)) (lf 8523833435)) (node (node (lf 1302559) (lf 1135012668542779456) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 9150593962542034059310) (lf 68723570860061) (lf 68723570860061)) (node (lf 794705) (lf 122058407919676) (lf 794705) (lf 794705)) (lf 3260681)) (node (node (lf 99517413499043) (lf 94568469331996) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 1144052859924365436) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500738601) (lf 127554087092256) (lf 66527500738601) (lf 66527500738601)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 14228217940) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 117661971955796) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 6936669403027247153164) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 8707755012281399296048) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101165808427144) (lf 1116999921246863400) (lf 101165808427144) (lf 101165808427144)) (node (lf 1515671) (lf 9298023790048298139676) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 108861986488346) (lf 139103322218709) (lf 139103322218709)) (lf 8389500989)) (node (node (lf 999887088878043286) (lf 1117009268907638868) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139100906021037) (lf 7896071256936496496698) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504023779) (lf 129757136912476) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 8412526040113757855876) (lf 116558836432926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 103365099356196) (lf 128108474212521) (lf 128108474212521)) (lf 3293521))) (node (node (node (lf 900812294652502150) (lf 17047249022) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 122060220809414) (lf 7674584201973245181964) (lf 122060220809414) (lf 122060220809414)) (node (lf 1859795) (lf 8191345269503022563398) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 954858787842981934) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 1080989265498505246) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 129753110380576) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14093884496544365527102)) (node (node (lf 10625756967207516225560) (lf 1144037463741677664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 9298276011418640646208) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 8117306067439661121562) (lf 130307497681061) (lf 130307497681061)) (lf 3440941)) (node (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699792520) (lf 8191075019440519381000) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726115) (lf 8560136017098110894116) (lf 15906726115) (lf 15906726115)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 13423247412) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 8117459179931387346952) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091565) (lf 129754184122416) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 963856091493089308) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 9298023787849274884120) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087579) (lf 8707655913298387664908) (lf 6376087579) (lf 6376087579)) (lf 9298276040562678857908)) (node (node (lf 103914386186381) (lf 109964250579008) (lf 103914386186381) (lf 103914386186381)) (node (lf 137451571470490) (lf 9298023798844391161900) (lf 137451571470490) (lf 137451571470490)) (node (lf 6510338141) (lf 1949806) (lf 6510338141) (lf 6510338141)) (lf 1729451534196670528)) (node (node (lf 1351717) (lf 95667712540696) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 1135039062526099552) (lf 4362592305) (lf 4362592305)) (node (lf 128108608413863) (lf 8560280126788628873242) (lf 128108608413863) (lf 128108608413863)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 136352327729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107962577) (lf 1146892) (lf 16107962577) (lf 16107962577)) (node (lf 140203907735727) (lf 130855843250256) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 954870333990141982) (lf 14429642887) (lf 14429642887)) (node (lf 1387172460663054372) (lf 9297933718055750565916) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 68725987057693) (lf 8707854071681992327180) (lf 68725987057693) (lf 68725987057693)) (lf 16980599003)) (node (node (lf 4228128799) (lf 116561655914580) (lf 4228128799) (lf 4228128799)) (node (lf 35738221912093) (lf 900822192135553076) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025212113) (lf 114362497499206) (lf 123710025212113) (lf 123710025212113)) (lf 3244301)) (node (node (lf 125905692598437) (lf 105563585773596) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305118384) (lf 6493884492663606050824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136904835916005) (lf 8560081971703559094304) (lf 136904835916005) (lf 136904835916005)) (lf 3260743))) (node (node (node (lf 9740061028098481635332) (lf 15033983072) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 136353669906516) (lf 103915460010125) (lf 103915460010125)) (node (lf 958549) (lf 8559982881516640485388) (lf 958549) (lf 958549)) (node (lf 132507057660081) (lf 8560280138883256778800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029859676187) (lf 837764098019508268) (lf 50029859676187) (lf 50029859676187)) (node (lf 104465954029718) (lf 8265096193911231774748) (lf 104465954029718) (lf 104465954029718)) (node (lf 1008927827197329564) (lf 127553684439066) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139105067180221)) (node (node (lf 999903581552459926) (lf 1117010368419266646) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472885) (lf 1135017069743407162) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 130856782774366) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440927)) (node (node (lf 6912598055) (lf 16107421726) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 127552476479496) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835670185) (lf 122056797306916) (lf 136904835670185) (lf 136904835670185)) (lf 3391835))) (node (node (node (lf 1155085) (lf 109964250251288) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 16644964472) (lf 131404458762415) (lf 131404458762415)) (node (lf 999917328870719638) (lf 8707601870102859120652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566565) (lf 8560289158177139441734) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477275) (lf 878307492533633076) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526441) (lf 1080962877890134056) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 103365099356196) (lf 123710025195679) (lf 123710025195679)) (lf 140204511707358)) (node (node (lf 106113677910169) (lf 131956831969382) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 131956429357152) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 108861986488346) (lf 134706081079461) (lf 134706081079461)) (lf 3178801)) (node (node (lf 57727649128485) (lf 123156845821996) (lf 57727649128485) (lf 57727649128485)) (node (lf 127557309112456) (lf 8191093033839028895752) (lf 127557309112456) (lf 127557309112456)) (node (lf 1941613) (lf 8707755005684329529380) (lf 1941613) (lf 1941613)) (lf 3359079)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 105565599039546) (lf 128104447385737) (lf 128104447385737)) (node (lf 909391) (lf 8781587002582412951560) (lf 909391) (lf 909391)) (node (lf 1135039063399415980) (lf 127555966140476) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1237015) (lf 131954482839580) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 8265096191712208519192) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 8560136003903971360780) (lf 16846135515) (lf 16846135515)) (lf 16712106216)) (node (node (lf 121506840682637) (lf 1008911878976176192) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026797) (lf 1080987067414741036) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338081) (lf 120958090969136) (lf 6510338081) (lf 6510338081)) (lf 3227907)) (node (node (lf 29140078370853) (lf 123155503644696) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575905) (lf 9372081019704308629600) (lf 4362575905) (lf 4362575905)) (node (lf 1071984270166999206) (lf 8117306070738196004896) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375425))) (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 14362935382) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 114358605185036) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317913796782) (lf 130856648556636) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2214797321) (lf 1144021518340046878) (lf 2214797321) (lf 2214797321)) (node (lf 103366442524836) (lf 900818891990007836) (lf 103366442524836) (lf 103366442524836)) (node (lf 12839492374438441861148) (lf 8781650055176219508748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816699)) (node (node (lf 6375858207) (lf 126457260564582) (lf 6375858207) (lf 6375858207)) (node (lf 68723570810925) (lf 7896071253637961613364) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709958095056) (lf 129755660517446) (lf 123709958095056) (lf 123709958095056)) (lf 3162383)) (node (node (lf 125906229502117) (lf 123155772080156) (lf 125906229502117) (lf 125906229502117)) (node (lf 869298094524989600) (lf 8190984947447971807240) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 132506789404873) (lf 8191201133424225517600) (lf 132506789404873) (lf 132506789404873)) (lf 3195211))) (node (node (node (lf 1188972293469052932) (lf 15436636262) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 846773498580074636) (lf 139652339056726) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134155184283858) (lf 7674566187574735667212) (lf 134155184283858) (lf 134155184283858)) (node (lf 1085498367650955440) (lf 8707863098672456384560) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120407060603027) (lf 1026927928967725100) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639541) (lf 9371954881531346681884) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 1310752) (lf 1826911) (lf 1826911)) (lf 1139548161054703836)) (node (node (lf 53328528793629) (lf 1035951072684589152) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971869) (lf 9298122889031309770816) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315726437) (lf 6936696432321592819738) (lf 7315726437) (lf 7315726437)) (lf 3277089)) (node (node (lf 11745419427) (lf 125355600674856) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 84671522357256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579047833768) (lf 7305703376888051138596) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277149))) (node (node (node (lf 1206988891270258692) (lf 878288799225069596) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176731410598) (lf 139654620758136) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967255) (lf 108861046964236) (lf 8120967255) (lf 8120967255)) (node (lf 7852564533) (lf 8560280156475442823248) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569883) (lf 1026927929504596020) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 131954818482216) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 122056797306916) (lf 140202699612375) (lf 140202699612375)) (lf 8523849849)) (node (node (lf 123705863938201) (lf 136355549569144) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 139654084493438) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611172) (lf 7305703371390492999706) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3391797)) (node (node (lf 31339370061833) (lf 138550008840236) (lf 31339370061833) (lf 31339370061833)) (node (lf 181426532859982) (lf 114358336749576) (lf 181426532859982) (lf 181426532859982)) (node (lf 1639378441399517284) (lf 8781587017975575740452) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p27813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b425e8fef8fb61f227f6c803103e1f22396c033076b3f1403d405f876a0b4c065405d90321cb402f800100b93fae22a8f729fd319342184fa789363e9a3b0c79d0ec13f9e3688e729fcb0e6c0b64fe38a4e2e227f0c53d08653f7e37a850a9fbb00e4061821b00e13f6e35c83129fb30f143384fd7806e020a7eac517097d3f4e3ce873c8ebf202c3af4fd18ef20a3a3edc81f0fb51e363c682c89f9f126c2854fcd8a5610b27e5c53508593f2634686e09f8f14bc2164fc58e7a1e743e8842c9f87047c0414fc1805601ea7dfc77b0f9d3ef62d983ca9f7704840c64fb98d3a19c27dbc02b00b53ed60fb8ef69f6714942988dc69f631b1c301477b8fd61dea7d7c51d0a5e149c73e4089803a003c0444fad9d460f7a7d5c06b00d20bf40644f1d83aa2a424c7c52d0859201e3f58806930f101428446318c62102a4c0c0b108e1244e1c5891292fb0d3c35c86e085ff0bfc117493385e60b0a497c98712fa24bc37f893292fb1c1c386898e92cb26044be492b80b21cfe39f881d0e51054e49581531e3a25927d4c2cf0596055a7a0cf4110c93e9e29c84d89f4b01047d1c07b0e6a207c39580588f8b1f141ff4fa180663e7e2128f9d87923e6e3d387c89f3300cc03d8f97884a3e5639e879d0fa13e4e1c483109f2320643964f8f85f6235e2e886a6910f1994351488191ae221c196888091af0cbc1a188d69f1b09e40f2863c9f171d047c4c81f10053e1e1808ec89f0b174c3524f83870a0ef27c0c0a901913dfe06a83069efb0b3c165814c9257054c4954f7b892e04ec06c4f7985a60ef27bbc18107753dd67b4807a8f4f207c3d34f7380663dac03c4f718bae3c1a7b7c44108e53db603d8f6b87923da639e879d0f5d3d9e3da88190e85208e3f1881d0f8d1e0640d87808f2b208c3ca4f65871a09e27b1c1b906c5254e41689531061318e03a807318c604ec6254f618b823d727afc84710ca1c1c4364f5d83ba16827adc7a107493d561c08f549eb315ac3384f5785fe23a27aac1d9053209e27a9c1d905013d4617f86830ba61a827a7c66d0dc525861c7863e924f25844be8711124d3c1617b838505460eda48fc91f1e093aee10182c91d761da24b6c5750395247e48f896c9e7f041c698478787163cfa392c7250f0d3d3635986f692a70574423491992a61c1c48c4f4780ea01cc7a38139188603d466a4f4b86ae0bbc7a4c68f05853d1e03a8f4599d63d0e09d8cc49303260438689269e8321a438688468ed7203c3b54f3f80ea3cf635f8318989b316c64180f918993cee03982a104ca01cc00f800d054218540e5825e9e7312d406a8cd292db24cc388896c9e6f1a2c371491f8e0a1c1c48f4f3380ea3cca4b4c2ef0585054e0a989690e1a247a0a9c70b0e2224ba0a7c14f05a6054a791c3911e45333666680fd1a593cd634786e29e670dfc1884f2380ea02d479147fb901e1fea798c6851e5e0b3435048118d120bd435047278e4e20443314f2f8a9e16823bfc8210efd244e35f86fa8f131c9c3c482c891d31a0c35048bd82063312454c075115222f4474891301aa0cac6ba4f2d8d260b123cfc79f07493cae1c786fd1e5309d416b46df8d661b7c12986e29e4f3c9461980f918813c9607e80f519d13c8e28281569e431afc338498b9c2e091463d4987930e262c381892a9e3f091c7054f1d8e1e261a78dc1a104051fde3fb88230ed109f635986f884f709ec168827c9e3306440f44f178882117278ac4a101d51b9e0a2814305ad1b9637386650dc93c4e35c8316975702b42bfc44108e115ee34286a4877f07842a9859e819f15ec333857e818f033c16780c687770efc16583ba845b0b2c168822c96d32da45d5870317593c461c286fa9e1f0bf411747ff80763bc22d9c7ad0b661c8e39187fe810b01cc12d803b0109201640287a990321ea2786c2f7045e3c2e16883b69e130bec35343df87820f7a783c2ff0d4d3c164c589650e1224aa781c2f705fa062a553c6310816111c27f86bd08c311c416986fa88b7116c3348460954b19943368458954309340424773901e1dca118c1dd0b4508ae11582cd04611a9617f86a4953f2a7c5508aa508f22a9a780c3010d4d2a8e18086a4953f2a74551847b153d2a7623f848515393bfe2a7859e9dfb1a1434f4efb816a14141c88ef988e219b437d4ef7806208dc03d8ef5851a3bce39a881f0ef13bc603980849ddf157c01783ca9ddb01ec390c7370e421ea41e54eeb8abe180239cc7391dd3202c3ef4ee78ace0f2a772c567006a0f2a771c02d03fa016a770c025003e3b7e2f6840a9dbb195c21b47678fd61d9a76dc4a30ce13b6632485ed0c393b5e0248ed584de023a769c4a708153b4632684349d9f194c30e4ecd806a07d4765c04300b53b2634186a29d8f00d40fb8563034d3b1600c80111d8708940354ec185f20ef275fc82110251ec640e87b09d7b0b243be8ebb90461e2275cc38105013ade10b806a9d6b01240474eb3843e01aa758c64908693abe1c886b31d493ab63998eab903a1cfa754c0c105ad1d3e40e874e9d4f201c3f5873a9d4b13f437d4ea383ba0b5a750c1ad0376009a74fc2f902fa032274ec63b1d3707942d24ba9975216ac5834e9983ba167a74bc2d9034a0cc41594e95815a11c2108c22304220b5a548c54b0b1106d60d481b5004d0b8e16c82e31521) (q (ReplayFast.packedGroup 6 0xd42b383cca1eb012420c808ca1e71d2486550f184de0242860c0ef218203aa76ac41f1da943be08c8082a1db136426b868d0d6a19c2875c6bf07161be2874c4a102aa0e2407750e784aa3bc2872cee907fd3fd623c83d08aa711547fa41e183c2154c0ca50e38ace4312870c0b508e9089e1098226a1bf106c3a650dd8e4201fa86dc1031fd5436624d84d4a0371cac39a901aa1af11a422650d58362009a869c133092e0362822c41720891fde0ea87f71e39434600c81ca9dbf0f0476f50cf8e523aac86550cd80a60b5a865c41d02720232864c3890625431e0248419026203d40468ead00f143162f28600a18717b4769c0751da543061c48fda819b0bcc06650bf817e410a85ec0330abe42ee3908078a17300dc04150b78b26176a85ac25b00760202859c255010d42c611b807aa1331a2484c50afa1523ad250bc07b142e067c4ee50ad883a04ec04850ab806608dc2b18eeca1531d0439a807aa14f17c42f78670975b1a645d642c78d260b1a852c1c5039215dc16150a387a609a42c0863ea1431c8c2da509f88ce0f4284ec7630fc9426e32f861ca0e7105c8394aa18bda191c5504057a0aa1cfc02b508d883a42322c8c1930b22155a84cc2f50d45425e01081c8a12b0bd41615019846e07d47e090191f6d424e119807aa07b00ac0fe9077207a3eda848c60d0815423e25486708fa71fe43e98568a0271b6436a901f202619c2842c5ed049e4212846c13b0119422e10780669053093c4144f598ae23d623c7c5690fae1e3a844c7fb0591421e2f690858c96187282ac41f20a9420e2f686470c39420634a8932905300e43258217055240c4157827510523aa60618ea8a0ff11b405c5059892641620cdc19b0e3541f67e98078a0f741e41e450738ac641ca83cc7b10f4941de2b183caa0eb06841e550738796160c3d287b107a541c634c8b86a0df1fa43db506d8d1a1b8a835c7b10e5141a601d824d0101419e0278068862b1b0c18a50659d560232831c49109ae113c1e45061828a03bc82fc3131fb619b4332905d88ba136a82dc59307b5416628984bca0af40bc033505580823b52829c7d50ff1414611282aca09f00cc826c4550791412e0c88026a093180c1fe84bea08f12543a650458b060f4a81bc039206d410e0208058a06f085c033501b805601e27bdc03307913aee233880e9543164c31f4a9d80820232414d03700cd209e020808e904316540f4481f80f60004047481d8d7e0e2c189481b84de3ad240cc13b1ef6205e002808c902b1794137862c902714e47e742218b260f7a107c20f04420b5a407c04907a1202e02087331d56023a3fac46307a11fce0158eba8fdf103421347eb847a406a3f1c69508b91e8e0398aa08f3b122c54e476d8f461db23c6c81b0f19025640d809485db1e7417647498f3a1d223b1c81f0ec5002640f80088ecb207c3b247558fde1d520c7c80f031d1f5e40787f48fab208440944999042126238ec8210e391f4e41087f28f2f20843cb475390421d4a3e1c7eb10511f0640588268f7f202c3ea471f90321c7a3dec8190fa51ed640c87b48e9b20743a6471b903a1c6a3c9c81d0fc5198e40b86628f1f205433144998fae12621ffc7c307fd1e2e3e083fe8ec71efc1ff474d8f7a0ffa176c79305d90b263c782c88e971e2c164418f8ec6063a04ac74d01291c763a5809480131c74004471f8e3e002238dc71b0011410603a814e9e6304440414eb588323ad24c0c44913013c562db8f309d2f01d478a40ed80ea03b2074c07501d103be03a80ee81e301d407843e387820f8a1edc3c107b50b8e17282e281d701d4075444d87861132043c073010d020603980808b9b19fc74b43e187820f821eec3c107b9155e1e28556810701cc041457b8b9a15ea81fc44f09ad1fa640587e8a07b1e9c3954bad8dd62eb280fc49f203d40ee34c8a76901b1fac40650398dd618b281bc3b3205d40d601982450ace3bb2819c72b0e82016404680bb025e061a817c04b205d40c61d58277055940be02682d69f8701cc7e1502d8bca18b275dcfb700b20b9c75d502b893614e428447f78fee080a814c3cb100a18027ebc073023e3f5a813c47d00b11cc63ce87308e7b1cf43ce87d1084d40960188cf6a04709146e74071844a01be037800b00e140860218c529d7f0b243318ebf0f15073e10e82d6838f073c00881c6a03f12743384fd180663bb26b0ce9b0bb1089e11382d698bf317c0808fd098bf317c07d8d608f230b243d187908ea3207c3a84dc59b8a03fc0828d609b8b371407b8d90a03b17842ef854f0b49313e80e8c5d189e03e464e501da03a03d40818d88a03b36f407e8d5ea03708fc63e50198e561cd640f8734a02f06dc11550158d9a3872809c3c3081540461d1853314611f7e3ef880b0f55403e24d84d698ab403c65980ff18a9403e07d81071b29403635e86faa0171b4c30150098056080403d8ef30525358e779828e98c314ec21b431587120c52629c0bf00b1312e625810101ee04146294c4b98c2041c07f8c4a98c3318407d8d62a00f28ec5188705146d40161cd828ea00730fc0838d42a00306240c382f9076d3ffe22086709027204c3314ffd803207227fdc01903891d663f787589fa303dc62848039006207c7e84ff99a1610346864ff78066157c7764ff58a5212f27f9c4551fe3) (ReplayFast.packedGroup 6 0xc48585279882601041009244a4ef01ec39a92758f92452a938c49b24e149ce2518506a4e314dc285526fa0aa09bc93651b79d5646da8e8c41d23a149b63bb828ca4cf00ec933526b8076095c778526988061912933c257010149963e58fcaa48f010c92352638a7610ca923d2470fdd498617982bea4ab4954047525f809e01aa92ec04920893fbe7f784bea4b7100c0135259808a04d40465065a0ca016292bc30111d13ff60058ffca4ab1d1c406862ca4a700641df83dea4a3107c047524f87ce493602783dea497153c2ce5249882601042139247a236016a922c42722363eda835c0371de13b2e0218ecb20d641127ddc3b11f75490e08e82510101490608c90b8a47f025c0a180eaa47b0bc415f523b823a020291cc1051fc948de1058191038948d610b82aea46715dc2b78670a34714548d152318762197a917c3770f2148b617980caa4570754914c54b0b15489e2088428901f106440751338a6202fc89952258ca610d22f5c5e50bd61e3a911c5ed229e403420552219eda46d290fc57304b6420a851c0491d561ec4851808ea43b07240e38193057a19c290dc25d010d43ce75d804921e61eea90cc49501f2036290bcfed0c01467601783c8901f1ec47558049101e0234231919ca07b010481e5215880a182c26d521380860f4a908c1f500b5483e11f807aa07f03cc81f520d8a6e10ca905c3c90fbe12ea904c0b508e1481e2b98622a0fb0f9c03483dd015a3eaa3f0c4bf20fa1f823eec7dd240b1ea41e35203875a480610a82aea333466403e51ff8822345a866c051219944e608c9138a3fb02a4284442b8a5e10aa8fdc69916e947e632c85e0a3ef00bc85f51f58ebe1f3421250938e6a424a8f9c3c1081547c60208413153a1cfc8df4ebf8a963afa8f7c0f522e947b617c83b8a3d702b423949bd938626ec23d89bca2670104209913300b147a600590d094eb16bc2d58a749f4701040158fa2a3cf270c24289bea3cb0f4c88a8426a19303bc86480eaa3c710348f0c5310849477e01081caa3bb148c21251dba1a2019a8ecc31f1429475e20c880ea3ab14448e9c4130849474609d8a9ca39f090403f4a458b5229128e6c11f010d472e27e83910df94726091808085d70bac050878c87eb01942ea83f4a38f11c454f5127943628d418e8a2496170cdc19e832b16692ad65858b0d15620c7455a5025a04a449c5dc4b0d96160c841938b0c9627091c58951c5849e454a8e1c04120ca016a588c51b08492c2e5598b0b06662c4258bc23b1e3e385a589c2411bb52c3e8e18b17161e0c7458951c3a3862c441948b0ca3870c8c19a8b0a815702ac0538026a3833e6c21251bf805e01628dec03300f546ee209808e9257104c020892b011d46e60d98696a36f1f1c21348198e9e3aac20e8818a36b157c1e54f699ed201fa8d9c1f703ea2f5a8d8c56b203d42ee01990baa35f01248aa51ad8162009a8d5c59907c546a634a82c493eb27dc4fa847f13f931d663a85671981022e020808a8383070406751a788260242049c0490832024a5abc341064e2d5a8d2c51b2347103c2154f6d9f36109a5c8c20103ee2fe25c2c0331ed92e0e0168b558082016a576c05107bd2b4e5aa8ad301aa2bb254fca9f0f3a12065c1848108fa2e1a5c1cb85090e2e423cec4890f3a120c5c151a18b723cba5bec58f203d2dee57f8b7b0b5e2df28cfc5e508221d328cec12f0a11466e40b80d8a3331ce425e51978926103c3b151959f2a45d28c9c04907a545e639a8eab22f201e2059c0b3015201a28c8c0332269463e01b90e6a31b1bac277518b824609440435189801e020a8c3c3b10555461608a8e96a307129c0a38508a1173aa484551818fbe13028bfc3e7086545f61e487df0979418683080eaa2f700ac0208827011a3edc02c837b01420a140e987f2a2f30004046517780860f427cfc52508aa3e7a8bac03300f145ce0e281c90b8e20428b8c1e50b3d45be35984f91e2145b625380ec8d6b1ad435b840aa2d716a45485169801600640e6422187d2013c1105167823e135a8b2c53d086d458e3588306a2c30e3c31b827c88c3199433484f908c1457e31986fca2bb18c437c515b86be24ca8acc68f1265455e1fd87cb084d455620984272246023a8a9c5ed0c3d454635986fa9fab194c2184ee789263f523fbc7370e6a1ea477387f70795453e24d840aa29b00c4122807aa297104421351498086451e8a290448f731c8c3dc5145a22a1fba889c1032226447a8a1c52b084545063a688010c051e8e01d87a2930f261c28383910df11fde021872b0f66016402d83d305ce1fda89fc5ed0c351dae3b58782a27b101430e513b822a44e625084d6a26f448c2125135820601e2810d0212267446c2125131823e42ca897c4a101dd41968328728a25b0ffc77484baa2573d2c0e351298432093c15750e5a0b2124c8725127805630ea892c1312243104c8908424a2471d243e851218f8e3aac54e511f8a5a109288ec7c70845446e39887d0a233002488bc71d0e9544563da87caa2273e5403c5111900e1f3c213510f9f2a01ea886c4950ec5442e14680910eef3aac3bb510985e60322883c55f205144162538154a20700bc82651018bda19023b3c3cb0f5a1ebc3b38731034e001c02d50ff806a43f622a85530fbe0f2287dc1eb055143e6398805aa1ef))) (q (q (ReplayFast.packedGroup 6 0x1812869c75121a54ee68818d42a28308f43699140a76f0e1437e4fb1823212840408fb109b54ed62b38cf4a7673e7c72446c18d820c5a810c531005e103481053b18b360f8a8dfc7ef0f921e9c8ce87cb1f221f1c3d8840d22ee11f48df53af8f4e440a9d6c02f081a3e7a9d5d1031be93ec61198fb0a753064c2ab53a78b020f7a2fac0250326102c35a85f4a74b440c6a753a38bca180a9d0c45517a5412611e86d3020a41222fcc3fd0f4e1f6c25dc3c70bf212ea9cfd27f17993c7637886c48fa7152c3e985888fab1f543fc8f1ca73b1e9c8ce539b8dd2191284ec497213a4db2001c0030e9e48629ccc7ad100e181a6d0c5670abe36828e0d1c11dc94e5e2b39376a72b108c3e487a71dca33d29c9c097004d4e4622a8d0ea71f00d47cf538d806e42e4778812304c14e2e3f78f9b9f364c5a9c4c2d5059a03229c3c21b04160b5a9c2cee50f521f2c8f1538388ce4db2802c23d20094e063d890449edb3b942068f6ca6ff04cc8cf537d806a158c9bdd26507954de67cd8ee4a2af3b9401a856704721ea48ab9028a6ef179481453758f921e9c9b9cee5186949963d49264a33f03dc7f2500b847a402a25ec495097945062f29140897b03e425e420da33e1f1a0e7c20d039d4dc604b80f0a6df201c302536d8266125c276536b894203b2300c567047218029b4cf8921c53c960808ce6917b3c9445e8cd2a1ab070c86a5367838e3d2c1575097801e425a9b2c0ef0136429a9b1c56319f54d861208dd2a6bf1ce403f535d892a03f425f535b82024d4a9acc3b106d94d5e202861ea6ab188c90a8620a6a733a40838ce29ed73dac03f53519bba090471142238766088c157534f84a64d3636e8622a69700cc887d10f084d4d261f6806aa68f094c94b5345a60a4772903c655240d4d0e10a932ea68311545c2533f8436019a847c4ab211d4cf61e4933b9f3610b299cc40f1f3d4cde2028620a66b1f248d1448f8d32123a999c1e51d921762998cf9700f14cbe15c81c6a65b0d940898318a6571994335857ca653049c1b15327816a0b5a992c56325f14c8e36e81211f4d40e620d9038a6430ecc157522587d6489298fc6eb14f543ce01993050fdd208e29f818887f70fec4114d5f9e9a357a40fc413103d2c3620c90f296172c2c586531d881a447a98dc411228541ce01a9072a63300bc62945a5849e1692761c3eb1d854abe77e92ae9d77106475d4b1786362c5a78fc23f1e3d1e7605d879ca047091c81151298caa44a298bc03520ed48de0169076a0ff014483f4ec587d63b1284fc383213d19d616f8674a45700e491b51938832464a8b1c5ab24550de61bc91629e3b16ac78e531586aa4a628d4c2f32351456e347915aa62702b47b753118a221362540c413261d28ee53f8a3b0e1a2a02987d305084d4c361d882aea6170b0c0e35309894247ca983c04f07ce3ada982cf9b07953e1e1f292248b4b089432a80390ae6071c84281c90322064c31185a500323e1a2d2c3e90b4a42642ec4f879f0e01b27d0c4130a5e3e82981c53b1db94c061f38434a5ff08cc2ac86209f0f3e1c2f052fd87460a3a13fc38104fd4bee3e48fcaa5d71b7497552f987964bde7cd914aa5eb087c03752b98bca18aa411c4930a2a189c8d1882309dd25864b0863ca56b00e495c407187d601c432c8225256a10e2979c14507560622978c3e71fc116ee2a785bb1d31135e24d853909ad4bbe01992ed88263e7a81fcf7b207e45d28dfc043237d484e2069212a1c708e487152eb8942046c26d52e9828e129c08980eaa5cf097477852e58a3e119c20a84eca5c714dc21b52918cae10d276bc04908324a4476b4eb780723ada77bc26f1ded4b8635186670d0a16942ed52df86021a8a7dec5831f794b7612f9082a5b700cc7cf507d806e013c83e5027a04e0f4282cc45520b140ce0209032a5b3131c20551dd881e477296bc23f1fed3f661e18fd8a19f01048678c52a1f3080487c8eeea5ab00bc7cf52d384b61882241c99f0906296a968c6870d3d43ee13490faa59f194421a46438c7e190c1c885f31d494b360218dbe862b07f4016924881cf039c18a52cb83ea4922964c41d011943e687c87aea1bf124c86f509f82ee47b2825c3c100a6412a6dfc415213d357e37e8913070a0da231cc6390815313e6af813b1b7d312e6258c4ea58f10247c6827aa58b332c07e8c38a58719ec15a52c18ba63c1a33ac67505654afe17d8ec8a57b1a6466052bb803e003495cc21703914ade341869e8f031e0415a52b583060aba959c38f0df94ac61c38640a55f007c00690991e0e072a92ac41f24a94ab616a8280a03700ac020901b00b5471632591c4a5570bc434981b905894aa62ac90baa54f0114023878ca54b0e0c1dc42c185ea1a2416050a38832428a951c409049e187a950c6fb0c794a7e3289164a53b1e343b88272a53709a415652998d2a25a28acc07500e604940bf915902554a5e36e861ea2b3101c17981210586456434a84d4a52b1ea43c5529387820f0c8f5422790ae2154013405f85f205f402f40b380d602cc11352919ece4112947c45b14a11fb63a487eca51b3dc47808066a5170d641dd528981221ddc1475287873a1b4438a528580720ae410d81c4a50700dc91d428d851a0b841475281846a401293fc12324cd49f608c8080a4f701a42ea8066a163) (ReplayFast.packedGroup 6 0xcc89954278496046c84b8e96a84b1ec43995423806649dc0388cf0a84301c466f5417a06a33ca9ddc5311f314ee637490070e0e1c245334d91820e03ec6c853ab8bca441a9ccc4ad08154dde2af8d46a5733e2494dc6cf2745495e9f1880d24a31f3c8a5506587ca419285bc5672775419632c8434a05b09146794f5b8efe3d6a77cc59320b62bb431e89611df13cfe20e874c9c5b1b349d145ff84960a9a260c69312650ffe1ff8ee9098117ee10c8039280d0f8602783e0872705141c9408b802e0f72038c08b1fee01c22c1d3990795022e1238d0900e217fc2fd8071205a00cc2af83cb0f5e1cc43d28eab0f5a203440383b10466022c7168bc9042e4c1c91a82a50ca209a42af8d170bca107c106862b0d9a160c7124e2d876214f479f81890d8e04bc106929f1812085c98382a51c5a09a4049502d8066157c94d83ca80e301c46894f3f876214f40c4836927f20e2479f4fbba19a11b41f14f3f8a7a504c0c48fa702ad29c629e84d88bf701c42fd8a3389623f423fbc6cf0c0d196e79f8d4c8963159c25845fb8bf60ec481145ff81e642f22fdd4170bf609142fb80cf0bfe374c3288a6c8bff42ec07985f7019e290c2ff8a3314da10bc530818d0e1e1c44538925714dd17fe2fb865b14d9022e02090431f6e02ec0f5818501160a922fdc2450963157c680427180824192106c5e50bfd035e106914a81231cac3a0917a80e309c411982450122196403880d720460ec415582af04d207ac2588bf100823edc39587290f4e3aac75a93ab0bb70f9452344b1876214f4090941303120e3410840d78cb208cc03882470bee0864a0182a904d2459437280d689331b3453c40d79c3a2ff4366910314961e941f28eab1d6a386a048c271048a176c9dc8245006602446e984131f8e1f2439a87a700f20f2c1e485fb0ec612c467e4091844a091c12282330b4e00cc2578cf707624c34152864f04d2374c2098fc7012245543e487cf008e012439a87a7101a01e41e583c90bf61d8c21e80d71a0a4ae481692290ff21abc27384988bb7176c7dd409188263f1c89180908bb7086401c940704e2091c11987f70bb642dc928929b8f521f2c7e38d0ca4a3107c01983c90fe63e7c68750b78066352c20985f59f3e38fa2edc21904e208cc12385db184e0ec415282690072501c3fb85f7006617d42ac85c907963acc3d287a9007e3aac3e58fc724a2352a613c2471a11176e10c8039280e176a3fbc2190c9e176ea0182a91a56386c13491ae84e3309ca0e8659050642dc2ed8b5b04e20ec481a80331a0a179420f87f717ea508436683c9100a180a3fbcfc10e6a4a6a138c5a70bee00cc37287f726ee507c2b3827117e52d6e32c91648bb742dc32c822507d601c421c806f02fe0304061818320a209a42ed87ad100e203468b85e5083e40b45ad87030c05176e32c85f7006601dc1e585590bb647e40f290991d920b5c1c3836704cd508622a8bf4a16f3ca432c9165206a42dc3d78fd31f822f1a85bcbc7220633f2794c659044a0fac21c806f0182030c0c18f2920a140567728cfa9ed70f9485b4c27a02a50723fbc7f7268239aa3fbc5a70d9e309c7e08a4b0e6e1fdc1f287a9220639d2613c0331ed6309a80ac2190cb2500c2fb91650dca507c80a8a7892db196410c83eb1d8a00e49838eb31fba013480e909912da1a8aa0fc6cf14f14aee22a8d388beb092c1d882a502424ad495d81c70326064415e8281070e407c2fa83688fef00cc3fb480f8936203aa08c07b082601243998f99170a1ec47fa54018a7610e29fec56727323b927ddd41d048a3eec9dccdd3048a50445f84fbba83a091c10c941f1a56500c3278bd1008208cc1238d2b07620a94134803327fa352c04794010e864ee43758f911a8a410c29c80bb1f75507e5e49411882609142d394108fef10643fb541da7ea3432138c2711f81500e1d894029ddb1564776541b87aa2a7aa0cc413221d505e01984132442505681a8d0084e3107c02087330e6e3aac7c8808d011e09c402c5413a8260632794d0311e51504e0548188a8233f1c3e387cb1d563e448bd540f84423742a06d08f01e1502e35790529f3b3e7421354098e861ed475d540787d2497aa02cea920ad3dae22a81071ed5500e12582aea80301049ffc5e524a94ff620f8e36a7731d043d393b88fe7115471745758aea1a3c0e3408b825e09a4045427181420dec13887f2a7f71cd43d3903ea537010439587411f6e209c0f5929aa7f3128408d84d8a04f010c81350d98a6e43629fbc3f7148d4fd6297872ca7e700cc90793f18e6a1f247e353ef881e4fb628d8f98a7d7179477551b5806646d29b5c11526d54fa61bf83491fb54f9e81a8cfaa7cb049426e4ef59dea483a9f1c41125714f86208934aa7bf00cc91053dd824213722f5c2371bed17a62f485eaa7b70bbc16b49f184c627c29ecc5591fa1424e01990f30fde15643e4909303913ace01c8eb2a7af08dc6ed42578076095a9eac53909363f7a9e9c6c90cc54f468ab8cf2a79f09848e653cd892a33529e5c51b08461f249e4c7a71dca375291dc0cf14d9095e12b923aa78f157c11e86d30c0d17e622a8525234a1f242fc9196a78b0d1c1a6818ca7871a4c16153c1a1020b0c34784dca77f26041f1533f8072030c99f53bd87020eda3c0c7810f314eee1e58605900a)) (q (ReplayFast.packedGroup 6 0x49569dc9254a83b106413853a1883e09c29b3c13b1aa94d9610a820905ad48660a2830926d5205e098881724314d8629b93faa6774cec98b535f970a11546a6535b8482387a903c3e7252102460488d12a04f013c1f383dc8b4b0f2c1e482238ab2113c9aa4091a7ce024411182bf87d64a42111c223057e16946a18ce702061fcc7b945a5806616947ca8d0e8b4b4bb467442bfa7ce02442d282bf283937be3e4842a857f50ac11986551bde3432111c09127ce088c9a682bf170a50843f94a17849e481a15fc233240e314c01982bf04824bb469642bfa5da33f2111d3e7012250742d2934d044a1954019823326ce088c1548559057e09a41e587a50f5e1ea47558fd30f96285a629d3611a55285e75a8a171f8e33ea50bc0330482285c1f48d28981f103421249f5800a36fa048cc5327ce27d40488b85274200cc03d87371f221ccc3d88b85204e19542ed935e81232f241198c5327ce27d432a8033012215641e590bb0f5e1cc45aa81eb26ca303c9a9935b1fef040c6964c0f80661ebc3988b5503d608cc60785db1fee041c20c8d38a6cb4c34687810319bd02469f38655046618748438623227a343c68b841f012203cc083810301fa342466f8cc90db64c3491f936506120842629d3e713ea19546298bc9006601ec39b8f910e661ec45c290270bb6342a629cbc900664f9c9b3855907961ebc398823318a64d9c2b9942a98a70104a128c5319bd4d9e1198655269e188c84386d926ce50ae684824119e527d668689f527e9509e5fe824117e14d9e10c81c71e964ddc16152078caa08642b99367240d50961d886550dba4d3c090920722a615c49ac92ab058a4dde1538e67859a4dda4fac9f527cd37be9a78e671bdd02460198090a847041c7f5542180664bb468749f59a1a1954209842b046600cc3e387cb1d563e444fa8bc8a82f19f422985e8a82302fc67753f1a84a3aea9f3c07f1a294f6612982469ac31954311861d210e0abc15485ef257e3582407c537101d4dde1658280a04f00cc20c9026a6bf3f0439b87a922063892610c52b0a423082373c6e701d54d36112865504a64c32773c033020e4d7c3688ee6a6674d3c1898fdb0be2186a988c5371db94bee20284daa5c300cca0852a99da24b8480e500f8f924782733c0f32551304e29b900e981f08cc32c82af07560aa4134822300664bec2ed9303262215641e587a51d561ec4733882718263aec6074e67883210747335311a10e188c9998280a5f701fc71051ed8946143a6f7c0331bde156454051918f521f2c7e3518d87d20f7280dd33b0795024685d807920361cd40d08090a1f71ebc3988c5282d3057c0b482709fef1e943d78eab0e6227d26f7c6dd184e091c202844f26224cf2613c6dd0c4127d65aa90fb104d1b2e75588268bcf107c24b813b23190c3632a934c848f1b749aa4205820234d203fcc271fee309c123919113ea0c3402a8071006601dc14191ed1bde065c10b93071a62040403f873b0e661cdc4038eab0f621ea41e583c90aca156c97d90c71d6a464c8eb81d708764ddc09689ad040a1da439385e70d96180a9bbc7b123ae118c75590f5025e01248658d7d1c82128429b8508a5f727d469e4defa3da309c4fa830d006637bc080807f0e6e1ea47728d00a3f304e487a4defa06a37ba8f6c9f52859464661389f5061a00cca1091911a56040403f87370f524ddc1e55191a842309c97d49f5861a091c038822513ea00e48c8865907d63b0c037804b23da08cc9a193d923f14d0e18080c8a3db0aa4157838123d946466868c2723224bec1238c2700e20884019807b170a1ccc39a87b10f92474c7b48ce4a323309c01991912846309e1868c26a64f426435186850395411616b8a33055a40561c286409fa30e240aa4f6988f2475a4fac071048e0c344fa8fd1208a00cc1f590151e4a3da2822d0450c9e291a822cfd1206a27d4123830d006601ec39d8807208a291c1f593e6a08b19646ff929b1a553c967928d2a9fa327d48224a3384ea4fc24fad023061b0c341238071146600e410b824b264e3f442ac93431ffa071ca0b94271d6e27ec033842f0192204405689f4a84f3fdc6a35417861a4bec993830d285d4c9e519824b048e085c01c830d28423f442ac8ffd1d86343418692fb8066464603d873525f528ce1868a33048e46449f3830d208b00cc03d87350f923f2ca15430d8466091c01993270abe0f2c3d28eab0f620c34a0b8217260e342c0248eb5208a09a468b86510551497e1f3925ea64f08cc1238071061a4c9c6898217007219641f58ec3240601bc02580c8a6f7134422d5327848e09141868dd923231964816c3eb148d0c3681694211a1a00cc8c880f301ea040c6878cc926f612841238217007208cc01985592686072484b94271f8e06440778389264e1f2418687a7243a0f24227844ca7e309dc16b519180664fc403c4f95931e3e548c84247848e2f22a1ac09b0ce1091e1238eef0f5e1cc48fb9420886b0fcc21a4247848e50847d2c033017e3e92a15d03500e23672123cd132856505ca108247006650d403c87371f2247daa1ac233006603cc07a81031a1233246878041286a15641e587af0e624c62a1ac4a1043219640e3909701de0d14157543387ca10c2a18c0bf04e150ae686942b179150be7fb942d80e236baa15d4212853) (ReplayFast.packedGroup 6 0x40fa85bc96122a138860488c9e8e4300bc3908fc09b971a7c77e86830c3536fe2f681190942095432580892182187a6d1c4130262023475593809b4304e487846bb8d761bda1fcc45507f23e7a6cdc6490861308e019810721b92e863f28de31c422fd23f2c7e51cae07d461147e583ee07f460544159d7641e477240d9882a0362099c1391b35001628f8497026610549c18dbf0fca00148694b6587820fca5a5cb4b063a2d9227dc4fb21c12806337866b09591f766d08a011b95130e22a87dd0985155601a90b6832b00940ca866f0cd615549cc415189fa0542582c13902623662581cba1160616a45824ba18b5e16b45d04a018abe158c6d1447586e20dcc50043d99302009c1ec80b708e953160d18d00a97304ec8e150f9805e43e23a7c4130e9d3dce7b9873529725312a63d0f52246303aa62c7c9181d530e0a4814b270d5306320863d03ca1682a5fc51b224152f607a94bca443000491054bd90321ccc8f754bb87060eda3f3c7e7244d3a9e2b38ea6a9733da439954b7888a110c07754b596aa1cac91bc7a7246d3c6e0e982851e3552ce17882d6a96352c4192833f067a2b22a58d4b115760d0c59d54b1865a0cac5614b35867e0cb459a54af8e0e2c1a63ec4df1f5d262e4c58dcc863f0c7c19c833116752c4e5898c7ca95b432c89191dc982b3054a41c1f51c4308046804c15982a07dc5f94b17962e3882984c7072905382e11b8e0a861b094c1864f6b8c9a3daa901c07526111e76125920289031e742404815883e20528b3c53922cd064e2b78192a8d30beca3442b78d020ada9eac14b27a93eb68668faca1db101487654ab8d76102a816c6330a0d154e9278037205a170492f4003826214a422a84950aa645f400187d896231f1c5884817881a205c40d51678936459a7b4c7b11ed152a601990c69e3f138c69744258826109220bc51d092e105a710cf1f1c41529e0278eb2a94b3e6c21352118ac6406a3efc02d242112fe1e587df097d064e0c994a38b32155a5c1c1f5170552861379154a087109c88d9042a0eb00bc7c887a920ea2d52768c3eb1da1527e4b08278a93b164c76f949b8c7a258480653afa0aa4ebc3a0549984de3ed2a4bc64d22c952561f28fe8a1e3107c878549380a2025c1ee80b51d2d51c60c39471031152462099221000245522f5c23f0bd5523e1698278a7af08fc9eb548d81fa333a724ce7125ae3922a45c23f1c19521e22d943d290d522631b838f0df1521e0678c7516e1005e007801700d5004600c801100d52ebe11b823f1c052dae1c0838d03152da651d8b69175e2daaa42c66f1d292ebe3838bae96d71bfc5b54baf8e1a2ebaa41c6ff0e0a2d92a40c29905ee4ef263acc750abe158c63b547f9f523c0a936d26d011d43be8778742a5cb116c51e506f8ab2309a6dfcdbf20de4b92212c51b084a445475d547d805e44caa3dc4a700ea47caa3cc25d239151de995861aa8eb3aac76a5473809e0f7c2dd806aa1f7440c017804121f54126296911f0f921f6c7c49048a8e30be4065546f8c9210da933c11724cd51b609890f4a8d70ad408487550f0951a62e386a0a8cf0bec34286a296170acc3b58206856f0b7415b4ae38b7a1a7c3538667059a167a570c5c71df91f562a587d4958b2b8c570870515b12ad655a8b0b158a2aec18f8abc958b0cc41928ac49c17090470554659f5e296c533847b14a1518e37f8a38a8c34ee453545578bde155aa2fced5224610b2a2ecced1a9a040c62250d180724344036545b89ea102aa2cc03903920bc49c3902f272502c622480b101394b2602092c8a8af1a1c3515455806250628a2d1452425514e08e90b4904f104c4135451849e08642b981c6a89f0804924544d823a486aa25d14b22464152a24c5ed229d511e5118a19065229a29f5c11121714f0614082a49feb1fec3c143f987f245f254acff50849058e01b92e682bf057c0b1815b1595057e54a815f1509285650a8a1f065228e23bbc777200945e609880f51f961f248bc87c68e9f1d3c9c0c7c7131d205e75593c08e9f3aac3a78816a49700bc97651cf959e0ca4562514d84ba0202753c245229a3a9c862457f8afe136a2a8c5510b3d1ce68e78739098546c69d593eb00024e0440047cd8ae246c2118c23124960efc0e447c18e321f043e650ef9f224c626b0c2190ae6358282fc11921de128400780eb01de0e2482f5335a32e4cd2928d0c5100e49429e0c52d22392a6e3758a9aa6370bcc9e052cd8dba088a0cec19d0e353fb698d8fed1c59105e20b8467259a1bac3db87e909d53b2e0168ecaa88b4b346424ecb83fa3b2a106c6cd0419510e1288117010d473e01891cea08f411c3ec49f593ea01ea9b6c8d50346237a370c66d0dc1403e056847493eb1cd480747e79fda431206cc46702664db424b80f70fca1f9c3a887b513ea0362a20cea900cd50fe01a9324a5ef4bdc7725397806a4e5a7dec5631f7950f622a8c40a877463c61b54398822103c65f4c65993e03dc632535b8c3e188c2f7857c9bb34d6c6ec4f4f8cd23d3aa1bc30305ad333666680fb020e334a111c0330e6a1e9c03c83cb079203cc111542f81e203ac0898312a7f30e2418c50238dba4fe2589d0231625441688280ee96272c4c7104fe38da23f8a247c527091d50b60249072a84b11546a7503f901e14dc39987a5207d)))) (q (q (q (ReplayFast.packedGroup 6 0x26ba62fc3c309b2117a362c6c51fb131369ad80ce98630fac06749e98dfe27a2562d2fb252d29be1c0829b077927ce21785469317320c70882371ba917f645e8c4c86a71af476d4063a45a005c1a9806323520bcc562820b8072082a0eec98b0472319a066c0370101018e4498baf002e0d4c4f9801706aa0d5c1098baf00c6005c1ab8a41149603342fe8c3114dd03360ee80cd1a9d2ebe34482f30d45018e17980630d121a8a450c4132085018e0318893175e077470882f3114130c62428a52975f005c1aa83570425018e17980cb002e44241d4835300ca018c5d78c3127b52ebe00b835322124a0c0c181dd019a0d541ab89f3042627f65d78cb7047231c24f9c9f713fa12144f94c578812496a62ac4070802009a5d4c4a1093a02725d1c0372391077644981dc96074f5c4c54a45880e136a0eed22d002e0d541ab84dd23520d4c01c81dd0417082c61841dd802e291488440cd85e6005c0ee80cd158b0324522c3a91d5103360ee8017019a0ea49ed41dd85e60774450c01707620322259cbb7192a07f46344213914212ca0eed22d03ba005c1a982132352064401c81c88427005c1ab83530426290e2f686208427005c1ab835305e60b441aa8ba504262044064824705a217743118177246218842198409080a17c41f3915d0a162b1480789bd11423a1c72a8e6f1dae3a2a2eec4030c41084e00b835505e60d5c1a9862305a22e940ee86530c8e0ef40bb8213186246a4123922d205e01ac1f48f8f058a19a433291eb0df251942cbd3370a15084e17982130072032a109c01706ae0d4c17982d10c460ef40bb86470ca60d545d281dd23520b1412386690cca1a2437c80cb00c617742cb91eb0a1a51920eec2f303ba2c0c8d441dd802e0d4c1aa81dd048e2e8c916821300ca204471d8a49148a290a5d1c01706a60d5417983570c460b441518ba5174612ca5d2c18307792e8e00b835706a6188c15182d105e60ef400b835703062282581c20b0195213e1138865090a213a562c4df201e13824edc3771efd26ee4dd89be9123223c44880269377276c4dd4a5f938a271c37f89c291cf0a144d642e985d23c6a00bc8e7002e42041dd818302fa26ec84c91e693b712144e149d18e161c04572426184c20202499c1830775239e1798c5f11cd243e28d8fb291cf42047a588a101e64c6c68748a181e6533ca6544e38d32365a270c90f09c6276c27089d09137315469744e59a5e148469544e389c6139452f489585e62c0a449c2f318bd079e0f388a08bbf014c9d841e79126121444d401785e6032c2ef82f3058619a404e86930d12005c473926103ce4204032806300c203241d58ba51d520a5c0d78f192992225401388979126228423d889691cf177c0be81250f4649822efc2f301920bcc16186930d12199493081e7299a060c1d5817702fa4d948b686fb18ae0a8456241e783ce533417980f312662e8c47385df24c20b0c84f8c6528ba1a4c1d5936518ad177e07985de91cf03cc2ef8ba303ce239c0c180f326362b4a5d1c93301e6005ca668ba91746172484f85df18ae2b4c632c2f32636317e0c180c898af03a484b9260986306440e44ba397520bcc9e18ba2975308649304ba392660bcc5d185d9174f1a2498582c097472e8c499c0f32212060c2ef931b299a079c14b82a12212060c1d5817712662b4e6668ba9187524ce11980f326d603b48b68405201a498421b85df0c82093c0488ba71881177e8349260802f24cc00b869305460a8417992611ffa3adc0654017802e4982195c9af136a0cb44e2414d829a28a419589fe829b0d0c19789ec818b317c695401792661a2417985df018a079c0a683ab26ca2b4c00b80ca95a753340f389330d1203142ef814d02ee3a7c83480e901222b4a0a6ce9f20d251744dc40c583ce533417985df1d3e4c6c8348183018a085c00b814d1d2e239c4dc4ad395a6315a2efc2190bc2177c0df8ba397460aa2487ca6b14b613a44e948e791ce319462b48e791ce362c0808d6491cf03ec07a8dc0914b22946e08d8b01f239a2452c8a51aca03fc6e448a5820a03dc6cb41e78b4e20440f34881a096167a0a6c3830299079e17993c303cd082644088e7121e0cac45241e785e6032c17981e70542498495a819127b60eac06441e79862498410482a903ce06fc5364c319862082414d8ba313c63fb62d68a7297470e040f293da829b2e8c0a64c3183ce24cc3498a6e841349840dc82a314da079e93081e7041230c41d594b29863079c93082170199079e0f391089753333461880ff18812e9617980cb1d52064495a41e7a4c20eac2ac82f303ce0a849ed8191256a032a581c2c30cd202720f3d2610ab22c0c1d593db03ca0aa412781bd0466079c0c88b7b02fa41a40c185a7086e2e9498d93e7174e157c65b4ba7989230fc7f68c46974b166c41083f097272e9c5d2870117252e8e88280e896072c0c5d48ba2929312e425b8948a99f12e425b8a50913311ec42948959132225423d88a2a99b0bcc1bf82c30cca0c4a259d4cb137e12cc4dd54cb938a296425a8a68904307a4410859b269153261ea8472a97f157c69153998076020a3fac7f523054e0e3f7911523ad0fe601983f8a70300d4976535d800252b21fcc10307f1438629386cd26b9434e09d94bea19701248a350a9806642a4865503f8936) (ReplayFast.packedGroup 6 0x54362d588cc9fb31acc7ec4ba785b22e9a472c8e50b52237aa85d08b05ee29bc32248f38dfe219a476c8f311d9231646288d0a2e70f14012801322e61a142be55098af607124bcc40311d21a84342861a924b1acc79b48cf924a25ea462c8c50e1a233a492c9790e1a24924a1c91712861c344a2497f930625fc3868928aa0f26143818982aa0b454481885c512c10a6617b8298aa070f0c1e08867091611fc41591eb10a5540601280130036008c11353ff84de4ffaa77c4012526143aa72c57304bd52be0098ef0a147004c778835901051da685187c68427084c3b482029ee73dcc8ba53718ab24c3a2e4c5c910994a36100873ea39f3ab47e0518d8bca44162589028a19304740414ff78026006c9464f79911a24241978930837b06bc0de80269e4f0b3c7bc4c5d809e4632584d1cf15930c7419a8ac8960f01d42508ede8dc319a43704afb88b6113257cc5ed22091f863f090c881b3147c06c4af7849e195c30f4af38af645ca557c81b2246452a379c6f322011f8604d92328ceb0b34161922a86f3050c9b8434986f2184c1a4843715e5183624987e08693184c34586190c1a19d455785110376004c006840b0d6a12443718543261a19d401c80290d8e539468f834917a52bce57980390ae60fda57acff718ba04040828c4095e7184c5234ae783ca3cbc31e47e18a2e1f82557c013001a183420586b5094648ca3cac4a5246519d62b7868b203e0034306801308150de62b98d1286931b5c30686190c264a5c0dd820115e6070c01d856f0ae6065c345834906ba2bec14394af15ea0e3c573434986362bdc009800d155e53bc57d83491eea2be458386750efa1e541bc8b09070a2b9ea80915086f31ac41bc870513b63c9c580817b15cd5406009800d06a6102aa77caf3072a0a1c1b18af5070e52bc37c863922a2128c79054af96121a7ca575353877e3bfc0e54ef58afa093c2bc49bb847e26ec13780011de94a967be92a4a1170bdc1518f8285d316bc1744ff7a6a630ca47ac2cb059a0b3c84548f391ea1c344794c9d843600e4037801105e6071262ecc5d1fee53bc64e4c5da6a631729c9c07500964e4a902d2050f151dae3488f1686eb02841ba8788840f0b9c103876b056d0a661c08299077948f60d9923ca9ff0bdc14e83b6a8d31a14a3454fd89361362a7dd0cd07c553e63438f74860f035418354f785ba4b0aa7ac4b919a52c2e27a8f188cff19fc0d18b0aa45f0284917546b81aa51aaa79c0351f3953c621785c907d9079631e81e50c8153be0828c3aa9db094483554eb8062090403d54e98bda191c31e4d83892a360aa73c23320d62c0e0ee8b0319112ac61948ab083bb2c0c0ee54e588aa482aa71c2372681160e2af8582a9c300cc90754df8a4a0ed2a6ecb95172e1c345b04f979f2e42c2a6dc23f221d53662f2874ca9af0624a098fa9019553562488a709f7b07dc7de54d380e234caa68c6532865533e11b910e973f1f24119822296cf2e745cf870d16cd53363259152a0bb19b433286c320b92b1636e8ac4a99700bc98754c98dae1b6c7ec4767805e1d9aa62c1f5005a1cfaa5ac6b51f91482616882cb045d12fe30f861d0d8e156425f4eed80661b7494b861b04663bb2280c501241152ce0eb862915210c1e1bb830702821d643cd415587060552317c1d30512080a275c39d046a0a3a1f0c6eb207218bc1fe858109d6118c1f0545d8926106c896540186320d9a9fec5ed0c92372a9edc25501014f5e25380eaa7871b949d8c6cd171535867c38d60901308fc862880110123aac7e98ed50002483a9b5c04f07d201b29adc2391a3149be11c81f524dd498622384ff0959496e87a91230fdd48c63e58511181d48b622483e2a43711a41f151e78946102a572c6530ae23ecc30f4acb95ca2b34568870515952b968f38ae50e122b6a8f3c7070e222b7a8d6c2230f9141d602090750e8646ea8aec073006e0f62884c20124dd2ca659492b316fd43e620e826f0dd618ba2cdc04121f1014e029859b07bd441632486408e7f01045aa873f1da9428636993fc815702ac064509583fa52d2821c5ed0c964d1a807c6991fdb42843d640fd806603f424a917c9f671b5c3384bab97560f8a6b0c24f1ac13dfe1ba8ebd174d3dd617d86a09e370beca2b4f19870a40325d3c67b066a0aca17ac2f5174d3ade1af8f349d3f1a2484a40b7816e46b26cbc0ab002d076e0ed81b49b171aec7a6861e9acb0894a034ccd8246486a218c3e708612ebe26784588f8b179420f87c494b7169c0484a578da6130a527c3e7139926ae09889aa94530faca004a218b565312405c80b1f8128465058a0f0e0a28424f0c26f140926ee137841f24d9224e0249474909f27944f085a913bd138e50e831d145111e62828391016a1bec336847684270dec050878880c713fc806406194ce29a437f8a6a802f48b44498063002e0d541ab806109ba1a4c22e849d09b1018622d801700c62ebc449910905e63cb40d881c3109e4aac1d4817706aa0d141ab821308f201844dd4479a05e01aa030c06108f2273c52a885114ae294451080d50b92009c23f84e3199a293a23cc47914ce089c5118a6513a611ec2e480d514b63334271447988f212144338a5d004e02c4666c44922da3a52427c01d002a116c4274c659fda29da4d8c0331eea0f32473c9b111ce)) (q (ReplayFast.packedGroup 6 0x100c1e082eb052e18fc78a861b05b60bac14e83b12a36099a175c2eb05b60bf684c950885d7100c17a861f07620b6c17d809f0802008c1608307103a0bac0ba80f128ae100419642eb8762027c20182f50c3e0b6c1608307103a100426c82ea85eb0ec416d82fb013e1004012801300460dd415082a30bba0724a5782f505fa05d4183881d01e2515c196c4d502550c1e4758907067e2c4a17ec40109b20bac40e88eb11560d0c58942eb8802008c07782eb16262b4c44142eb85d6220c19788d885d70d0c196888885cb028c42442db81460b6c4244109814622c448486ad111a3de44ed80d50f361d5408484af0972116c48d42db90ce1c2c04f80250026006c01182270e160adc07981590802008c0bd818301d620cc437882b05b6081c42242db81420e1443186ad065e0ddc4ed83070f32137c17593b722be18dc42f81d7107d0adea808181105d0ace1bf82ef068a0eda103c3851e79080e3c089da813f027c479886a8343100c200837f0d8902f61e187e2813f009400981a1013e0b844a69099040624143408f0928ce169c05e89448407027c170894d0cf2068401280131e12519c2d38941017b3dc42e181cb13061ba4201863d0d5624044b888cd12ee0b6c0d1854b03aa02f4949895508761c9c3be87f105661b3c2b440bd92020b6c43d82b7040e34143be86ed017a1e2204fc1a11f1e25141ba87012a4a06847c7809f05c224da04fc70103420f0c1e0893b1e12169c2de85d3127e231c0ea909911f20b6c0d18203127211cc94984fb013e21dc45a82b706fa3af2101c1a305b60754380893b0cee1aac21d82e50e4a1db423e82b3040621dc18d828312650b962a5866283431ba40518931021f24a4a91891681470e5405186e90e0624c44c695072a462512051c395014626440d0897f13120bf44ba810f0b4e16a42ce88ce821f028c4c881a112ce0e544c482e505fa25d44a1950f12b225fc21783c30782043c31b834d11da1ff43b6847b07da25442ea87e3118a24140d1862e821f028c4c881a112ce0e544c482e505fa25d44a1950f12b225fc21783c3078243ac488847b07de0fb44a880550b7e17543f188cf118a043c482434d92fe189431b863311da233c0eb8a9085fb0e540d089430342259c1ca897f078253c20d0c0a3034225142e58b648343028c0d0898285c30f0ca9041a1814606842e889448343028c4c881a112f620444a28f71120a25d4012801311a2072c51041a18b7a16720a8c5d125a1043e2d581d5063a19fa051c70f2a2e0544051896b2a5e52243328f8506e5028e0a8810f2a2e0d3417e83a52a4606844a3950f2912199435486bf25be3e144638937127a21dc49c890b127e0b840ea8679014610ec1b88ebe874b0bf41e283c12a0e25344b8950f1d3a19e44a0895512ee3dc421d950d0a96233484c890103462e9c3be87830e4e1f5c364856885fb1a1496f83752a0e253443d950f2a3d0546087951705fa0e941a6845902a2541ca91894682a3100c1e0950f2396054435486430b8e3c541ba863e8c872d94a9185c30c85171e3128941118e24dc49e89390c6619e421d87d5127d11667b8894702a219947c28940874b1c3c1d2437388b20dca17ed5170e1e0bf41d2c96b2a5e4b042e3837386e625741bac3a506e9171ea9784598ba224ea1b9c5591192009400988110b3a072c47e8a2112bd0d361e18687069a228c22c42fd85fa0dca1bac57b0b8e45ca1b9d517078a0f0ca8388f11172543c1b98955014a1dfc4b8857b0d0a233496f8f2105c2074c144887b121a058419183750f3d1dfe4a08f71119a426417081d31202068c7bf43a58c2a54a21a6c3c309a2229a17ed5272a2d0b661a6881c82a30e44752410f9fee253c386845b021e54b4481410f81e6259c4c688ff072a25fc19d870d078a0f0c1e082d925861df4087887d2626255c22e86650d2252244b988ed06e605444628f6105fa233c45d81d70f11043e19d82d925861dfc3d087850eaa116c257844f131a0e544bf83c302ce043c22e8665291223b41b983a5050e2e124a7c0f30e1a100426d894f0972343a7fbc0f32a62116ca99953516cb3fdc5b255358e1e24ec49b89471e02543c43b847d127154ce079953108b654cc25c894d0ba224daa99c0f32a62343a22fc69508bd54b60798401078654b245dc09f014a03240bc88ba82a30dcc16c81a303a60a245d3877d0efe1e243d0809f014a0e9445d815907220542498c96b126a24c43808920aa6310041e1952109b554be4c1870f12c523fe200802301de23fc075498d931a1c343838990aa5b1f8c26d552ba5d2244aa94c3c50d0a171c2bc5509804a004ca8481ccaa4f548c426552592ba24f4a91c3c10ba210bc1f6550f87860f04a8748a78d0e1162451c4010786229c26d870d11465486343845caa3f11f44aa551d929a121c43d4c5f88021a1c62f551b804a004c17d9326a02b0e0480a536d8026020a74dc01321463bc415083ba91ff13f4489459d878a0f042ce46358ba221320d0c3c5078218d474d419fa6da067c0d088fe92d7546c4c8870912d5546e387870312dd259e4b389890e2225aa5d7c68d175d26364c68703131154661c8827caa2f1c34433551580ce0fbaa89c47b1235259e386870f12cd21f643e870d10e9544623d891c8b3b18cc2ce4f0b859a3c2aa87c4f908dd) (ReplayFast.packedGroup 6 0x75c1bd80a503f21e343c887570ffa16242a68763232e12540a0445f870a4542109d14503ae491c45082e7042511669878f9d0cfa1f4a21dc40f2971100e88d91a284bf19a42564161892a3312087c10f04bd057e0af816502c205745434401888e112476f888087eb1a447ff43d388aa347a1e2c7030e0e29f21a0d1231b410cf61a0833d13fd0c9e194832713890f0e51289c1064e286a1e0cf0b04fd0e96009900d29561bea1bbc40d23c90dd653685af14ed07a602681e886e7106492c90f51d6a04dc94e437184864d6a1a6c45519f90cce2068c0f222a0f4a196c02f11410c1e01a8c3485fb076431f42f5806630d2175c0f719a90ba66958f9918750b966658d1901fe347a170cdc51a550ade08b914c853739dc7488e8f1cba32ec11f820384de027e01990ae804b012411f90a880470a1c7ad85cc803743dc40286008027008c43195270036004c426401b856e008a009c8630782008c21783ed0026006c1f7927b25260b92011c20310920094009801b0046089c04f829b0e220b82172c86711322142151c23d19dd0a6e1018849013e1c247ec886e8407027c101868d1fb221bc151829b10ad0ade04f83c3175d0a6e04f83c3175e080e42880250026006c011820305360adc11342e18d06219a15bc09f0d660f141e186710d06540a14dc09f040645bc42986b3078a0f0c338868308f6219a101c86f10c6027c1e282030d16184c2e4857884070a8c42b952710ce080c1e0885b109a16bc217829b107e0adca59885f0b7e0fb215bc29b107e549c433820310b6027c3fe876d05d2122441d882b05420d6c499429baa4e219c14d8381056e122441542a3813e1c1443388630c6a0352101c8370406218c04f80b310de0a8c7a88867109a1c142ea8857085e197a101c837013e0f141e082e11ec23d4443382e504063f62172cf5524d10b8641b8403078a0f047aa863f1eba17144264203813e1a3c3458f5105460f141e08f61004a004c0598f0522c2189418d90a306b653240e68b0311c2235446988df11ca0b7c0eb82031fea2a4216ec5630ace398a16dce4f1cbe03646c342b783063b0215ac03321b90a761378e0e84fb0b3c16a822e84cf10144c3420786662b22101c681056906961e191e68343013c1ee419f86722cd20a8c0330795043e2b685908213029c44a40d58d063dd205ec4470a0102ce1c2827c81470b3c7dd400381f2000a04fc86b017a027c01280130036008c433870b044d027e05180b3109a218c217810905f2151c04f82a11f062e941c194ee813f218c05180b302120be442683c1085e0fd401283ed1d36169ca78809f0026072443783851f06193c04886f90cca0b1406a4109909a218c21780a30166004c00d83c1040e422ca8a40bd817a549c05182fb0166027c08483b9070a2612084c0a305f602cc04f8403109a2d947b885c30b964264351951b0c3619944c283851f061be431f829727ce428c06acc35033e232c46181a5118102f605e89410166028c17d809f017a26147c18385080610041e183c101aa3c248f586a30b86199478886f90a1218fc0548a3281ab028c17d9457017a54744b140bd81463e3c42640a3814602f406a80bd0146043a05ec0a3016625fc496870b124202f44f98942817b028c496870b124202f447b82df013e24d427c84fd123a22c40a889090d5a0ca40844151814a028c496897f013e24d41e283c30d7e3c8487594890c4a18cc47688cf06f6075c16487fb22d611ec491869112350426051809f126a24b4385892109f2247427e810926f6544a084c0a3116224b405e88f705be19ec101888c817b028c84c892d0212247405e951282130f0c1e2809f014624d40d08f21213224b4385892102a222341e084f908f23a54458810902b621d20d0c0a301664264496870b124205444bf84010d2a136c4a1842f0a910546051809f126a054448d892d2a1e54420a8c3c309a2117a06ac9211252035418088d7122d0356494887501aa121c48d40d582a2245a059c2e505b6100405982e10302136c0d080d5040f027c43740d587520c6c0c0802305c2060c200817b01d60bec00d950f01720b5c0e88f3d108a4264011840101d6081c456888511f60354a7a4207804610040758267053a12e443c8207116d0a7666980d51065099e43f8871040f0ddc16e80a11d7a53da0d0c1810046004c041840102f603ac2888ad3056d02ce16d809f08020f0c1e080b305a60e141c1837f03420ea44b78915117e142c3448477120e256c1948f1e8167099c16d82fb076e0a74059820721460d6416d8023053a0094009801b2a020bac7c7889085d708cc1e084b71f1e10cc69c8c4125c2350a14ec40102421362103c2db04ce52bc1ba85dd040e05f41aa950916062374439829d090e236a14ec3c3114d081e04f82db04ce0dd42ee820721320daa103d4af00460acca848b0311d654ac10340b384ce0b6c05994af11c6100c30f82fd160502ce13382db05f60edc200834706b2136462f82f5053a02cc011840101de258c48682eb113d02ce009801b02ee02cc2eb806685eb0bec7ba89790d0a227c4b889491a9a157c6a7429d886e0a72175c94d1e7222e214ec3c105d5099e009801b07820bd413394af26da0a740be843700ce0bae1f7894084cf027c17a898507560b6c17d8267110e1be2133c2f505b6))) (q (q (ReplayFast.packedGroup 6 0x16e3bb87090eee33d402d877725c2090468c8033081a3e7c2e9872680b7016c58192e08fbf3e7c65947778eee1f5602d8c368eef4b843ea840d00661dda3eacaaf0faa34043ef85c90dba4b848798233047615648418df08fbf103401994db1bb51f5e20687ef0f8e3aac3d88eb5232609ac22c47d5881a1e8601994ce8f3f14c466f47779f3e1c9e02d898a8e2f10344fa470980b630e2376c2370062537a02dc6ed00b6046438b46ed80b61c5c250925b025e462407546c99f86003c8c584a120c116f62f18fb088f71514520410d822241a202dcd0f00b601dc20683cf08f616f466f810d223e1f1c75587b123f2497468a8d170cf634422dec47b27d616f202dc077079e016c08687ef019b1f243d385a480b7016c2de847b022203341198257081a342436984270f921f6c7c487a70c060cce1fe83328b7b4eb45e44591892614547f791a28adb2074076405b8e2e01dc1e7805b19be04342b687090b7a1c9c36486ed0b211b269c586c88e4f01dc1e7805b021a15b466f87090b7a012438b867b0e4d1c26206911f0f921e9c0249147262e0124a56858f0e2d1bb66a88ecb0e35164602494ad228e380433d8e04826b04d46ae458f9a0a340c33d8cfe8adb016c66f856d0b1e33ca02dc5910e2e044402d90b31a9e164438b811100b642cc206938f1a0516462b6859119e5016e02d87770e2e4fac5e4405b80b61c2402a86ec80b71c5c9f5805b17a51e6e08f80730d0f459c3438fa68f33158c9a24789805e425238bc40d084e1f1c7558717199251b466f4785a94a35aa38bd1bf08f63f5c38b4783a6ce33623bbc31519e511ee3c1847b19be10346698777084d1e0e23d8cdf0e9e332223dc47b1a1d15b67b68cfc88f7332423d8495081a1fbc3e487db0f4e0ccc88645699ffa4d2223dc56908f615b22b4c56d010a336412b8d33284a15a22b6c56d1a1d1c26021840d19fa1c2468f456da75a15b23c0d4831b0915a624a85688eff115451e471b9a9e463c5e9456d8ada3324687871b2702340a38dd44d217203cc38d938119ed1da6a528d4c8adb15b45e9471b892a140238bcbdf00921fbc3e38eab0f6243d484691d7025e300c231902a8e133b3439587291f221e9c3d887cb152a4672376d3ad0adb1034376405b82b22f246838cf3155e016c2b68c0e8be7531460245bda716380a2d2c55f0b7915b68c887088ad303fc2b444bb9d763a22199c52508aa12ea109c4a5081504360868213186e1e8c6878cdf0666341c0248da3081a412466492671a110fbe017924886670fbc90f8d14856312942f9840a842704341588c3719be084c71d8d5b102e1e8c691421399be343c68b852d244e1f1c7558eb504d21f3c3e18049102e084c19986291792087c683824d054a0e543668714856304342b68c871912337c50b82b11916205c63d42b199720ac4648456d810a345223dc0851c790fbe0428e44821b30dc3b4810d19be0fbc02494ad1a210fbe66f83ef1eda14c481094c7178e04c485c8119198d0fbe039866307de046485c902117b10fbe29894c702623362086ccdf021a0fbc97b8cf284272abc97b802f04250fbe9c28d04821b043468a42b19036448c7e5413799e65314683410d8ed2337c210877f021a04dc01a82b1231e0fbc0638fcb0f921f1c3d387b10792475c23e8bd70caa2a62158c035155e337c0248bcb006e51e42988fcb06661f243e787c70f4e1f0c75587b107923ad48eb847b0c520e7c38b4137955e33d48c78bc6821b043409ad18f17b504363b48d05006a337c02494ad095e15b401b9479073e14c4a638c0f066604c409b81350f921f1c3e885a50f4e3aac3d8876107923ad48eb845103ae11f423d8a9102e21fe43fe87530e3a1e44086871b05620664176456d99be10841f78c2b181a15b41d183bb14551dde891946c8b4b00d498291e2873f0e8c1cf8d188adb1ddc2b685a48eff408466f477d8e0629ea362c6c50fbd169636e825d28f2048c01485a48eef1b7409194fc8edb4d0c80e47699a1e1d5e9c08cf28b1f159c2c7475584a2045c0664727a95a38e2392c81b04de1dda109c04922961f1c8aa8eab042643d2384d19d1d9a3da439446f9a31e321a376d38f178d163e98e80352609155e2c785568d9338145578de28d8b446c21646b59db6102a356c1e1004d068e0d18b4681f3041407c8be08d57148c9bf8d6e8d53192c12986d722a506f631a84ac8027004c0de46a380264e4a344c01321211a1e00994b483b7004c0ed468580264b62340c0131b2d02de00980b68157004c055467f802645721ecc01307b119ee00990c28cf3004ca2d467780265162331c0132891193e00990d48c73004c31c46438026488a31ac0130d6918c6009914e8c5f004c76945dd802618c22ebc013154d17560098ea08817004c20541b5802606d2013c013004d140e28183a48ba71b742e4c5c90b9b08cc97045c984461f243f745c7a27a43022dfc217049e19542b991290552082c75c45bd88aa0f1a2d5c56304820ad22cec5ed0ed21fba2c8c40d271d162629084eb0af33efc214456d8f5248c22b4c5251fe11406368852b1fde474a18bc6c3062d13ee01a8fbc89a31154292917c82c3045c0b044b9889648ca25bc61b08f342dca74447784a2472202dc02d008610343e487c70f963aac3d88f911d6a43d4909917700b6) (ReplayFast.packedGroup 6 0x10ae20986ac832b201411081951a0200d49768d4c832b20cc209880507f200dc8c78221009e1894277819509be529467e8413294a17dc3a7858e832b104c0398799294a109c3e88761085609740ca442b885638043558dec8857104c296874f0f0a10ac6b847998f321d3c4c78f9b1ad113be4198413100a17b41fc807323e600dc8c7804f016a0adc33d94a5084e1f1c75587931092380429184ee9093104c21387c7294a03442fb86250b1e20cc29687931d560fe433d82b7100a17b403991f3006e463c02780b509df150427747999caa1e646f148338826201411080b5106634049c78dc89067104c05a86ada94a33720cac5ed23e60dec3108635032913b620981390a4613b2277c413092201cc2f68139234e13bc13486e90c8a0e7c1dd8ae901ca1ab21fcc80507f22c1c11080b50bda104c419884d1b5e21242098dd927752136209883b109a45e46b348378bda20da426c83b1b392126019910f261e08cc8374845816a337a41bc6dd106d20ce4028221016a316c622937d18cd0fe64028221082620cc1fc8845109a34042988848909b4df467e43f98a5a0fe49c08c34909302447cc82371cad2116638937d19691e6601a87989067104c4028221016a20cc6cf94a51b9120ce9c092ef18b120869ae93449033074c68d42b7806e0ada268c0f7103102d605a90b901e63f5c03985ed100a08848f984911a1a134467e85251fe5134626884130ed1134601a84d0832b065425684470bbd1c267288ee71ca516c673f8ee71d0102d63848805016a208461f8dd320862c1c1108e332156158c991804f1b02394c34c841d0a3a125c09d93170f5a1e94391879309da118c1f185810b6120863848d2b100a02d45838221187e16146298d47056a33ea05ac709100a088405a883318de32bc6478cab0ac607dc22a86991fda0f1a05ac805016a2082419ccfb0442351c8558d1c8f1b09043c648218e1234ac4028221104230fc4198d011cfe09049a048339066508c6fc48338482158c8558c231ca1208661f809118a634ac9b18c231a851c264028709044217b441086dd106620de019841327ea4bfc9874821900a20842098221106620dc6808e0b269520de9fa883b19ea08ec67b4833990e104c21387c90f4e4c5c61a4821900a1c244108413044220cc048883b19fe50ac9f74833986a529462248218c96013c2f6866327aa0074006801f104203040a4907e904323d4107904514662082384c837186e201405a92ef0826262c9a542758912294205ac2210c96094c384930d0faa09d4754820f1066192c129930d07623c1c29f818b08b602d4a324837906e30da41fc107266120de209883f25de20dc9a5483fa5de024467e883b882600cc2b1930e906f382c6f1823b1bd920ce2f680a3029211b42cc863b20fe143c00e93570db612ca417ce0b1bbe08ec6f548198826148440c911c90570f2c2ac92dc902f104ca52480583a6342a3fdc031046e50623f8c23707691fbe16784708fc704ac569882c8faf3ebc42a47d584ee0eac15547a196d609e23c6c10705691dde99693588eeb4cac03f86fb15cd1dce8178099004d0ad62b182b48ee3096499747598c6a3cd22cec19b022a12842ce861a8e7b128408a87e088cb11940784717806236a489a8e2e8ba7128c2e946b5824a20b234dc0ff18a1174e1588f592105173612e92968b9304e47a1459d8db21b54a1a90c08b0b03ec668450d82963f7a25ac5c3153d12ce15886b488cb20748804459823a42ca215c1392471103611b8dd286f74cac1bd4195895a06542258026879f19e42a2437b940212b4334857c86ef04b44d6923d13650dcea4f863e84bf18d412f86e285db305468c42e788960272139d4830965074e0218d0c80ff0b4479789608087103403f81d3008610aa0e9c40d0e79010e3ea8fc10056010c02d8197081a1f1c3e58eab1f223ad487a8fb700b20a140e980a106f645ec17382c922921dcc139407f80fe2f22109c3530a1901fe3ea81fb00fe10340fd87d50066536c68341fb9a2a084c0fd87d5219602420fdc1fb1a0e1f542e98033081a443c11d8d088427084c68a82ed00b6085c01c8421079e16fc9a4801900b6085c01c90930fa90bb6325859c850f0eec51a421384260bb41438d2485db0dcc10987d500b610341768e190ae6420c119934a85db1f542e9837705da4b821bbc7d500b615cc2e6908286e71f54019805b0426169c0cb840d06e63aac3d88eb52326075c22c43738faa3dcc3d287c71ef6303c25a8d0e850f169c14342ed8476388a109c1fb1a2a084c70a82878faa00cc02d81970fad084e68387d50b921b64363804900b610343f7934b235e43cc1bb87c90f9e0a1c2ac85810b521f0c0698719203e14449fd41fba8421f520ced4451761066e12c8c2682b7003c8ef41418be2084a069c5ef27510296353903a812b111c237405b8faa33cc02d840d0f4200c40528cdf0092432c86387171f961f243e387d10e6a3aac3d880791d6a43d492c919323ae0dec0ad815d0b0a119413983730ee207ec34d82ed012a066a052c159081a1e8401887ef221e1f243e787c70e6a1c8c75587b100f2012486591af270643d48c9842506f602942c282730ee21dd43c6875903f61a6c0a085b501a606722c7c58f198d016e02d87d48e4f14fc532405b8122016a384c253230d)) (q (ReplayFast.packedGroup 6 0xdca201c3731a7a263c91b87c886b31b6c338403f807e02d45e980b503a2034412e8103032a00fc973802906b22f5a01fc0d10206074412e803f032b17b403985d3081500fe01f83151a9900fe01681d10206034405a803f032a07f49244195805a348c8d99248807f00b42f680730816128c24882b104ba192c22c94cd0db619c42cc863d09fe46ac005803f27b603cc2018ee31f220652201cced0a5a12fa1b9d44d19bd040e40281d101a201cc76f82ed020651341b9840f0ed10dce743937d1b8d040e0e880731dbe0bb4295933b1a250346068810303a602d45e7410381a2074c71281d10206100c2f680730816124433d802d01a2074c70d92cb06e635fa201c5ed00e6102c158864b04aa100a081c0d103a638940e981028a0344946c641039c4e031608180c481a302d4068938118010bb62f686470b26526a139c81d25620c4a0f1c105178903460e880730c86034476f8491016a078c323822b05da09ca0f1c64301a207440398edf092202d42f681e304560fdc57f82ed974207f43c082ed06e703fc28041e39542164c35581e306e51aae2c994e907c61af493044038c3a3cdc9ab40d18e2e191c0e880731dbe190c05a84a701a200b420187e52491100e016874f0ac6100c355474f8a56406a38bc1d10c8617b40398edf095212ac25380d1016a1d3c2ac8f590eba1a2c30f82330e2d1d760e880731dbe1d3c321908f0a9e01cc76f84a70bda12a41b9875b85aa11c42ef474f83a2190c2f680731dbe129c06880b5227a08cca4e802d0e2e158c9658d228807100c6a947178ece07f43b3948317421aae0628e5c8c87074403985ed0c96095476f93570c6a3cdc30e458f872245422c6d08f1dbd13464f589ed063a27ba0e8c1d11a1910ae8a8910084e70fdc4ee41d183a6074467c81d1186a10ac139859329d2191c2f6858c84e7074405a8bc7085607441398d0108a620dc2c7823b1b9909ce32585ed08a608cca6690870db215642be81510a9e1e9431f8eab04d2209a0e8c1d104e613422c6c96110c2190a139c1d1016a09cca2a823717f514662078e0b27d909ce018842b03a202d482194272831084641d809083a307440e986ab18790746355842b0bda09cc2d38aa10c8e164ca7489610c8600543c383e31e460844134802d03a617b4312837310ba20c442181d103b2163441a87fd03f248bc49542118b2653a432385ed12c2190c00a801f154209a41088c85081e010428c427384e61aac0168c4503fa46943e58f9116a909ce355842b016a1c5c1158273106a1d3a38bc64b190e07f42098041005a2d543948eab011e09a438b8c428e9f198c62146ab88561aac3a7842b0d561d6c323802d0bda3bb47058fc10e6e1ea4415475b885602d40168751212a354a3a8c66307ee212a3a7c40f005a17b49f782331c164dc461347178e9e198c00a849b0bda440431f86f10b321c5c36c869107ee135427c83dc8e9f198c00f80150bda186c36c86d529461c5e33884690aaf0fdc1ee42118c962a842c9827729d2028c1f186f1042228cc2348f590bb2155c7dc46ab862a0242215c42b19e5163e93c8d1888a700aca0c442b816a10ac6008c370856114c18a80412032024472b8aa104d2163a215c42b186d163e4139075239d141628283e28a3346ec7558b1089a302d45d8440388062e0a229c1d31c4a074c61e842b80624bb21acd0770f5206563e58fcc820704ec28a9120818b00b40208515234644843e487cb027a04fc3d38f91233a0f2c5aa845303f207bc0cc9118816b065405a8037020651e46958845100a2c1c6bc80f7100a06540818b07108a02d40398d791dbe124401b947900e6198c8c78d2b1c6204c420e86ad0a3e467c70740b5908a20140818b07032a088405a835901e6031482186dd09a210ac3318d07148a113c968886509be03d411b8d930ac626c226fc699195d10ae58380c52086053c21544d19ada03d4637442b960e088421580f51b0242ac6c9442b960e08846578c51195a323c2b1813103ee275441889c91dbe15ec4ec851f13a627342628065139e12244c94359908a20140818195044210ac67d8663187e13448218d07105a08dc41c83590746211a268cc53056a38ca215c845100a040c5838195085635b463794bd1bf510ae4028103160e21140ca82210856158c85d8c3e885732bc6c994bd1d010b86098813919a9040e08181951a85040e0818037108a065405a842b05c213440018d6c85c303cc8a682e089a300d440285ed020601cc8f9849121fa2112215c103231e21140ca82b70cf634ac082842b1bc237ec09c85191fca1d743ed9058885721140ca8103056e34ac08288050bda01cc8f9849121fd040e0ca8805044202d40818df9195639fc98b87af1fa61c5a081c845032a2014110810321b632ba081c845032a040c2158feb18dd040e0ca81028857158c85d8195187d040e0818c3e87f31e346954195900a0fe40398037231e088405a8413032a2c1ca3c8663029e10ac2c78b0509a2137c35546ad8eba1d6c3a88eab23351aae0398663160e08846cc803728f234bc29891f5233d137e3318523073e0eec26f44d1960e361472e84d11a31163e21580b5100a065458383f900e6198c0a7803728f2104c8c794a5073e0eec29a84df09df04c409c8d7089bf151c574442b816a201421582211b5d) (ReplayFast.packedGroup 6 0xbb643b8f0906ea196c176487b81d603b4159815a90ef025c26885ed10ee04ac89f8875031621e6317853e90eb17b413b814722a221d243bc09709a217b40c68185227e3abc43ac1e51eca1902433cad31381134657a812d1381037606e91f286630cc4268469b80ea17b443381b480fb01d43ac803f0bda064c0e3815b04665034078867b0d06526c2ab83d516f63ebc03e869a90e734ac69785911c39196e32d8c4480fb11946228fc500f921c6006801f039121be22d812b007e12fc4359337212e03c440e85971f5e1da2435c0750bda004c433c0df23e512fe03a81930bda1a5c25f48638162009a42fcad1159e1bfc56648518a5614849fa8cb28af321445ab8b37065e2d22149cd2b1a3234bc149840f0af1217640e92b10621216e6958d2f05d3103c174485789ca2e5a429c4e515b1214656a8ac706522afa426cb0915762b0c1918abc90933c347af4845944e29f41918a36878b28ec1e29463146d20de0c394bb031920ce0c2878d0566129433844e994fe27642748a5c9057279c4f489e4900b1bfc4e347fd9386271438689b68f33013c3cc47e59f26052c0a484a505ae19c423485de8fc32b7456d86ff15bd1e663198efb07c51e3623484a307c618cc28747879a5614bc3b444a5894a3c72068c42d0f921cd403e8c9f01a22ee2031c63300c60f8a282c6330a091e165258a490dfe29323c0c9c513a226fa3b4cb6726122e6c3818b628ecf1a5c847475da77228ea271c4e31a551d3e379874f06522d7454b847d16bd1d3e5478b3d08fa2cfa379cb4d152611f45a746ab9cae4d0464a469b9a561cb464f433186620c948ec433194260cc450f468f8d1e2d2c5ac468f8d1e0cd41948b508d1f2ce41918b4086eb0dd44f145b183ca163613c86408a0334bc290946089c734bc2908a4088cb16c46574459942a138c191833514250e460d9861c81c7038c695438da58e19021b9c2d707ee014a05ac27d016a08ba17ed3bd070a440213bc391071a190205acea305f9026e5848ac1157a1c345614097812e00fc1b9864b016a04ac22c809a816b02d46959003007e1aac1b940e39b221a6c655409786e602d4695864b007e093c0c980e304ee0eac8808391103a2ad409580970a0215dca0640e3807e0dcc05a819308ca15dc0718535825610ae03a858c81c700fc1278d2b0c96038c3a78fdb0d1e2ad47aa89252201038e127864b01c63f6c3478ab526ca3d540a4842a81c7093c32585ed25464d5c07185d30de62b4a071c81d0622038c0f2853526421b9a3a7c24f0c964d5c3ae874f15a51a3e127868e8ebb093c32593570ba60c443a7c09701d5119601f83731052093c05a8d2b0c96188c04d9169038e3f6c0959365156a3d54880846522a10dce09683728a8332ac28b8cac86e70dcc01f824f0c96150422c86228e2f423c075437395ea02d41b98d2a8de7025c07746ab90520bb2347c3491e6e18d4321c01f0389174ea588ab715622aca2a0c68f12d248047a4446588da155a05ac0b515a604ac32589c088072e645ca870716c1067e01f824f03a102d633d80b48137192c28085410135040e0818b0f033e2d0c1928b52816b00fc05a840308ca1506127864b05960c7c7a481b90c45119632584590137093c311913d1e96026c1574403816a192c01f8193012e14042bb908f08ca00fc05a8501012e01d42018535842a43342ea440380ea00fc0c9864b016a14042bb908f0d12025c2018829049e14d4157818107ee3ebc2a045c78a4214ac85d8cb28a832d1458c833f16f114d669782af030214841fb8b768a03025c325824f0c4644f40e3809b08cb09dc0a2846481374d947ed8378812f192c127800f0042025c04d81c5039a48cc10a936514661bca201c0b5007e17b4325824f0326100c2bb908f0fc248fc077881d061e079416b9365264102d6325803f025a02d422c824f0c46100c7a48215212d11661278577037225a415744038b8e188a05ac12d15ea02d41b9c03f049e26bc0e889b3067e0c944e28fdb13690c7e325827708b1040e1ca831f161d02d603a803f049e192c697810306e6100c02782170a023a7c29a84c105e6425c05a4535825a2bd422d854115ae2b6c2448a868a0300fc10b80750bda093c0c981c70aee12fe84791f288b344041c282a688072ee45f58f9518210dce02a8af5025a0bb61fb89b883a3192c13b9101070a0aaa081c5230a2a36f205ac64f1e92188a01fcd0d03a6040c6e880b50206074c5e7803f03a20bb408181d308060dcc03986630826389c22c81f5005a470c09d8d7688b3434c6bf4403807e100c0e8443b81124612201c5ed00e6128420543738bda191c2e680730cc644c46df8cdf0a6a14042e4912085db074c0818cf903a6040c20994a51a79040e0e88073007e198c76f82ed016a100c5f881d1007e0dcc201810319e9100e05a81d1007e100c039866317ae52942078c028807074401f8ccd08760744039803f06e6198c201443b83a201cc2f6803f240600b4331845903ea35f421d8e4088b30dcc691440383fa00b42b18767261e103c69782351c250dce0398edf0cc617b43258255299a404c2cc949a86271b6c31041958d860c4a081d48307dd0346017944e807f034405a803f178d034601f924b1ba900fe05a81d3007e2f3c01f81d101a20974081819503a6100c738933b0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x12e476f41db8c9e0b9c76f41b595a622720d0c15301ba1e1a0abc0dd0789040e01f805f0aee025c0c980db0c2a184c215812b15a6040ca348f0d12d221fc76f83170ba6346447389c5138618dc402410380be036c309803f0aee040c74f82c309820b3c165887f034206340c28edf09ee055a081cad300be036c3098615012e21fc76f8317020634644db89af05161ff42bd89ac835f20e46838835050a20f20a6c14d0655068662587fc825b11ac05c40db81b600fc02f8577032614d2078c84310820ca443440e5946a1df453c40e181c20cf450e834313d503864d989af067e271206dc03f00be15dc0c9842b10cd02d690482f7016903462728857172a029e37f8b98811703c41bc8145270d018e0328e950341017e02f804f007e00e404b806310fe022c74f80d11e920b0c3348695014e0384096812b01ca06ac01386a30cee036c0d783c502fa3ddc2cb91c6835f18cc37a93be81cb00fc02f8039012e018c045887f014e0384096804f01a23d2474f806702fa05cc0bf886e81c3013c06882c30cd23d2474f887f007203840d5802701ca027405882d307c60edc073c633078903960d5804f01a23d2499b8e9f10fe19dc07283c505660e0c07640e58f3215b2070c04f01a23d2499b820b1d3e00e4033909701c22b4c44387fc81c31b9c7c080ea814f00fc02780d1007217b40d981af00263b7c03386810212029c072886b0c5e208c064408b90fe018c02f803f012e17b404581c71e0e039c079812b14861b1c76f862f01c214fc7d7887313ee288c1928a1881cf00fc01c81cd0042071c10d887f0bda290c31a80dd20da039ca4083b727d219141c180e915a626e41ea89bc81cf06d433d80e6836b14fc7d79460811721fc031805f009e00fc0c986171dbe022c096812b267e423c22d86a70d2d022e02f806310fe037476f8617009e00fc0c9808b036a112c78383c529fe0b4c22d87670139037602786330bae0f8a045c0630c2e00fc02f8039009e064c03381cb003e116c7808edf097e1a5c569831710f20d4c29f832680c7017c027803f0072018c74f80d11e92188c0d9808b00ce04b40be807c81a300e410d82f300cd022e74f81b305d9018e2f6861d007e017c027809700c6086c068808b0d3604aa068c2fd29fd022e433803f0352086c0f58039032617b403a86a3270e0c3c13b80ed22da423c30d868302ee208c57a83cf06ee26dc4da831d10a5018e119803f00be00e4027809700ce072c0c88f0109a23aa41ba80c30cb60bf44e0817705b21bd47d7912710b5017e068809710fe022c31a8f351dbe185c363805f1e1a17b403180f302560384317833110e5018e045809700be482443f80d11dbe185c01f86351e6a45a40318f071e1a0374073cad3136e270c38389c681bb025c02f8f0d01a2022c30b887f0c6a3cd49048edf007e45a403186e30cd23c1c2f6862f01ba039c0c28f0f1d2a177a073caf50a8a2b2a06ec0e7066234ac29f85008117017c2f68097241202d416680d101ba04b4095887501163c0a0bbc1751469022e13c910122a21acc27a84f9285e0fdc045417594ee1c1c53d40dd90ce017c2f68097241202d4166887f0c5e0e942c640d181a204ac04b805f1e0e4824786887f0bda18bc06e40d1812e017c7838f0d10fe0f1440e80d115a61ff2068cf0724123c34068916d01bb0e941e240d1807e17b431092091e1a3b7c072850303b60bfc1e2407d94f229dc3868a3480bf025c43f803f00fa21dc06e8f010eb2034402f817712664004169838506fe005c43c815b01d1034601f80dd1e02025c03e887702ea04ac0b980d1266e425c078881d078903460ba812b00ea01f476f80e10bda18bc04b803f0466037443b817f01e6034442283230e221c2c51c4323944628c41918a6882eb037401f809700fa21dc0ba9337038e425c74f87fd15a603ac0778179103a1d720bac0dd02ea2b4c78087fc82eb01f401f809710ee17b4317882300fa01d476f8097007e037443b814501ce0394281817505e643340094175807e025c03e887701ba05e4780888281bb01f401f80dd02ea185c895417581ba0e5401f809700fa21dc2f687e301e604ac0ba8f7700ea2204119887b1dbe18bc74f80e101a2511c42884650a821c248048c1d0a2e306a068c4e501a1220699b81c7212e0acc078487b812e00fc06e87e3025601d47bb85ed1dbe18bc07084a91e322204435929900a2471a3f1c0dd007e025c03e8877110a061c43d87e31dbe2c2c7848878910f3a7c17783b7070a21e243dc87b094e14fa442c03f012e01f443b838302f60edc17782fb038e47a479d8edf01ce018c441c879028e220643e8faf288d21f62728060864f26fc4da89b3064e139243ccad314bd037601f809700fa21dc43e80dd031604ac2f6887881a334ac0688d1881bb04ac03a85ed01b921fe03a87e290fb00fc04b807d10ee06340c2887d15a6051c29f487d905a3b7c27b853e90ef0eec57a812d136e26b4416839f10ee1d644e2833513663a7c38689c28eb3185c3ac81c690ef34645f582011b8101f604b84d100fa21dc02f817703060be417e900090ef01f42f6887701e604ac03a913f0d8e456c3178edf01c2449c439430f84e61afc18781e505ad21de03e8f0105db0dd432d89c080fb134401f887705da03cc0958175227e3d2c8f493e900f9) (q (ReplayFast.packedGroup 6 0x2d40368efd0a9202ac10b821b06a60ef41c283830662142a055c2590bda0cc48f9801f00e607142fe831d06aa079a036c0b5007e01442bb85ed0a8a02ac7ba827d00da085c10d83bd070a0d5c80a406d807e02d42bb80ab1eea014401c85ed02a60b4c165838507021914027845b019201b41ea81d082a700fc02f825900a215dc0558f75016a15140a98f27077a4a1417c801f1dbe06c4919844708862a7a0d8c66d154a471a0a9c03f00be01447d78577015602d42a281930856192c8c791c506ba17f456c40ab807e017c12c80b50a8a01440278039015606e40d6857b02a606c416c801d044e211c388886483631b5c185836482a700fc10b81ad0bda054c36b861322a20e3416c4153807e09642bd81ad03720d94489892f069502ae01f805f016a15140c980510aee00e421585ed1dfa0cac05582d302a61b5c309923312c2249c76f8401088606c20a9c03f00be096402880b5032615dc2158efd01560b4c1958545009e454c0a9834303b60d921a1c03f00be096476f805122a603741698efd007202d40c985ed070e0c2c32292330802110c0e8c5450363032454f40ab807e064c2bb842b0656096402785ed01561b5c30991512466079432082d701320c6483582af258e193c99440ab807e064c2bb803908560cac12c8545009e454c0e881530362076c05b845b01562a7a195c03904b20b2c15c81d10dae0c641b18085024d02d601f80510aee017c12c832b0d4202d41b983a9068617b41178331270e47cc0a4801d20fd0d0e1d4834286e700fc2f6833123e6007422d90d724661b5c378892e86a700fc18ec2590bda0cc48f989270c26054a05ac03f00be15dc028832b0d4202d429f803f105200e402783a9063a0d4c0d68faf06e6037400e822686e700fc7d783a910520c741abc61300c10d4e1d4803f068700e40278259045e019a18ec2590bda0c7430f40b58a7e0d0c05a434b9dbe1b0c16c43438c2600fc02f825900a23ebc2bb832b0d42054c06e876883a309640e28365003e0c643618ede816b00fc02f825900a215dc19586a10bda187c36b80b5035a249c16c40b580be17b401f82590c3e1b5c0288faf0aee0cac350882925061564493840305b2244c0d8836301e602d40e8432b9dfa0c0e10d82b9075e030c18142ed88da026457d428b88da47f2117c0c1002e48ac75440a7972a029c5cb40b596c22c7c1458b0080a300fc02f8259032617b402882ed016a0cac17f86210db61b5c1178327068508be33884690946177c8f9822f10e10d0e2f6803f04b2188436b86db0c3a064c15c867122d2128c3c691f309fa3d7a19fc34b09490cf631186db1f650cae028803f07ee212c1988ede862709dc37a850e816b014401f805f04b2064c2f680b50c3a188436d86d70ce20bce23484a30a1247cc28380150a0902d601f805f05da014417980b506560c4c1de838306623f7a189c03f00be014417682f3016a0c4c195c67b04b217b41d782f71efa0cc428591f30c6e06ba05ac57704b2064c2f680b50c3e12cc1ab83490c850bce028803f00be09641794313807e0cc4286831285e700fc0c985ed05e6184c195833189461e52195c15323e50bce2bb85ed05e612ca193c2f70ee10c4e86683130a121414283431388da0dca17fc8111e0e071a176c05100be00fc0c985ed0d524214919857708d212cc00a855680a314fc1768051007e017c12c85ed05fe188436b83571e220c4c0e342ff807e017c176805104b2064c2f6857705fe1b5c1a4861306ae3c4405a81c50c7a19c400c801f0802155a189c2f703b10c3e2fe89be85ff00fc02885771eea1f5c76f8f191f5e0182176c051007e017c0c9864b210a47141d8857706ba10ac85a85fd1381014629f805083a342ec61c405180a200fc02f8259032617b403a8edf095212ac8479233062501460e8803f00be09642f682ff0c421b6c36b82ed061e3b7c256844707ee0142191d007277251843888a7e80a30f748b480511ffa0ae49048fac861f003400f891f039248248a842ff83a200fc02f85ed05fe184c1798edf2936184c01f82590bda0c3c47482cb063b45442d8430f82ee454431d920903420b0c53242ff87ee292c520870f14550bce957892682a7003400f8af302a5074629f803f010a017c17981d10c9600fc84291c501e60bfc7d7840285ff09648a889131ec60c7a0e8c03f0bda192c842805f0d5248cc17989271dbe112c12c949b238a0bfc6a281d10a2e350a0e8c64b03a2100a17fc5590b8e192c493840322a20c7c2ea83d716ed0bce01f90850aee1a7a0e8c1d122a10bb640886a5038d09f63cf8d0c83b3482413e822f1d46076432242c38586145c2958e5285cf2f2c017901b1a390b0e72a85211ca106864f189fb050a283206dc0db14c9055e53b8a7b0dfe29e2081cb99172e1c0c5b040e787620d941c586bf012d036e53d870114f1025e1d8877680bf00fc042803f0326025c02f8577020600e402782e701b6184c215812b15a6068499f80e7076e0e1452f40e7807e15dc02781a1267e0b0c0c9842b0256184c30a85ed02ae039c41b81850fca14fa0d0c03f032615dc215812b0c2618541dd81a10982055c073c06501ce49320abc03f0072071400f815683430eec027803900ce06e42a480e103410b9e551804f0af6019a0f3c45b03cd0b660278039004e) (ReplayFast.packedGroup 6 0x18601f80230032004c027849f093a48cc784805f0bda066c99f83b705a611c41c18f1909c201842978e308027006404d803f0026007c0318039015e184c30b81cd03920bc47a440af90c2004a04dc01300c600fc2f6809b0c4208cc05781b3007e4abc039892f103a02c607880a8815f00fc011801900c6004c203809b003e013c01c81cb00ce456484084da8137004c01f85770d3e3d02036d33f00724292009c03f0032008c2f68193202647cc24f849d2466186c06e901f00c6017c583849f009e12749198621062e08cc969806d0152026c34a80131752042405880af016a144454f40b58ed2132405a839d10be04b42c284df18a232b409d8aea825b10b43e48735237a1bcc1978c450d322dba05acd1d0e5a30e204dc697099a131404d868f0a5e161428e8cac80db127c24e92330c420c5c11992d3093a1a9c16784711e024b44408806d01520e743a740a99a5634bc27282e880db127435382cf08e23c0496888111a321d3c036868f09922134103832106762cea036c51d0a5e394a031c03f0046064c2f6825903361b7494b857715c2407c7a08ede80bf006401f8023032617b43258829238a017c0cf901322a2151c6e5891e8033008c3a8801880a3198c29c8855108e1c3c4344019807e008c00c805100be17b41dd8259252e01b42f6805f0776066c2bb8259252e064c80f80631dbe29bc0d7406d9e4e482417b8ea32a15017e2f6864b049e410c84290150aee0ee410a806280a3017c00c8023160e00fc0c985ed00a201b480990411062211c1cf8f4480db00fc0118b0700a2017c00c81930bda01b496980a9203e0c5c2a383f709c6116434a93e481532c1c76f9041108e20c41cf8cc518c6313c07d86b480db00fc58381930aee407c76f9041106221a4423839f189e0cd419c8841037e20e2028c023007e064c2f6819b0aee014202fc023007e064c2f69085238a067c2bb86d520261bec34f8f5e803302a401f805f00da008c2f6908500321b5430b80ad9e2202ae80a85b08033008c02f80a9007e42142f6819b1e1a02b433483f701560edc169847107ba002c00a801923d21a0434a8a3d147e11f44cd40ad80be17b4011861b007e42140cd80a91e1a01b40c9901f12d23cec76f40a980be01b401180ad0db202a2056c0b505961a9c1fb80ac816b00fc02f806d00462c1c2f69085032602d40d98f07025a101c80f900d20261a5c0ec84c528fd04b676f8865108e1c34434861722a205da05ac03f00be01b401180a90db20fdc05586a7015b28ac525870d149102ae33482cf057611c48f483dc815300fc0118193203e1a7c76f8865108e1c34430861710d101b601f80230bda066c84281930c420bfc809800d003e072490491511091018e0c982ef203e3b7c006864280bf00fc2bb8023032601462f683f71096407c8f94023807e064c2f6805f04b2014401c804f00da008c031854901520c9c0558217077a0e141c190150356165c3c68358815709642f681c7212e3d2c1a2845b266e129486b921c815300fc2a4819301521bd40d580ab0ce211a493940ab84b20af436d83650712165a054c03f0a9202a410d82590416064c16b846d014602ac36d86d70ce2128c17640aba66e40b431140a9807e00e412c804f03261dc40e382bd00ce03247c0846d04260a2a031c023007e017c0368051063617b4312854504fa018c19380a9042e0a6479383bd02aa0dbc1bf83851446191453586b1060a1e5c41286ef09c20f5452040a9864e09642f681c7212e20447a5834506aa4b4c99b862301de192c7c185fd0fc1018e011827d0a8a014403180a905a602ac53380ad00ca120c2388441016902b6011827d08f502a6031803f00be01b4011827d0a8a014412c820b009e064c2fb86250152085c9c380ad07ba0f8c03281b10db61b5c3388099025a2bec254814e815b013c01c8197015a01a41ea827914c6299c5308a0b03ae16a433987d28153018c01f805f00da008c13e854500a200e412c820b009e064c3b881c7212e0b5c15e816300ce02a405683e303620d7c38b830e80c700fc02f825900da0bfa011c03f00a200e402f825900da082c02781930bda20a4011845b05fe0c0c031814b1d520b5c0a9814920fe008404c81cd067a3d2c1aa883282971bd40a581ab0ce211a48f641ab8bda1b5c18584a482a700e412c820b032617b475482d7029241fc0108099039a19c40c286d7067d008e011803f00a201b402f825907523c2401f820b1d52116c7d7853f016b299c13a899e804714fc0114063857a1b6c34b4023807e064c02f805100da02d40318faf0045018e12c80750226018c15e81ab211e19dc184814501d9018e089803904b207341b6836300421b6c184871702864e1a011c153016a00fc02f806d00a20964011806300ca062c0c6835f0371018e0d5804f007217b492683dd0162009c1c88633123d008e05a803f00a200e4027805f04b201b40c981cd003e008c032924d07ba10040314023807e0144036805f04b2054c414815904160c6c3d0818b031a06e41a88a3113ee28645308a0b05c611d401141b98c461e643b441b18c4618cc3b441539e0e02d601f80510072013c02f825900da082c05583a9288102ae01f805100da017c01c853f04b2072400f81c7102217b430e80dd064501b6028803f0072017c0c985770856))) (q (q (ReplayFast.packedGroup 6 0x1b8c00c86b900cb03c468c40638026005c7a6803f1e9a056c0bb4061822603b2028c01700260144a2880611e96093c2b986dd043215d40314061802e0144a288f4b00a2093c2b98013002e3d3405c801c80a3093c032806100a24fda030c01700ca093c1a4806127ed019600b824f00263d34010817680c70a9c733930a80bf1b7436a873d1e25014610b805f00a101861d583b300c900fe29f80d5033500867ab937711d100767d7853f0805005e00980170ae6007430d86bb080a03940318a7914f61bfc78d8a76803300644f1401d9f5e1c9a00cca350512283200bc019003a008403194f90026005c9db803e8043101424f849d2466186a00bc0610032008400993b7003a3c2403680971e16013c01c933f076e0b4c053806702fa060c00b84dd26a62eaa053c1b70352186c62b8551277d025e1fb878480db3c2c009862326ae187c2b78eff0be2018c1fa83e3009e4fda031c4d50302136a010c02107da291a010c24f0032188c2b783ab07664a8c009802107ee017e1d5804f045e40da010d0cd016e067a00cc07d0026039c0108efd0031008600980e7035e02d200ec0850026017c9db802100c201b400e806281173fec99f401d85f620447ba83b70aee0dfc3118233003a289453c8329143501b6009805f276e093c31185771eea018a032c2170361018e29f819a80bf02140108061012e01f411980651022004c03190eb0033017c1f8801880cb2044119860f0aee1a84165819500c7116400ecd2b00860072010c08500c2004c03193b71e12036c0278021049e4cfc7d7853f076e0344169837f00ca06cca2340658072019c00b94468043036c01c804f002601840318f090c464d5ca39933f0a7e008410b85bb00ca0edc1f1837f1302022c09540218c4615dc2b7803900264edc030806d00ce00840be909f0e2e029a06dc01300c2018c78480e1049e3c3406d80e306e9036e9db80db0cb6297a071c0e1049e018c0308f0d1e16004c78493b71dfe20ac06d8a5f18ca196a053c78101c6226c29080a681c3188c2b7806300c2004c0708f0d25460eac05b40e18026018403193b703763c2c13f81a11a32036c0a682b301c106ee311856f0026018c1d983ab219a0fdc0cfc3df22e20aa2031c19f002606bc7d78062837301d40954195832a0c4403a840a835f3bf478388110072013c0e583bf0d3e1a9c1f186690fdd067e0cf807c835709bc506419f802602d4073c6fd0dee0b2c33286a0816b0fdc00c40978c4615dc34f807c80c714fca6e4061812e09643118577002602d494b812125f6362c20490a725a20fb45b483a901ce018c03040b5835e0ea412c9453012e039c0cf93870072188c0d686a30aee3dd400993b70bee036c52f80b503f6343206dc18101b5067e0d783af012e039c1d4902f00724d22073c3f1148d025e12c86230aee4d5c0098097252e048497d8d8b0812429c2f884d9088a4b445b483af075205eca1790cd0632193c1b5409784b2188c2bb856f0026067c20490a7012e09ec0d783af0752433407381ab007206c61179056835f004c0cf86bb04b2188c2bb869f16d1039e74c922d0ba9025e0cf85f104b2188c2bb90a7081215bc00983b101ce02dc04b85ff03860ae48b88281219a0f8c224904a83570964311855903420b0c173419f84b2187a073c3b10c460b2c350819f054e4aac0738b68833f0b2c16983b11e562da205bc1ad042a3a649b281bb016e53ea05ac0b51a71066e5328a770e0a29ea0c9c6c110b9058e08886c882b73bf417f4155a7fa004a02dc19700b5034e2b780d282a7106c1f0414b8ad62b92096c5f703b90426009909a81e33a7c89340dd95a604ac4e040b9a1323b2410e81c6816b523461e406587760bdc03288368163199c33586e2815f00e440888e923d20c0403340a3a3d24cfa04dc39d1c3501ae62a844c80c700e410d81ad0ee64e1a030c03900d63274817405f90220fb47838f0121a1008e0ad802280a300e42b4401383a6004c685403f87da1e12011c0e915a500766958c9b27de34ba00cca4b149a1c0c5154013807e004c00c859329d21acc32385ed12c215cc0c9801d0146073c2ec90990d0647a490d8670803b191c2f6859308f1006600986470bda00fc2b9861a8027008c0098663007e014495786dd160e1b5436c801d0936064c2f6867108d2435c26782f30a1200649528926803317b40098019009e008c02886d50db200fc0c9867108d2126c331801d21ae133c17983130a12177c01c8ea92986019a028c0230026198c01f91c500a221a403192af108e1c344324051804600fc0098019009e4cfc9ea9323007e47141db80508027017c00c804f007e00e401181930bda004c03086d90dba404c1dd801f267e0edc17e86130c2e25a40e640618026017c0308063803200fc01181930bda0eec12c819b252e15dc570901f1dbe007c942886910ca3e0c37f886c80c300fc00c8039009e008c7eb801300be17b40308edf003a018c799933f1e120edc16983850706026c4998f7700ce15fc0578233036602c2057c209115234bc27486ff10d1026e027933f076e0e147848f3309b2135443e931501e1018e01c8259033604841d484db09b208bc0bd80670ed602e49c340618026017c00c804f007e00e401181930bda127c24e901f2466066c3108f0900c224cc26291b900cd) (ReplayFast.packedGroup 6 0xe7404592b307822db2045cb33276e2c92036d4eb1de613aa01fc023004200c401f80511901019611d806480a309bc20d86eb1f6a08dc8588ef7013e1cec39981f303da1dec4068eab051e43e431690f1072e15342c5813d211100fe00b8dd2806300740118e0e80430084011c01d0026005c0118031007e3f5c0288e132896300a028ce611c1230ac01a92ca807f0144009801d002e00c401f826f04f62832028c013003a005c018803f082237949c78e54807f38249c08e8a8063008c00b803100a200fca268fd7023e103c290826f00da10a43e787c70ef63aac87890ad025e022c1ce8589051e2f74119843a81173f5c5fe406da26e4152028c0310046005c01f86eb081e1484137944d08521f3c3e387c31d56415476a90ad000201442c4933918224fac6c4405180a24a1c6b793eb17e901465f993eb1ad500fe00e8017004600c46e6840f0a4210a43e387930bce00fc5fd93eb1ae500fe20784290f921e9c3e58035008244848ce930f249204fc09e81f903de066438f843f222d00c60118017003a00c40098fd7007e103c2908ddd08521f2c7c88b83181100fe6f48051181900c600b8013081e341401a85f4804700c4642801d002e008c0188013007e384c208801304de375c11b90b11f2e1cec3bd84eb051e139438786dd04f62cc2032cd63237900fe7308e090ff632fa018c023002e0074009803f00ca00c4290840f1f2e12bc0ac826f0086205c2c484290f9e1f1c4068eab0f2643e481c90551daa42b42a68bb5008e162c3fc8753021601b464f8c9b07d2054a036c12104f62ae2018c01d1872019400e8023081e148401883b5266208cc70580f3158a113c7d040658026007400b8023007e33d461a840f0a4210a43e38eab0f9e20343e4873504de3b5440f9039000208cc2f193710c3900fe6ee8521007e322c031c0310fe100fe64c85190dba04847d08eed089e4bea011c017003a008c6eb8e13190a1bb471c402380c600d429080230fe24ce4641402380c600d400e8017007e1bac290801318f6103c99883b501e608cc7058d5f0045018e00e8017007e103c290806308521f1c7558ed50002319c290840f076a4b6c4c54063881e378c96d8c68807f004c01f80350026018c9768cb880c700d429087f125da396a028c52100821b14693403f98f24bbc702401d9a1a0074688801304aa362c85981112262148401f85210bee04d4890813b19b5007661b801d1a1900860098d4a803b296c009801d002e018c0108dd700a23904019932480a320ec74840218a4200cc010805126a20ed2031c013002e0074031802100ca34bc6eb824127c230ac18a8e9080cb103c00980650dd60fdc5bf4065a6a24d2a031c6bb0dee3d34a3b40518dd60142010c6dd268e048412983b126b21aec84c8b68803b019464080650042005c0318e7d1bf600749a68d2b1f5e1b4408384550e710076032801700c637ec73e8e81003a0fe2031c065003a34ac0318e2e80a3014453d40638066018a032c021002e004c032943900a201b463980350fbd01b698f8c79270232e2032c021002e004c00e805100ca34bc0368411006638e4295883e80db4bbc7454065a63e01947358e0504824fba032c033267101469db86f71e9a4acc828866500fa1a94156401d80424d3400e402180a2320452d802080bf1fb42f340518042169c00b801300a200d4048805f25da2ef202fcc85018a320a028c051082202445d98c7318e200bc99a8f9d282e4c3a028c09118f100fe37580238a7e2e62010c017003a008c1ca80210026014401f8d01085a1f243e787cb0e6a1e9c3e18f9100be31ac5d98c7918e631c40178b5525f21bac36885af0e25017e8de917502a208cc2ac86230d8e1c5402f81071c021bac702405f9a5e1bac6f84023803a005c01180219a56017c0108bfe80c7041c368860c80bf11946808241195d008e009802300ca01f201fc035007e50e421487c90f4e41dc02f8bc0807f00d490880908047004c073801700a24adc01140218f12374a00ec03f00420ec40098f4d0039017e68080911976031465a40218762094c01f80130041014661085210a5638043c48e86807f004c01f93b71e12055a01fc07d0026039c7d780238a7e040a00bc08500a2005c011803f00c6004c7a6806d1e964fa425781590336134c0bd89c114ee286c5128a6d0786275c33982df28d5014600b80230db21b7401f806300a2004c13d8f4d0ae618642b7805f0cea167c0bb8f4b13f629ec5068a1b14e6289431483251c4501b600980171e9a00fc031817680cb3d340bb406380c6019410f8ec92132028a032cf57015d018e01c85730c3215ec4748811011500fe00b80230dba004c7a6803f0466018c7a593e9257e066c26983c30151018e01f93f7002e008c36e8051002609ec7a681771d3e018c00c821d1d91018e00b80510c2215cc01186dd1a322064087859d1e26449a01fd3f70ae6005c01186dd00263d340368f4b27d202e40cd84d3078634bc53d86eb1a69008e00b806304b208cc01f857300a2004c7a68065033605d40bb8511030205ec7a593e91382008c0f583c30525019613d8f4d0d061b8c35c86b7257e03741bc8393039e00640324063807e018c00b406d817205da031c57300263d3429f80b9033500fe0288013002e018c12c827b1e9a00fc0bb86831eae)) (q (ReplayFast.packedGroup 6 0x51f40f780a7044e08241268cdf023e08ec0b1821b0f063b940528cc88413473466f41ef844e029c0f781fa840f00bc10341efa262462c3cd40a7844e082461b93e70826029c2108013008246dc13f94ad03de1284678842122961f242a393fa84ff50a46d6427d866e05d2053c09104fa434c21093e70026104c8db8a9d025e209c22982330f12169c1fb827f1a0a0fbca6581eb0ab2425c053427f88a608cc2d38421002600bc97c914b0f921f1c1f782230b5e3d3495b8b8109ce189c79f427d81224f9c2d3842100260fdc6ab84530466169c01792f922961f241f782230b5e4adc5244209844e30dc048802f0f12114c119827d23220f2c20980410b4e1084a1492450b5e36741fb820884fb104c24d853927f637ba10dc413224247c410d8a9c84eb004c71f425788b61dfa11dc413005e1ea43d387cb23aa40ca113d24b1a1d07ee01781fa843b104496a421b890e4e743a042159f3e320a109c46921d9082e09084d68413056c5244207a26633c20fdd13319bd07be2e492c881ff041407f8cc483c702fc67041d1930211c425480ea839f09a49cd413d9d5604f20d5c1e3179904f609c813d07f6469a0cdc22d1ea504f62498f3e81c3438c7c590f081bb12c406789d4812f1b4c2b390f7012e1eb41fe936e812f460487b401d9a0e343400e813d00f70314071406da35a452a00ec19b003a01167eb8c36803b007403d819b00da04f402280dd07d2377413793f50476373c9918dd70a42025c8d240dd8ff60072022c01d03363f5c02240a58276375a036c01d03363f5c009804596064fd200ec07b0336029400e8dd31c6e0a740d5806d264634aa00ec01d008a1972052c2211c6642ac6e9407b80f6066c7eb80e500f605340cd407b833601ec052804301ba4c8c6e8841300863e5c2908e2681bb066c03d80dd014b374c0528013264606ac71b40a5a06a38d203dc0e1081a34ac03d8e37014a0a74036407b80261034019807b0e76201c71a8dd30ace1fda09ec1a900390386021882f27e9037602180330bd63fe488740459fae03740708fd701ba46f42d380451a9103868de87370f5205448de87331d5602942b380e11cd9037606e813d1961066e68681ef0336073c009808504f607440f38a0507d207ea0e7c1ef033600dc00e81cf07d2501c2e0924c839f343c68681ef039e095c20984270f923e2468a8d09278e344a0e7cd0d0826073c0fd419b83de34340cd8013010a0744089419b9a1a044c0f7819b04ae3fe46868043084e1f243ed8f890f4e34fc69483332015066e6868043033634fa0fdcd4d102e33f20edce73241e1ccc755873b101a1dec0ed8e7283df343c0f78c3683f308fc09f807a83e73ab487841efa5de34320f6c7eb162e322202fc05f215906ae0288e3083531984009865e827f1cec0d48732827b037411b8dfc814b37cc1018dfe803b04f40528013003a04fc7eb849b0a72383c63d8e1927f649d209fc13d07a6116c52a413d814a004c00e813d027e3f5c13d849b0a7206ac29791d30f924fec645419f873a019209fc0a50026116c13d8a0d14aa11540f3413d814a004c13d81ab1a9504b63758b288227010c71240d19e0242647838efd23b502de0218c6c814b029469280a5025a3f5c05b82570dca095ca0f8d18816f34342098d0d014a14bc9ca40a5814a343409680b704ae34cc1ce8fd704ae1b946998a79146a034436880c51d1a3c2481d40d18dca34cc0218fe714f102de0528d0d025a3f5c20980b7022603449768455006a295468092d12075034609f8e02816f010c09e8e72814b04b405b8d0d1fae095c3728a7903da1264367804f018a39a499f80a4816f343406880b7033d07b602186e5093229e43678e64825b07b4692812d03da30e4686803901aa087ca0381b0825b34340f6812d18d214bc20991c0825b343409693f483db345461b93f31a1905d629786990f823f1a022c7331d561cec406877b008a05d20f3c26f1c7d077696d8e5681ab035469141db808a39d20ecc3dd24a6218a0ebc8930f49075622a83fe83a700cc2c141d1a3fe073e9c78cf2839b010c65441cb808635020e1c043276506fe8ca914a837741e492e40938f761d2404941b7805e433a0d9c043191906c60218d1a820f103c08341af8da616420d4c77b101a3aac02241358a4604d20d0ce7b215637da0cfc0430337455c6e84199a2ae34020cac03329b5055e20e849701ee055a0bdc21f26d505d66a382211a95055e356919e8037179400d414d9fae30fa0a2d191274904fe0218e73294a044c746413d80864e046fb4135868210b2089c3e9021f116ca128a3c8217115483d8eba820f4884a5640a981524152081c0a91b4103c61f48c5d249a078433f40ef888e112407740e781ce5362076c39b02dd039e40a84e721e103960218c7e81c7010c68540e190363a12030c1450612018206ec239047e31ba06dc3712141035620993de81a312c491d40c587d2529a05cc26f27c502de1f48a46816b010c7134045847e1794137841f101226ec76a8815103643c4146862b03aa458c022837d211102be9408d2e81531d243e240a7a30a336a051c6bb0dee1af420540978f9e1f1c406879302a5022e2698622807f004c6244031846646f2011d2db1c0900860098d16803b008c7188023003a00fc01080310dd60a74009944d1a56) (ReplayFast.packedGroup 6 0x1f1c3e88f890eca1e9c75587930ec2469c09e813502de08e40b6416f808606c209ec0a523ba1f1c0218009035e04f47084107820e035c06e800900b603245d18233008605bc2918139295a477400380010f921f1c3e88f890eca1e9c75587930ec2469c0d381af02da06c6004940f1bb906be70c82211c19069e2918135276a1f9a0b7c009084203740fd416d8ace18040d390f707fa0a24276847d02dd041e210800901ba007466f80d70272104c29184290fa21d8402d8037073e05b40798260816f128405b40d7808a0374064800901ae011405a40d78442104c21387c90f4e3b946f280d71c11037602d87a300b603240228413020e06bc66f80dd0086002401b8d6519f106be00480371aca3f5c02181af271e002401b8d651c4906be2fc8df4820f002401b8d65016903762b3882080b7011462180c900b6002406284251879016e209805a819303240228d11020e344a064c045186e029468987a30362032406e81af081e06cc28a91c1020e33720d7c107001200dc23b8da681bb03240d880dd081e06cc28a81af2382092a0d9c40f19fa33a429191c081bb06c40049241029e172406e40c98abe032467f41b19a22002401b92431fae06c483480f3036617e469641b3835e343a0d8cd1100123f5c2fc840f279503fe65d85a51965028677283c708aa31c202dc51b26ea108a022c0a10012089c022821300b600dc0718c5d08c64f440bd80bb0a5a072a02dc213044e0114050800901ca013c11083e9018a0f7c2098581223e1f3c4069381017231e2022c22700b6011405085311c2206cc0d8800918ba118c01b80ff02f602ec0e5c1cb131d03fe20980ff19e906ce022805b0142384400481b308aa031420994f318d1089e004842100b607ea052c009084207ea050c05b008a029410980a11a2502961138421001200740528dae844f1084004801d1b55028629680a080b7016c3d187570012016c01b82271aca01140894227808a089c11d8267819e12c422d845514a5092e0828cdc847733f477287a90f963f2c6744227819e12c4004805b006e0114921821308b611549e14213808a343a0e5c7cb0f7a115424641998b4a329207fd379223d016e0218009008a016c07f85fb187903fe0048043287a116c9b98a3d0f520fa43e584132286328202dc045287a31142af9191078d0116022805b042630dc0e580730c6200245d1823324fe010c2f1841301fe089c07182210331089e93f8009044e08846db823b1a01089e93f8cdf0476377a0e5c0730c62178c00484131a0e038c11081cb01fe344a109c05b008a002461b8073006e1e8c3188ef10bc608cc66f841301c60884258921723c108162098307261d032601a8a8080b7016c0648d16839b36e411d8de8839708f468440c981ae341a05bc11909b1016e004805b186e00dc23b4067842e00e403380c90496085c16682cb075a4f0202dc00900b630dc01b8d651de21e8c11982051a2d016e02d87a301c9016e02d81cb001200dc778823300864e5c6e8405b80b602dc1219397039908162589250808b0114004419183224ad4260922a83ff0b4c95641fb803a337a02dcc6b00b6326a0f8cd6901b237920f7ce0d1c3609bc94040e7a34a1f3c3e3880d1d56039a0e7c26f1c8d063e05f8cf0828b164c82d8aed08e103362b38bc6801300245e440a58a4a0286066842c801307ec05281ef04260514113820501c60cb420984270f8e3aac54e80a107de01048dd82850f9e1f0c3bd87c91f1207fc0f881f523224674227802f0796513c68b8d150ab6002493f803b04ce063c72091d11af9063e2c981cf23a2063a133c5bd2405063e0c78d74839f34bc0c7c487039d00261368041005e375c164874b23a211440c7871d0011081605281ef0826109c3e38eab07de01048dd828904da07fc0f89191233a00bc1e5867d040a156c1968413084e1f1c7558a9d01421f3c3e18451090e122438c879127a5081613a8c46828b02948c8919d089e00bc1e5944f0082104c141804304260514a6d91550ab60fbc196842704d609b40ff87c71d562a7405082270a72459c0728c49040a0a2c8448586828b02948c8919d089e07bc021802f028a4bb4739916704ea329a0a2c0a52322467401783cb0cfa113ca278283042607bc0a2853922ce099c1f7832d03ea07c43e982050517164c2438a6284cf09d4661414583de05120e7c6cf073a180c14787150bc6073a10ec411294200047ce4213843a2f2206bc26f2922010c208914b2942035c92b87cf0002011c406930f1f3a20542b2855b245210f4a054065873601920f9d1ef026207ca103c03322962e7c93b41ef979208740f784210026081a0f7c4210026104c145821d03de029408f90b5084e1f2c7c88b831bb90506039849b081617bc0a0811f0a72084c133428b8842004c10e828b18910876a2580a4807f108401f41ef83de0874687428b814a09d613a845280431084010427588263f1c1f787c7050a1b2a0f7c1ef084209d20f7c02f0842004c0f7427f8bd21d8c316862b0d5e152c3c7424d8026094c9e0423ba4ca3b9207fd1111dd503e61ca82aa81ef03e46088bed01ee2f8a07cc0ff01f22faa10dd4d3177108260488bc0840b10840d493f6814b029468341efa3fe3e7a053c2230e6a1b741029174814b029c113802f014a44cc8988cde814b)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec02380090062351c021811f020e00ec0408009046603c408041078012010c080806d298a33ea080c0091fae2ffa078d1091a3903b60048bd080870a0c02140e782b62eb2072c073006e013c1f393eb03b1038e0648ce901ab189406e80d51a9903763d190b30cae3b7412a8181055e066c15540d58f46353c67e8bd30abe3bbc0fe900e819300dc8359301053e497a05cc3e7260e4a44a4340b580e618949788fc3239a047c29e9165007602bc05a81410c2a185c05184dd25a233d469186990ac62e4a05ac2330052463469240afa2ca14f408f91cd00e6462c8988163054206340c4941301961a1c7d440438012010c8988d1c808747341198fc3005200240218e32814f1a240e340a5a646085c127903702fa05cc0c88ea9054a0e3c409408d8ac607dc2d983cc80c7018c6208d1f231e0fcc948807b8012350a031cc3700c601b40228ce080db002468e4063a31e44c41f99291008f002467340459fae0fcc7f04043a7563522018c009187d008e29b849b24e2141c0a48f6f08e6082c37090d880431a643758a7e8013011c0218421001201140098f951c7e011c0218fcb0f921cd40188043001210840228013014d0026004802100f6008c023815900c600cc010841322964be47ca8f9d221e1f243e787c70ab2113c11987350ef63aac8ba80f300da22f41e9826f026a43c4097815d052207ac84b93d71c7101b639a917501e6056402284210212091c90a839f050d018e0108045010a008c2108045002609ec031826f03522832031cc390047018ca10802280c7008c048802300660114010824f0506011c0cb84130bee452c0df806d221e1f1c08086c71d5605d40ae839907420234953876f0491011e66f8043006601142108009003a00841278217002616fc01c841302b60244987855903920efc53a884e808701140108085186d008e06a80088043008c0108044807f04c46bb4023807e008c0ac8413001202940218033015e50fc03181c30a6207741f480b88087029401f802302b2104c02280090086243c21487cf0f8e1dec75580af006a02d4137813521e24a040988d2f0fbe0adc7cf8d948087029401f8023015e02d4137943f006a010c2098531267a108c064945f261e115c22887c90f9e178c023855d101a1d8c315862d0d5e414c91440c9806a104c2988f9f08461f1c75590f102620324a3d8cd28193104c01a8f9f022502e62108549148102d601a84131f3e347a057c0a501920d3410e40a5807e02bc05a80b880c7018c85882370e761ccc3bd8eab014902e62098023007e02bc06e8421008a004c00480b907d209ec4f08dcc81bb010c02293bb040e1b7441740b9806601142108d012296443c3e482330352088c95b903a815f0024011803f19e602e406e80af01e2038a057c045001200dca3c84130a6210a43e7877b01ca09bc09a80ae81cb50fc70a40b999e600fc0118159001202e406e803701c6013c1f48c5d08da3eaa071c045001200dca3c804322961f3c3bd81ee81bb008c01f8cf3017210840228013001203941f4827b13c231ea05cd43f008a10840098c8704f6348c13780b8819300fc6e640b982b201140048421006e51e40d483bb073e2c9201fc03f0066104c01191130172108402280130192084470240c9807e02e40118413042200cc2108045002614c49dd933d261e4cc4119844f0ab203cc08082471be100fe0048045231e00fc05cc0b9042202e401a80dd0012032402240b98046037405c84130066444c67e40dd81c6084407180330046104c29883b526620244119804500da1b1c36e80dc81c7010c05c8009008a463c102855901c61954112830d18fe0fa42f08aff0582068a071c0b9287e002437c8044817302e400440b5806601147e394190f9208cc9668e0a8047337c05a80230842002406bca5b0039008e2108009003a02d420980450026035c7e387c90f4e038c019809120ee008a071c421008a3f1c3e487a70e6a002400e841300663e74048930f22ea46f483b844f0ab203cc1199355048e038a06bc0b50826035c073943f25b633f2073c4210012024400e40d78842002400e80d7082600cc2108009003a011468092f922963e740df94190ab21f2422780f30466088c9ec80e38d8e037613e8cf681af50fc04840d5a876011205cc0b9008903268c78413042902e68c78c34816b337c0228009084250ec00e4045808a345202dc4bb1ce501160228413032a016a052c26f21e20594147405b808a002405280b500b6031406a40b5814a011420980090842016c00e93df016a088405c8ea7039902e602d8dcc816b505402240a5808a016c0048421003a010c6d984132776010ca45405ba7ce011600480c90842037400e8045020e016c0528cdf02da04e48ee87c71d56469c05a82210bf2079a05ac0430bf23892052c00901ce04d405a83e90012013c09a84131c72447c3e7880d274e02e202dc10701ae011406e800900b600dc064927f027a02940b68523027247743e8876101c608840bd8e23017603b20b6c0430012389c1108e42827b016c06b927f020e104c022826f027a04d4697823d0736401494487790ef604c47c487cf274610a43638511016e35ea09ec107008a0374073c421001200746d6841301cd041e06e8d0681af037406480d7020e02942918139295a477400380010f92) (ReplayFast.packedGroup 6 0xb4257800b0126015c04880c30cae4c04a168ce4818705340ad85aa80af042408a84a10a7a195c538913b25e61b6402b845c811302240498cdf04a61b741d8812126b20da482e93f9030a030c8d48f2d27b1024e25793e70015022601684af00160224662804727ce195c9808091012603ec2d54093a85a36ea044c0890a7a3b749f3408981aa05341208163056900b6257800b19ba00b42508115008a14f4538913b25e61a349f3845d0cae015e33794b70afa4cca016cd01008a4bc49f39303083e331c67c8cff1d7604ec24b84670f6e1ed4049878b0fd2189c2784007808630dc00380890212063408c8159018e040c5e4802d017e015c059c0bf0c4a06dc69093a10a6e53f40978fcf0166057a044c001000e04240ac80c701c2040c0448bc882072f1c0b28cf4811302fc0448057805a01040fa805681c30564832865925c6462c0a780af017e0b844c940d980ba13bc4c940af97862f345e780d917a9017605f8bc6800f00040ac86250212154c1f590b92482012c9068123000e194c21c827b1eee0e7c683826f1405001e0ac814f000e01740578133139902be09889cc80bb017469781390206038424b8d6a80bb09bc392900519f24da43bc40079a32001c16d8d21082a346a003c1f11bbd0006003805d0f46000470a81651809000602e87a3007602bc08c927d216a08cc683816500022f62057c7a3011205945e44089999605640988bcb005e078c9d0405da4fe00ec03986250f4604248358085015e08cc0448d2300ba38a2044c0891dae000469f40899a3646c4692405d9ab21c94698403f8f46341a003c089000e341c5e480bf2906017482a4007811201cc31280370312001c8359241015e08cc6898175083e341c1378ed703ee00fc885400781aa00dca3c814d083e01b4137804503ee08d4940926d0ef2001c3b28ec6831302249c6417599ea022e76b8cf88113022c8c7815904aa031c31280892622195c0438d8b1dba134c3118efd179202fc4d489a70dfe2692044c41f231e095402280ed005a05d408c80891d2e04bca18417b806a4632045c08b23160564063817b031106368c5905e82f7033c0bd8e45180a02fc25889a082f705ec5ec80bf032105ee0bd818c8323158c4d0418d8ac227e41218bcd017e26820c4c159018e033c5e380bf134212c4681417b979202fc0fe89a3053e26520bac0f1017e00b40988270811700dc778823308ee042406481751a0239140458e1e82eb05bc01a93ab1a2905be6e891b11bb5024e049925c82cb01040b2416d8cb2086401c93071d8a0fac76192f5009a4074993869d25bd039e5df8bc10c4a362c0734165a1de4152000c5e5220e3bac00094751001047ea428e98815f409c92783e724a648341ec40a9a03a0c04954408b84864e5a02ec05d0e85010e687800b8016010c61980a9008e0f942a9811f00e618940b780a302ea02bc93f816d0ca63f5412d90b50ae6022a057c26f0c4a01cc0518cdd02ca194ca62862517de1bac0574175818e2fa40f18a9b1b6905be29b8fd519c2059493f816d99de09bc0b690550e823e2467182a3253505b65f582a3073a200c94d416599ba2f149378cee823f419402340a99866047c02380a9241a0592054c0a925c605966708ce502e633aa054c3eb085e194c2e88bc519c233bc13780a90bca048c1dd804124a9047e61980470cb24b8c0b29291023d012e32c8037044a012c76141658cb24b8c1f5811f04aa021c08c8cc519ca2f1420b8cea823f33943d18db119ba105467540af84f62cca041c6592601012e037804d00961db202cc26f18f5010e005804302de042402c865322c901668e68233023e020c014853d083e02bc1378165008241543a18f9100b202ec0c3818d025e0e549444165815e09bc312811f02ca47341198083001e05b49cc853d178e05d489780b722721ae41a78fc882eb05d46148be518323aec09d8092815f047c05791cd04664e640bd8cf482fb44bc1a780b682f7385c0bac41f0bca3b942aa87a50d8e53543a6416f801605bc018416582da126c971865302ca008a0b9d409103505be0218b5b02de2ec40b68c3d187206747b3905482df2ec40b692e30ca6008c374804118724ffc623416d87ca3f820b2c53d14e254640598188801300243f94163801216120aec00909bd056e0048f24829b0024695414180122eea09ec0091a9104d60048e7e82270024656410980123432083c0091d0504060048c1e81e300246bc40e3801238c206ac0091c6502d60048e3680c7002469b4045801233ea021c04307d63f82021c0090299002e0058ce90016010c0228c411a9a018c0718bd31a3e4424a6282330ffe33f2031c0d51a723b5c68f404580163534021804520d61894072800b016a018c69c40bd84f6281a031c2331dae002c03191b11cb102d631280e51a7241ac119805523621c6a022cc410017337c0218c37023e4e647eb80f1239a08cc7e1802900e614f4312800b1a0202d40229165231a02f40a086170146137413d81cf25a2284205ed4c51859002e08f93991fae03c411591cd1f86002c039853d0c4a02d40229165020205046668617014629c426e849d08ba4b44333875d1e16167c1f18e95017a061a080c029046646340e08b9113be158c39f8bf881e30a0c05ac0b5008902a601790550e821e9c83180a88087)) (q (ReplayFast.packedGroup 6 0x157c3d688070419024e0ac800b021200fc01c80a50206024c1f584af04ad024e25785e5083e189403480930926437c3c587a50f6a169475d8ca501523932049c0db0125040e05280eb82b2010c0548d0681b702a4312829b02061ecc3d391b4814b17940ac800b021200fc20f8625260e01c44b68043095e024c24990df0f161e943da8ebb0331024e6518cbb037603fa034c3e7009e409c927925f023e01a2040c41f0bca1b4c0ea40458ace43dc1218604807f0564312809300ee010c2578045021214ec981803f04de09ec22a845b01b500fe0228109012631843299263289a4c0c29d815900ee010c2578073007e346429386d108aa116c1f98b890c2e182c77891f300521244905404582b2024c03b8043007e1154022816f01024ebc5ec801b014a49ac5e340a59786107c24a91411799020668a809302b201dc0218455010204748648087005208cc1e487ad100e38b2040c5e5012601140ac8077008612bc22d803f02de318422a841f0102440c3d2874d092a332c25786590f46033c372816c81032f0c24a805717961e8c5e34045808a0564049807700864ebc0ba4045827a056404980770086107c2f2817522061e943a68495008a03c4974800f248601b2022c159012601dc021814d0da6107c2f2817522061e943a68491014a051c08880eb001e01b40868081008a08cc2aa40a582b2024c03b8043083e17940ba91030f4a02943a6418983be0a020bac03f01d905be29d8147094e044491f9470814b12540784093807e05640288c37032e024c05285f7179200b6019826f083e415494687410e8e1e9c40683cb005a3dea052c093186e00cc01f816f275e02920b7cc37012609bc084803f083e05bc82a880b0e8208fc39a87a722ea3dec079844f1826353a0b7c033014b07e46034093812630da01fc159014a00fc141801d1fae116c29d826f00ee010c312845504f6036e2938b2a807f0564052803f02b2029403b8043006e3f5c22a81091de214ec8648c6108b605bc68c80db1a4a185c7f140db9a32036c67a416f82b2029493183eb1fae116c01b8ef10466432429d917f00ee010c22a930318621b940b68e2b1c8a0124839816e82db12c49d84097827a025c022408d806a023204bc243012d034601c80d082c70a0c0f6414b880a526a09dcaf9002504ce76c8012825b366c0094115a8de004a07dceb1002503863248012814f052c767409381260422052c051014a0a0c00e853b026e029a061c1d7209d02a601981f8814f029c14180fb0039029e141801d0a7609bc01c862501a209ec5078a0b091611fc24289971412281c0608f6e814b30dc02880a5014e12bc22a80d70a7604ca053c62501ae05b41f58fe11a3d02960288c37014a024c22a8033095e189400e845b014e013c81b80bb01220f243d587bf091d029e00e8217007202441f6934915fa01342d180d116e616b45ba40a5986e014405280938126341a052c01d0152013c9f3807b049e00e447a9037042e126c29c9323014a42947d3931b003e029a054c01d042e00e41f693e71fba004412790a5264601ea045c455240a1d342af87a522060822041c06d03f204f202bc41f0bca015a028ccdf0017042400580830152022c0708c3700a21154137862502b501460618237237a1cec40390e3040601447448f871cdd030e13786251c0200cc0fc8e030ca605cc6fa83e50259022e08a80c3022a30dc09d94e30115056e22d80bc811704ec22a808b07ce4b9209dccfd046e42ac85882031d0e39c439d924f101a160487c4115822a189461b8e1108aa04ec92783e72602116c57191fb1a4504ee019904f0f4a1ec4081810b1c19040e72e925d1c9502a60418109001614ec08180e1027630dc05493af29c62fc2054c0331baa08dca6282030152534460b413f9eb23b3a09dc53b026f0fac21941338a4e4a3a081c1090016040c09980c3986e030ca6290ab180904ce61b853b026608dc8558203268245fc738413388b6340476b8cfd08aa28f41f38cf8825f0f9c51e4103810604240818115822a33d45e5903d1a45045664a8c690f122eda081c53b19ea10cc1f38d1b009241cc69140fb87ce498a070c0831a0d030e0618bf08117022c68040c38056030a054cc0b03f23092041c109001630dc049808327ce195c22d809f88aa2952041c45b27ce195c67e806f012240f404193011801020e3128e6f25761bac4a5808281274c0c9f3408381462e3a037c04920e6024202bd29521ed00b6228845704fd002e257800b005a015c0378109026e00cc5e38bc5179614f40fc826f046e2f6404f865328662f3a037c02d0b4e12bc048800a80af00b4257800b00de07ec66f83eb00ae14f493184390ca600cc0418093046e080c8de813f1a7d024e68d8d21082a3492041ccf503f2340a037c02d0c4a042411283eb0cb2020c0378439015214f49c4402d805a024c0708d010be6348a070c093005a12bc00580e10056030c68340e1978e52645e540c3a9061cfa049c0930212337c044c53d1db900b6257800b005a02240618daf095e002c8558da48187015c0618d23046e080c69e40c3a15650b468d40899a0205d466e8057a5e20072016c089005a024c36e92eb04a6015c0238657269e1a44626405784a64bac36e811b09420ec491f806114e24d641078695049a0b34162402d8112) (ReplayFast.packedGroup 6 0x5c0048625007e01dc02584af0002001c93f804d009e053492083eb241a09ec0a78d2f0272272a027c01d007e012c257804d003601dc9cf8006809b09bc11e900525721de2025cd0f003a09bc023c0170c4a11540ad403f803a09bc61b94e1047e1cec3bd92fc805b294452a842f147900ae68c81171995007600b8d068037010c00d802f0082005c20f80bf02ca43ec0db931904e21cac09887350f4e007461b8e11000e00ec12d927d1ae500768ba8f7b00da347c69080f3089e304a00dc043002e059487d801b186e01b468f800900aa031c017841f017e09c40988165002e332c08c80b28037002402a80c700824c643958735083e02fc017801722ea007404140178036005c5e4401b808602fc00d802b002e002485f872b0e6a031c084802b083e01e400ec169008d005e02a803f00121894084801d042e093c32b82a9055e00b40ff83a7002e019a01fc04b003a00fc084404b99e6006c0378d0a807f481c5e4401da7ce006e61b87a30036010c61b801d005e00fc12a808701e6107c32b80bf008242fc394872f1d561d7c76e808f0a2209a407c8170803b006c02190fb0039011625484ab246644f2021c00919bd00fe00d8055001230dc3d180c7007e504402284af00850116003804388b650944ce403f8036010c87d8c370f4600fa021c5e5001230dc02180450f4600246718cdd08aa094402b8161010d01163d186d319ba115402240479346266c217899e805b0e04733805e803700b40048625008e006c61b800b1791011e00d8c37007e2f24004907d29da463c83590b9046603cc023817b1a29011e023852919ee0084681404780121f74676845500120f1c3d687a5100e1ec4862925d1b8500fe0038d0e8037006c07640218962295a00dc031231e007422a802100361d540a68105012d006e09e852908aa107c2f2801b01e100860048046803b001c03d401ba08e12f2005c0c907d6012a004c00900a2016400d800908aa0084019805102b201dc00584af007e189422d801d021609ec5e4862500d2281c1378d1a803b0024257845b08aa014401f8625009a02f200dc01b004201440ac80770016065c2fb801d009d014600d8009095e116c0848657013d00860288021001201669d78d0680a3006c0288085007e310c00484af08b650f4010803f0c4a09ec02c88ef01461bac596405181022f243128021003604240ac805104f60024289944d095e42e404980f308b60224137845520b22cac3ec81810f622c8c75d809a8113002482c87d90f623aec7064081807e2f54312802104f605640288109007e0024257809308b61154709826f01020fac59340819bae389c27d8e4080430084016c7a3186d008600d8021001200fc0ac8051216603cc88187ab1dd241646884021803600fc31280210cae00b43d1824f1ac20204073402d8012006c010803f02b21894028918f21ce00a401690651806042c5e7402da31e0372010c009095e006c01f81590c4a1154010800b0226050428985bf02ba034429f845b170d00868c780ec801300240ac804300ee002c0cb801b0bee00b40108d06801300245e4404f81da00b40364021803604240448d0e801318940ac804300ee002c0048021007e01a402781731a15013e00d8159008601dc00586250012020468340218012008400d8159008601dc00592250c4a00fc0348d211c4e3b5c6a9404d84de384a010c01b02b2010c03b800b0116002200bc04d050100260ac804300ee002c01f80d701a2029400b813518fa14fc004845b20e1005e052801d02b2010c03b800b0c4a035c00d824f042e034401f8017009e40dc04880a90186060c15292b30041030e312851d0dd61a645ce92b3165d02a600e8217049e09a415283ab045d005e00e824f042e005c01c8625269208c400a8ffd01a615dc304901f0815029601f80e281171894040c24f0cae085c91a940305520ecc1d5805f842e093c01c81892149006e68a815900be01dc0218455083e1794054808b02b2017c03b8043007e006c01d93990f4649ac79880f31a5e300c04093af1b05006e045815900be01dc0218455007e02949d7801b17ed029601f8e13007e179402f815900ee010c0528111010e08cc1288d2f0da6155467f40a588aa33fc9e680568117056402f80770086042401f8625006e42e49f590c901e6022c6aa90590fb21ec475d8e2b0127154c072408ba17203cc22a841f0bca439469793cd0101017e045805f014a024c9d78c068127022c0498e16814b022c0ac800b032e010c052802d0116017c60340a5a7ce349202fc08b02b2002c084803f0c4a024c02f80a5006601a4061810b1a7d030e72f80c31cf101a601c80c500d102960458c4680bf024c084808b02b2002c01f8625008600cc0528d2504de05cc06d83eb018a3acc7ee81db033e147402f902f1a6648646c740db807201a471540a5821200fc72f8e890a7a4bc473c8ed7026e3a3a049c08b27ce311a045c03f0bca024c04580eb014a00cc06d90df0e661e9490791031795036e01981f91c250296049808b01d611542f2803f083e0294054c4930a261b3489640a5977e4ebc649408b812617940ac800b021201c402184550116196410c9403014a144c86f945d0f4a1b4c881821a814b01c401f8c42811705640388043095e024c2f2803f083e022c2498cbb01fe))) (q (q (ReplayFast.packedGroup 6 0x7400085ed001a03840158025024a053c30d857100a2291422e866d008216e44a98f110c7901462f687cd0815012e1f28ef8801b0004015801d004a04940a780c7002603842f6800d07760e7c07d8115086a254c205814b098a00fe1ea8004801b000400e801301c210d4000802b003a00940aa80c701c200fc36a86d9008e003400f80511e22440414b804b02650146000802b003a0094092814f12a5012e07085ed1e2225a4880863d053216640e2857c808f03842f6840b0d0a052c2658043a83604b201fc02b00020074012812501c217b48a9861b007e005452286911e2e46ac77a403f800217b40098af701c2186c995802b003a0094163803d032604940aa840b093a052c0f0803f0af234bc5e69025219d00fe1eb8027013a0b3c16983b9005b1bec5b44025802603842f690430dba4a5c30d825901f6045401e80250b7218f431f814b10c218e2012c14f086a4cac056802509922184205402592a64cac205849d029616641eb81e10afa009c349809d05a63c9ca00401d8002004c07092e3004a00042f6801301c200ac0a7802d024a010c1dd839f007e102c023801d0d0a454ca72861a808f127c07085ed0062186c2638114806300c45734043824a053c2f6801301c20884813924f086216640aa83bb073e00fc2058685203e11845b4403f91163d1c457402d8002004c012802d1da200fa020c88f1e8e22ca01fc5ed01c24a5c12c86dd0eea186a018c6fb02960b44797402d8bda038494b825900261b7430d8221204e0f9c9278053086216642be866908c211c4a479100804b000400980e10bda00ac15f9207268e4c440928155029e00b401282eb13563352016cd2f1c4204e434c89d88057006c00085ed00ea102c250867b001300042a18114800f0f9c8334003817605ac00140018002006a002c999145e11f4516400395122ba40b38aaa800300ac0008bc921f6343a000cd15021200ac06380010006001429b9495179247dc0188728800b001c0168bd51a76335405f8004800f19342c983e5292a0f6c28884631df2178c0038bd5017e2a62003c41d036e42745e1400382120004003802b0232000c29b8c13292a113c004802907921e94018c80f1a15000e0018d11005b06dc5868bce800300ac0008d130b362f22015c00720d642e4015800108b60a0c94583a3272228b2015c0070002042485c906b248241f4091802b1a220a0c29b928b202100ae28f8139161a333c0ab8d288013046493e80b722721a344be94b708b9001e000800700110086326809e80130024010823f2682343a010d0db1a9d002e11f92d726bd002622d8031287a3104294802c800f00040048021000e010c0768031007e04f2003c49b001630dc8fb800726c21caa010c009000200ac0108108805730dc68992d71a29008629b801c8013000400480210056310c6aa8bd5007f08fc7d2402b836e2c340768bcf0c9a176a010c00b036e35542cd8d5280172ec45ec92d717ad002600080090016053c0108221004a310c66a94a91a7500965868c3d297a333a010c021188633546aa8d5301ea42f2010c13900422c345278c3c804352f466c92d719ad002e005822100423442005c001001600846218d5525ae354a010cb0d1a15002e004800105060f9c005811b02c609941d183bb1629002e1f390272926260487481d08013000400582210011002e018813d01c600940314009800200c4003c13d25ae0352002c02f02625072000c0011a0d000e1f2814520b6524c0778fd103a100060018001000a0084015800b000e14dc00480c70a66267a005c49b00e6000401b87a31de208cc05a800b0816178c0008d5d096240a401a8d04805700840028003000200fc3d1918b031a0024063814f01b200ac61781b71d2500ae2b3803500821e8c0008ee500561ebc8328731019e42fc545813117cd01060008101036e041a01fc0010f4602d40648d5d000235046ab84151a0900860028047009500160018005021219449714005809e000c08487a3031a053c00280c700420362015c0351dca1ebc39890bf015d00860158cd9026200845ec402b806a3b943d78731217e2f22002c651086e06343d180731da242e4064906b01e61324119840b0bc600ac66c8d55000a34fa015c4b1005600d4814402b89de340434c855f15e23bf45774021817e264a001c041007e010468f8051008e010461c8d2500da000c29490b91da203cc010926b1a321b4ca5f84c2804342e407980210055014602090fb1795010668780470082000402780511aba14a400080b500021e8ca7690b9001603cc0108d3480a3014409e87a3259e53b47688c311ab234cc22d84550dca340c2b186d11715014629481090f4642e476884b101e61b34261404f808e30da020c04f1882031c3d18bd308b6010405f9319133a1cac9e49424809f013c87d800317b21e8c2948bc3288606ac36680cd0985013e87d8bb0809b19e431e404b80023122023d3e71a0d010e32692e2807f0004693401d87d63fa200dc0011a2d005e0f18bca8013063c5ed4007816a000602180010012005c03b80070095005e00e8c3703e6332400e8009186e09bc000801b02122f2468780171a12408c28885371a2236840b987470e8a342c40687e907ce054a00bc26f00c9001e04280068013007413784af008d000668a801d04de) (ReplayFast.packedGroup 6 0xa0c88284b10bc60f2c20586310f5a1e9424e88071d561d6c30386c727ba113c22e869506ce0ea478c82790c8a1604015808d1afa39048e88c04805734042cd8bf0803f000400581090022007c6878023a53e4f3a00fc001023a021c1288d06803b14f408e808721724f141a783471f4e535a00bc0cb0309005608880871e62003c29e817c8023002c000926b00763f0c372845b00223424369845514b10046005800100763f0c687400d845a40c2005cd150212002c61b804f001a00bc11f920f170a3e8c399847d0f62475c685400d9a2a00bc2cd823f241e1c8439b85591f222d540f58f6b1a25002e0088bc902120004015803300160034011801f002a005c00e8d3e802f000400a8f29002d007e01193e7003e340c8558d58803b00cc00e823713fa042c703401f8066000400b853b003d008e0008fe1292e30c401181a1207e376c85590b127e23a3a011c001292e4a7c7318e4f1bce0b7498b88590f4a008c3d88ebb1cbd0036005800102124bc41f3810e80170424015800b1da2033c01884b1000201c401981510f4a1eac3d787b11dd23f4c907800d0a7600e420c804907a2118c8c18043008a395c8708d84808b05443d78fd300660914907800100e2074c3668e108087378c8708d68807300cc25881510f5e3f4c907800100e2377c7268e49048a1b340e94031896221640008023001b000401984b102a21ebc7e9920f001a01c4706400b8056000408492f104420f9c06784b108b6002c5b8402b800204240188c77006a00ac6538039292e005465b810b197900e60188001021200ac63b8039192e00d46608c75019e07dc42c8043196e41343d68723257a16d2021ccc1194e000401192bd197a16d43dc8eba807300040848651253e3ca466093170f4a1ec405c8ca71d76318465e4031800204240158031007214ec00a8c75019e21640118c7501421e943d880cf050631fca7382631906106402483d1163a115423f8b1b25a22c82011d1650936177401140398062042401c83eb0506539c4f840398212000401580310072000429e8fe1292e30c463a828329ce098c642851d163900c60008109006231ec3288c6080630424000802b0062010c7948038808731a46468415192500e663a80a10f4a32143d88ebb18fd00c6000929f18f500ae978822107ce521a008cbc9002230da00fc0330002393c72c84190092115482685270f4a03f43d887f51b0d00768de87330f624d0402d40179c9e39640858e5e802b193451440119a2a00e40008109002a19341f58221043e28a47ee8011264e17842ac81510f4a1ebc3d88fd3002d00560848015000201c4019845b00163dec3d287ab0f5e1ec43df8ee91fa604bc90780170a76034468d841900920f4423191830902347c870848f1b09005e019920f000201c468d8ebb1a41002e000807100160f4a00ac001007214f4978949722ca005c011849b27aa18dc31985dd002a007c99f801d05aa03040a49405030e062c0908f04803b4e1c0f482d6802f342c00691b51a250036000807100661e943d787b11fa63aec9078e12801301d402286888003000466f400581c217b409983610c35000e07085ed003a1dd412c91528003006c00085ed0026000c039840b0056003424d81a508b60014094825d20d6031c05380e122a604cc2f6807308160554004863d066200fa002c0010bda004c00180730816003424d845b034a0ac401590b9018e005c01880050d061b8c12e813e800b42cc2f68073034a0ac420580e1001244040f2863d1eb2164c099825d015609e41cf82d308e60012018c5ed00e6069415880e11eb2186a00bd0b9018e42cc85a85ed00e6102c24d845b01c208ac0aa8031001218f401f813304ba02ac00b403f8d16153c2be400989ea0022018d0b9216642d411580c70bda01cc205849b01c2454c12e83bb002f0e7c00b80f7114a0b9405f82011519003600180010026003491280c70bda01cc20580e10062116c2a1814b009604b42e18095153d00c62f6801300e6102c070849d0296012c23780310d0a132c25a812c806303842f6861b004b16e407d400d800217b4001807308160384015800d08b60094094825d026641ac8a9854302aa052c00e80c700850096006802b000217b400180730816038485a837b0266186c12e825e801b00042f6800300e6102c00680010006009406385ed00e605540188685008e0fcc09640318bda03842e690b3073e01cc205849f015a42d40a5861b0a9e15f40188691007e03ea00bc22b018e2a14556805d2366005a012c5ed00e6102c85c800d89920452004c4ff153d000e015800d0bfa049c00080e10bda00240298025018e014402b8ec9257e3df400180fb12a6170c026400382be2a0c0018aa880af03842f6861b0b9603ea028c001001a00ac09385fd00a20022029c001005600240aa800d0bfa049c028c5ed022a0144416840a80a3116c27989bc801300340044041837a102a012ced100250076573807f22a10036000801301c24b8c00e8001002603842f6802b029e0094092800d009601041dd80fb022a254c20586850296186c2ca91a0808300042f680e1005600740128125001a053c02886d50db2014c020813312a601560708f11052e4402020c0010daa00ac092814f0c32010407085ed0b9e16e418f92a080a7102c5be814a80a3)) (q (ReplayFast.packedGroup 5 0x3cdc139804102663cc408893eb04aa003c00480e9001a09dc0024007802617b4039840b01c231840a5944d22ca045407d808522a6186c12a82c70a9e16e42be932b0eea0dec33480ad04e6001c3ad8f310222405c00780e904ee05e40a194368023004c07085ed0a76372c2db814a8013117c05540059f1a04ea001c00b0026000400180e118c1000e0058003000a03ec07085ed0b86172c25b4005801603ec00480010016000c0088017022a0604000800b0022000c004801701e617b407084af0a22007400a81330c3600141199151025625841c780750b8a102c248801907a6466461c401d81c217b400e95050c35007607085ed0b72173c0a582af0816094c0dc40178bda0384257845b002e40541d284551295005e0098ed101c217b400680170c3500368a8858f0019005e07085ed002b16e40a58961081645444b24009801617b4070813b001204cc00a82970155005600580e102ed0026001800b004a53a2001c00b01c217b400884af0012000c30d801522a20b2c168813312c2168433386df016209641148005071e117c36381150a22270400b800b01c2000403080192589005600580e10022055400485ed095e000c30d86c702665304058835b04b204542888015002f124422a920b006a0bd200ac4af08b6102c22a89191719000e07085ed00062b9c03f8015074900260058155002212bc00980e10bda00249808017003a04cc30d823322a2117c904838f06ea0064355401d802e0004005801301c24c040048155002212bc22d85ed0ab200748a986c70d6645442c7845f0d160b4c16589612412032c2cc803f0ce20d240c280f31d6e07147708447153e1444261401d802e002c0708155002212bc30c807d01c217b4788901526560e9412c8014802f002400580e10bda02ac00580e102aa05da006c2d30596005a004c00b02aa03840098001240e008400486b30df61f54127800c801300040058011095e05540108013240e4b3c07085ed027618f41ea83d7001204cc8428253052a00f40f0801f095e116c1ba865b1379002600992cf07aa16640aa845b01c21864345803f0692002400e8f3702562b4c44b8634803b0384354801c8043004c90380e10bda454c30d91c52656003402a802c803f04ac03a840b01be009a008c0111a1d0076a01879d0faa06b49b28671219a0264235806a802b01d409581b480230004005801301c24592005cd150212002c257845b0022008425782668017002c6874007806e42e4003817f22fd002e00a80110212002c0118000802b007c687800b0212000408e80870466432401490b9002201cca4b8fe1002a00741f980010a7a) (ReplayFast.packedGroup 1 0xd800b01c217b4000800300e6102c08a80050c360044003400580265134070916518c201cc2f686351e9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27813 : (runProg 6 (evenMask 217) (s27813,get4 s27813 0) p27813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h56 h71 h72 h74 h85 h98 h102 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u7 := (R (R (R (R (R Z7040 u10 10) u21 21) u71 71) u74 74) u85 85)
  have u34 := (R (R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85) u98 98)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s27813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,(R (R Z4814 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1898 101),(R (R Z6812 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7552,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4130,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z4903 u8 8) u72 72),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2230 44),(R (R Z6963 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2956 57),Z7808,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z685,(R Z4456 u56 56),Z685,Z685⟩,⟨(R u91 Z1430 91),(R Z5399 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,(R (R Z7211 u10 10) u74 74),Z2421,Z2421⟩,(R u64 Z3267 64)⟩,⟨⟨Z819,(R Z4714 u56 56),Z819,Z819⟩,⟨(R u91 Z1584 91),(R Z5787 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z7335,Z2594,Z2594⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z4840 u8 8) u72 72),Z1032,Z1032⟩,⟨Z2011,Z6869,Z2011,Z2011⟩,⟨(R Z2804 u102 102),(R (R Z7585 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u27 Z518 27),Z4178,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1242,Z5026,Z1242,Z1242⟩,⟨(R u101 Z2311 101),Z7003,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z713,Z4528,Z713,Z713⟩,⟨Z1503,Z5496,Z1503,Z1503⟩,⟨(R u64 Z2443 64),(R (R Z7233 u10 10) u74 74),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3322⟩,⟨⟨Z896,(R (R Z4745 u8 8) u72 72),Z896,Z896⟩,⟨(R u64 Z1625 64),(R Z5853 u56 56),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2644 u123 123),Z7407,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3998 u8 8) u72 72),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1112,Z1112⟩,⟨(R u121 Z2093 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2856 u103 103),(R (R Z7623 u21 21) u85 85),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z596,Z4256,Z596,Z596⟩,⟨(R Z1355 u89 89),Z5124,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2354 u38 38),Z7031,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z747,(R (R Z4576 u36 36) u56 56),Z747,Z747⟩,⟨Z1519,Z5601,Z1519,Z1519⟩,⟨(R Z2483 u108 108),(R (R Z7263 u10 10) u74 74),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3384⟩,⟨⟨Z928,(R (R (R Z4764 u8 8) u56 56) u72 72),Z928,Z928⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6727,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2680,Z7440,Z2680,Z2680⟩,Z3665⟩⟩,⟨⟨⟨Z176,(R (R (R Z4034 u8 8) u56 56) u72 72),Z176,Z176⟩,⟨(R Z1143 u85 85),(R (R Z4883 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6940,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2911 u128 128),Z7680,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z654,Z4352,Z654,Z654⟩,⟨(R u27 Z1399 27),(R Z5187 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,(R (R Z7190 u10 10) u74 74),Z2388,Z2388⟩,(R Z3206 u128 128)⟩,⟨⟨Z783,(R Z4658 u56 56),Z783,Z783⟩,⟨Z1546,(R Z5734 u56 56),Z1546,Z1546⟩,⟨Z2554,Z7299,Z2554,Z2554⟩,Z3475⟩,⟨⟨(R u91 Z977 91),(R (R Z4794 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z6768,Z1815,Z1815⟩,⟨Z2699,Z7504,Z2699,Z2699⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3817,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1016,(R (R Z4818 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1903 101),(R (R Z6816 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2780,Z7559,Z2780,Z2780⟩⟩,⟨⟨(R Z298 u102 102),Z4144,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,Z4930,Z1206,Z1206⟩,⟨(R u44 Z2239 44),(R (R Z6968 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z7834,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4472,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1476,(R Z5414 u56 56),Z1476,Z1476⟩,⟨(R Z2430 u103 103),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z827 u72 72),Z4724,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),Z5800,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2616 u59 59),Z7347,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3891,Z35,Z35⟩,⟨Z1037,(R (R Z4847 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6875,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2824,(R (R Z7601 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z544 91),Z4186,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u72 72),Z5062,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2320 101),Z7007,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3105⟩,⟨⟨(R Z720 u74 74),(R Z4540 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1507,(R (R Z5547 u36 36) u56 56),Z1507,Z1507⟩,⟨(R u44 Z2448 44),(R (R Z7239 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3351⟩,⟨⟨Z910,(R (R Z4750 u8 8) u72 72),Z910,Z910⟩,⟨Z1635,(R Z5863 u56 56),Z1635,Z1635⟩,⟨Z2649,(R (R Z7415 u21 21) u85 85),Z2649,Z2649⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4008 u8 8) u72 72),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1117 u21 21),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u121 Z2106 121),(R (R Z6915 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2888,Z7654,Z2888,Z2888⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4288,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5136,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2359,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),Z2359,Z2359⟩,(R u64 Z3160 64)⟩,⟨⟨Z757,Z4596,Z757,Z757⟩,⟨Z1530,(R Z5615 u36 36),Z1530,Z1530⟩,⟨(R (R Z2487 u108 108) u128 128),(R (R Z7269 u10 10) u74 74),(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,Z3390⟩,⟨⟨Z932,(R (R Z4768 u8 8) u72 72),Z932,Z932⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2685,Z7475,Z2685,Z2685⟩,Z3690⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4042 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,(R (R Z4887 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2207,Z6947,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z7719,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z665,Z4366,Z665,Z665⟩,⟨(R u27 Z1403 27),Z5261,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,(R (R Z7196 u10 10) u74 74),Z2401,Z2401⟩,Z3211⟩,⟨⟨Z790,Z4666,Z790,Z790⟩,⟨Z1550,(R Z5747 u56 56),Z1550,Z1550⟩,⟨Z2563,Z7308,Z2563,Z2563⟩,Z3508⟩,⟨⟨Z985,(R (R Z4798 u8 8) u72 72),Z985,Z985⟩,⟨Z1854,Z6781,Z1854,Z1854⟩,⟨(R u37 Z2712 37),Z7510,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,(R (R Z4825 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u37 Z1961 37),Z6833,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2788,(R (R Z7572 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4152 u36 36),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4988,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2276,Z6976,Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z7844,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z699,Z4508,Z699,Z699⟩,⟨(R (R Z1494 u85 85) u89 89),Z5443,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2435,(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),Z2435,Z2435⟩,(R u64 Z3283 64)⟩,⟨⟨(R u65 Z859 65),Z4732,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z5820,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,Z7371,Z2623,Z2623⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3982 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R (R Z4852 u8 8) u72 72),Z1041,Z1041⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R Z6901 u10 10) u74 74),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2834,(R (R Z7607 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z554 91),Z4212,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1318,Z5089,Z1318,Z1318⟩,⟨Z2336,Z7013,Z2336,Z2336⟩,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z726 7),Z4548,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1511,(R Z5582 u56 56),Z1511,Z1511⟩,⟨(R u44 Z2453 44),(R (R Z7244 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3359⟩,⟨⟨Z918,(R (R Z4754 u8 8) u72 72),Z918,Z918⟩,⟨Z1646,(R (R Z6714 u10 10) u74 74),Z1646,Z1646⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7420 u21 21) u85 85),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4016 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z4869 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6924,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2895,Z7661,Z2895,Z2895⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨(R u91 Z1387 91),Z5147,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R (R Z7180 u10 10) u74 74),Z2368,Z2368⟩,(R u64 Z3174 64)⟩,⟨⟨Z773,Z4616,Z773,Z773⟩,⟨Z1536,Z5656,Z1536,Z1536⟩,⟨(R u121 Z2525 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3443⟩,⟨⟨Z936,(R (R Z4776 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6756 u10 10) u74 74),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2690,(R (R Z7492 u21 21) u85 85),Z2690,Z2690⟩,Z3696⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4052,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u7 Z1167 7),(R (R Z4892 u8 8) u72 72),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6953,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7783,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z670,(R Z4408 u56 56),Z670,Z670⟩,⟨(R u91 Z1422 91),(R Z5307 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2408,(R (R Z7200 u10 10) u74 74),Z2408,Z2408⟩,Z3251⟩,⟨⟨(R Z803 u8 8),(R Z4680 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),(R Z5755 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,Z7315,Z2578,Z2578⟩,Z3539⟩,⟨⟨Z995,(R (R (R Z4803 u8 8) u36 36) u72 72),Z995,Z995⟩,⟨(R Z1867 u98 98),(R (R Z6793 u21 21) u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2734 101),Z7520,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,(R (R Z4831 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6853,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2797,(R (R Z7576 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1232,(R (R Z5017 u36 36) u56 56),Z1232,Z1232⟩,⟨Z2299,Z6980,Z2299,Z2299⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨Z706,Z4518,Z706,Z706⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5466 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2439,(R (R Z7227 u10 10) u74 74),Z2439,Z2439⟩,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z887,(R (R Z4740 u8 8) u72 72),Z887,Z887⟩,⟨(R u64 Z1616 64),(R Z5849 u56 56),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2632,Z7388,Z2632,Z2632⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3990 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z4857 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z6905 u10 10) u74 74),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2847,(R (R Z7618 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨Z560,(R Z4240 u56 56),Z560,Z560⟩,⟨Z1344,(R Z5111 u56 56),Z1344,Z1344⟩,⟨Z2348,Z7025,Z2348,Z2348⟩,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z733 7),(R Z4560 u36 36),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1515,Z5591,Z1515,Z1515⟩,⟨Z2465,(R (R Z7259 u10 10) u74 74),Z2465,Z2465⟩,Z3376⟩,⟨⟨Z924,(R (R (R Z4758 u8 8) u36 36) u72 72),Z924,Z924⟩,⟨(R Z1655 u128 128),Z6720,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2676,Z7432,Z2676,Z2676⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4026 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,(R (R Z4874 u8 8) u72 72),Z1139,Z1139⟩,⟨(R (R Z2164 u98 98) u108 108),Z6932,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2904,Z7675,Z2904,Z2904⟩⟩,⟨⟨(R Z640 u5 5),Z4324,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),(R Z5174 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u102 102),(R (R Z7185 u10 10) u74 74),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3201⟩,⟨⟨Z777,Z4644,Z777,Z777⟩,⟨Z1540,Z5691,Z1540,Z1540⟩,⟨Z2541,(R (R Z7287 u10 10) u74 74),Z2541,Z2541⟩,Z3465⟩,⟨⟨(R u91 Z967 91),(R (R Z4781 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,(R (R Z6761 u10 10) u74 74),Z1811,Z1811⟩,⟨Z2695,(R (R Z7497 u21 21) u85 85),Z2695,Z2695⟩,Z3742⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4088,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2224 44),Z6957,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2952 57),Z7788,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z675,(R Z4432 u36 36),Z675,Z675⟩,⟨(R u91 Z1426 91),(R Z5359 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R (R Z7206 u10 10) u74 74),Z2414,Z2414⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z810,Z4700,Z810,Z810⟩,⟨(R u27 Z1566 27),(R Z5772 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u98 98),(R (R Z7324 u21 21) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3546⟩,⟨⟨Z1003,(R (R Z4807 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u37 Z1879 37),Z6803,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2758,Z7540,Z2758,Z2758⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1011,(R (R Z4815 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u101 Z1899 101),(R (R Z6813 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7554,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4132,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R (R Z6965 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),Z7810,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z686,Z4460,Z686,Z686⟩,⟨Z1446,(R Z5404 u56 56),Z1446,Z1446⟩,⟨Z2424,(R (R Z7212 u10 10) u74 74),Z2424,Z2424⟩,(R u64 Z3268 64)⟩,⟨⟨Z822,(R Z4716 u56 56),Z822,Z822⟩,⟨(R u91 Z1585 91),Z5789,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,Z7338,Z2600,Z2600⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1033,(R (R Z4842 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6870,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2805 u102 102),(R (R Z7586 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u27 Z522 27),Z4180,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1245,Z5029,Z1245,Z1245⟩,⟨(R u101 Z2313 101),Z7004,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z717,Z4532,Z717,Z717⟩,⟨Z1504,Z5533,Z1504,Z1504⟩,⟨Z2444,(R (R Z7234 u10 10) u74 74),Z2444,Z2444⟩,Z3326⟩,⟨⟨Z898,(R (R (R Z4747 u8 8) u56 56) u72 72),Z898,Z898⟩,⟨(R u64 Z1626 64),(R Z5857 u56 56),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2645 u123 123),Z7408,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4002 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1113,Z1113⟩,⟨(R u121 Z2096 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2857 u103 103),(R (R Z7625 u21 21) u85 85),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z608,Z4264,Z608,Z608⟩,⟨(R (R Z1356 u74 74) u89 89),Z5125,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2355 u38 38),Z7034,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z751,(R Z4580 u36 36),Z751,Z751⟩,⟨Z1520,Z5606,Z1520,Z1520⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z7266 u10 10) u74 74),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3385⟩,⟨⟨Z929,(R (R Z4765 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6748 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2681,Z7458,Z2681,Z2681⟩,Z3666⟩⟩,⟨⟨⟨Z182,(R (R (R Z4036 u8 8) u56 56) u72 72),Z182,Z182⟩,⟨(R Z1144 u85 85),(R (R Z4884 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,Z6941,Z2170,Z2170⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7682,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z656,(R Z4356 u56 56),Z656,Z656⟩,⟨(R u27 Z1400 27),(R Z5189 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,(R (R Z7191 u10 10) u74 74),Z2389,Z2389⟩,(R Z3207 u128 128)⟩,⟨⟨Z784,(R Z4660 u56 56),Z784,Z784⟩,⟨Z1547,Z5735,Z1547,Z1547⟩,⟨(R u34 Z2557 34),Z7301,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3483⟩,⟨⟨(R u91 Z979 91),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1817 u103 103),Z6773,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2700,Z7506,Z2700,Z2700⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R (R Z4819 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6823,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2781,(R (R Z7567 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4146,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1212,Z4931,Z1212,Z1212⟩,⟨(R u44 Z2242 44),(R (R Z6969 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z7835,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z695,(R Z4476 u36 36),Z695,Z695⟩,⟨Z1477,Z5431,Z1477,Z1477⟩,⟨(R Z2432 u103 103),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z828 u72 72),Z4726,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),Z5805,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2618 u59 59),Z7349,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3976 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1038,Z1038⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6876,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2829 u56 56),(R (R Z7602 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4188,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1251 u72 72),Z5066,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2322 101),Z7010,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z722 u74 74),Z4542,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1508,Z5552,Z1508,Z1508⟩,⟨(R u64 Z2449 64),(R (R Z7240 u10 10) u74 74),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3352⟩,⟨⟨Z911,(R (R Z4751 u8 8) u72 72),Z911,Z911⟩,⟨Z1640,(R Z5869 u56 56),Z1640,Z1640⟩,⟨Z2651,(R (R Z7417 u21 21) u85 85),Z2651,Z2651⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1132,Z1132⟩,⟨(R u121 Z2109 121),Z6917,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2889,Z7655,Z2889,Z2889⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4292,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z5141,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R (R Z7176 u10 10) u74 74),Z2361,Z2361⟩,Z3167⟩,⟨⟨Z760,(R Z4606 u56 56),Z760,Z760⟩,⟨Z1532,Z5636,Z1532,Z1532⟩,⟨(R u57 Z2490 57),(R (R Z7270 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3403⟩,⟨⟨Z933,(R (R Z4770 u8 8) u72 72),Z933,Z933⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z6752 u10 10) u74 74),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2687,Z7483,Z2687,Z2687⟩,Z3691⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4044 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u7 Z1154 7),(R (R Z4888 u8 8) u72 72),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨Z2211,Z6948,Z2211,Z2211⟩,⟨(R u121 Z2939 121),Z7721,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z666,Z4368,Z666,Z666⟩,⟨(R u27 Z1404 27),Z5265,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,(R (R Z7197 u10 10) u74 74),Z2403,Z2403⟩,(R u64 Z3219 64)⟩,⟨⟨Z796,Z4668,Z796,Z796⟩,⟨Z1551,(R Z5748 u56 56),Z1551,Z1551⟩,⟨Z2568,Z7309,Z2568,Z2568⟩,Z3512⟩,⟨⟨Z989,(R (R Z4800 u8 8) u72 72),Z989,Z989⟩,⟨Z1863,Z6782,Z1863,Z1863⟩,⟨(R u37 Z2714 37),Z7513,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z4826 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6834,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2790,(R (R Z7573 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z4154,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4991,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2278 37),Z6977,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z7846,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z700,Z4510,Z700,Z700⟩,⟨(R (R Z1495 u85 85) u89 89),Z5452,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u44 Z2436 44),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨(R u65 Z866 65),(R (R Z4734 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1603,Z5840,Z1603,Z1603⟩,⟨Z2626,Z7373,Z2626,Z2626⟩,Z3587⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z3984 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1095,(R (R Z4853 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6902 u10 10) u74 74),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2837,(R (R Z7608 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z555 91),(R Z4214 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1329 u25 25),Z5090,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2341,Z7022,Z2341,Z2341⟩,(R u121 Z3132 121)⟩,⟨⟨Z728,Z4550,Z728,Z728⟩,⟨Z1512,(R Z5583 u56 56),Z1512,Z1512⟩,⟨(R u64 (R u44 Z2454 44) 64),(R (R Z7245 u10 10) u74 74),(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,Z3372⟩,⟨⟨Z920,(R (R Z4755 u8 8) u72 72),Z920,Z920⟩,⟨Z1649,Z6717,Z1649,Z1649⟩,⟨(R (R Z2670 u36 36) u56 56),Z7425,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4020 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R (R Z4870 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u34 Z2122 34),Z6926,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2897,Z7662,Z2897,Z2897⟩⟩,⟨⟨Z619,Z4316,Z619,Z619⟩,⟨(R u91 Z1388 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,(R (R Z7182 u10 10) u74 74),Z2371,Z2371⟩,Z3178⟩,⟨⟨(R Z774 u71 71),Z4618,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1537,Z5661,Z1537,Z1537⟩,⟨(R u121 Z2529 121),(R (R Z7283 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3452⟩,⟨⟨(R u27 Z941 27),(R (R Z4777 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6758 u10 10) u74 74),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2691,(R (R Z7493 u21 21) u85 85),Z2691,Z2691⟩,Z3727⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4064,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1170 u21 21),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6954,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2948 57),Z7784,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨(R u91 Z1423 91),(R Z5323 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z2409,Z2409⟩,Z3252⟩,⟨⟨Z804,Z4684,Z804,Z804⟩,⟨(R u27 Z1558 27),(R Z5756 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2580,(R (R Z7320 u21 21) u85 85),Z2580,Z2580⟩,Z3540⟩,⟨⟨Z1000,(R (R Z4804 u8 8) u72 72),Z1000,Z1000⟩,⟨(R (R Z1868 u98 98) u108 108),Z6795,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),Z7531,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1972 37),Z6857,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2800 u102 102),(R (R Z7579 u21 21) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,(R Z5020 u36 36),Z1236,Z1236⟩,⟨(R u101 Z2304 101),Z6983,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u44 Z3072 44)⟩,⟨⟨Z707,Z4520,Z707,Z707⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨(R u44 Z2440 44),(R (R Z7229 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3317⟩,⟨⟨Z888,(R (R (R Z4741 u8 8) u36 36) u72 72),Z888,Z888⟩,⟨Z1620,Z5850,Z1620,Z1620⟩,⟨Z2639,Z7389,Z2639,Z2639⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3992 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z4858 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u57 Z2067 57),(R (R Z6906 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,(R (R Z7619 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z565,Z4244,Z565,Z565⟩,⟨Z1348,Z5115,Z1348,Z1348⟩,⟨(R Z2350 u38 38),Z7027,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z739 7),(R Z4564 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1516,Z5596,Z1516,Z1516⟩,⟨Z2470,(R (R Z7260 u10 10) u74 74),Z2470,Z2470⟩,Z3378⟩,⟨⟨Z925,(R (R Z4759 u8 8) u72 72),Z925,Z925⟩,⟨(R Z1656 u128 128),Z6723,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2677,Z7435,Z2677,Z2677⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4028 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,(R (R Z4876 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6933 u21 21) u85 85),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R Z2906 u128 128),Z7676,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z645,Z4336,Z645,Z645⟩,⟨(R u27 Z1396 27),Z5175,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u102 102),(R (R Z7186 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3202⟩,⟨⟨Z778,Z4648,Z778,Z778⟩,⟨Z1541,(R (R Z5713 u36 36) u56 56),Z1541,Z1541⟩,⟨(R u34 Z2547 34),(R (R Z7288 u10 10) u74 74),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3469⟩,⟨⟨(R u91 Z970 91),(R (R Z4783 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1812 u103 103),(R (R Z6762 u10 10) u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2696,(R (R Z7498 u21 21) u85 85),Z2696,Z2696⟩,Z3743⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4108 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2226 44),(R (R Z6959 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2953 57),Z7791,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z679,Z4436,Z679,Z679⟩,⟨(R u91 Z1427 91),(R Z5369 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R (R Z7207 u10 10) u74 74),Z2415,Z2415⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z813,Z4704,Z813,Z813⟩,⟨(R u27 Z1570 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2590 u98 98),(R (R Z7327 u21 21) u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3550⟩,⟨⟨Z1004,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1004,Z1004⟩,⟨(R u37 Z1880 37),(R (R Z6806 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2760,Z7541,Z2760,Z2760⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1012,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1012,Z1012⟩,⟨(R u101 Z1901 101),(R (R Z6814 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2778 u38 38),Z7555,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4140,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1202,Z4910,Z1202,Z1202⟩,⟨(R u44 Z2235 44),(R (R Z6966 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),Z7815,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z687,Z4464,Z687,Z687⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5408 u56 56),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2427,(R (R Z7213 u10 10) u74 74),Z2427,Z2427⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z824 u72 72),(R Z4720 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1586 91),Z5793,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2604,Z7339,Z2604,Z2604⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1034,Z1034⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6871,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2806,(R (R Z7599 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),Z4182,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z5033,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2316 101),Z7005,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R Z718 u74 74),Z4536,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1505,(R Z5538 u56 56),Z1505,Z1505⟩,⟨(R u44 Z2446 44),(R (R Z7235 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3339⟩,⟨⟨Z901,(R (R Z4748 u8 8) u72 72),Z901,Z901⟩,⟨Z1627,Z5860,Z1627,Z1627⟩,⟨(R Z2646 u123 123),(R (R Z7411 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4004 u8 8) u72 72),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1114,Z1114⟩,⟨(R u121 Z2100 121),(R (R Z6913 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2858 u103 103),(R (R Z7627 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z612 u74 74),Z4272,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5127,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2356,(R (R Z7173 u10 10) u74 74),Z2356,Z2356⟩,Z3155⟩,⟨⟨Z753,(R Z4584 u36 36),Z753,Z753⟩,⟨Z1527,(R Z5610 u36 36),Z1527,Z1527⟩,⟨(R Z2485 u128 128),(R (R Z7267 u10 10) u74 74),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3386⟩,⟨⟨Z930,(R (R Z4766 u8 8) u72 72),Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6749 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,Z7462,Z2683,Z2683⟩,Z3670⟩⟩,⟨⟨⟨Z187,(R (R Z4038 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1145 u85 85),(R (R (R Z4885 u8 8) u56 56) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2172 44),Z6942,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2931 121),Z7699,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z657,Z4360,Z657,Z657⟩,⟨(R u27 Z1401 27),Z5191,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R (R Z7193 u10 10) u74 74),Z2392,Z2392⟩,(R Z3208 u128 128)⟩,⟨⟨Z787,Z4662,Z787,Z787⟩,⟨Z1548,Z5736,Z1548,Z1548⟩,⟨(R u34 Z2558 34),Z7303,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3489⟩,⟨⟨(R u91 Z980 91),(R (R Z4796 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1850,Z6776,Z1850,Z1850⟩,⟨(R u37 Z2703 37),Z7507,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1019,Z1019⟩,⟨(R u37 Z1959 37),Z6827,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2784,(R (R Z7569 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4148,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4941,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6973,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7837,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4500 u56 56),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1483,Z5432,Z1483,Z1483⟩,⟨(R Z2433 u103 103),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u64 Z3277 64)⟩,⟨⟨(R Z829 u72 72),Z4728,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5811 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2619 u59 59),Z7365,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,(R (R Z4850 u8 8) u72 72),Z1039,Z1039⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6878,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R (R Z7603 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4204,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1252 u72 72),Z5077,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2325,Z7011,Z2325,Z2325⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z723 u74 74),Z4544,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1509,Z5558,Z1509,Z1509⟩,⟨Z2450,(R (R Z7242 u10 10) u74 74),Z2450,Z2450⟩,Z3353⟩,⟨⟨Z913,(R (R Z4752 u8 8) u72 72),Z913,Z913⟩,⟨Z1643,(R Z5870 u56 56),Z1643,Z1643⟩,⟨Z2656,(R (R Z7418 u21 21) u85 85),Z2656,Z2656⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1133,Z1133⟩,⟨Z2112,(R (R Z6919 u21 21) u85 85),Z2112,Z2112⟩,⟨Z2891,Z7656,Z2891,Z2891⟩⟩,⟨⟨(R Z616 u108 108),(R Z4300 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1380 91),Z5145,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R (R Z7177 u10 10) u74 74),Z2362,Z2362⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z771 u71 71),(R Z4608 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1534,Z5654,Z1534,Z1534⟩,⟨(R u57 Z2499 57),(R (R Z7279 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3405⟩,⟨⟨Z934,(R (R (R Z4774 u8 8) u36 36) u72 72),Z934,Z934⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z6753 u10 10) u74 74),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2688,(R (R Z7489 u21 21) u85 85),Z2688,Z2688⟩,Z3692⟩⟩,⟨⟨⟨Z191,(R (R Z4046 u8 8) u72 72),Z191,Z191⟩,⟨(R u7 Z1156 7),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨Z2214,Z6950,Z2214,Z2214⟩,⟨(R u121 Z2940 121),Z7773,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z668,Z4380,Z668,Z668⟩,⟨Z1420,(R (R Z5273 u36 36) u56 56),Z1420,Z1420⟩,⟨Z2404,(R (R Z7198 u10 10) u74 74),Z2404,Z2404⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z801 u8 8),Z4670,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1552,(R Z5749 u56 56),Z1552,Z1552⟩,⟨Z2571,Z7312,Z2571,Z2571⟩,Z3515⟩,⟨⟨Z990,(R (R Z4801 u8 8) u72 72),Z990,Z990⟩,⟨(R (R Z1865 u98 98) u108 108),Z6787,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),Z7516,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3839,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,(R (R Z4827 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1969 37),Z6835,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2792,(R (R Z7574 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4156,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1228,Z5005,Z1228,Z1228⟩,⟨(R u37 Z2285 37),Z6978,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z701,Z4512,Z701,Z701⟩,⟨(R Z1496 u89 89),(R Z5454 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2437,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z2437,Z2437⟩,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4735 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1606,(R Z5847 u56 56),Z1606,Z1606⟩,⟨Z2627,Z7383,Z2627,Z2627⟩,Z3589⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z3986 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1106,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1106,Z1106⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z6903 u10 10) u74 74),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2839,(R (R Z7609 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z557 91),(R Z4216 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5091,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2342,Z7023,Z2342,Z2342⟩,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z729 7),Z4552,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1513,Z5587,Z1513,Z1513⟩,⟨(R u64 Z2455 64),(R (R Z7246 u10 10) u74 74),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3373⟩,⟨⟨Z921,(R (R Z4756 u8 8) u72 72),Z921,Z921⟩,⟨Z1653,(R (R Z6718 u21 21) u85 85),Z1653,Z1653⟩,⟨(R (R Z2673 u36 36) u56 56),Z7429,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z4022 u8 8) u72 72),Z141,Z141⟩,⟨Z1137,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1137,Z1137⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6927,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2898,Z7673,Z2898,Z2898⟩⟩,⟨⟨Z621,Z4320,Z621,Z621⟩,⟨(R u91 Z1390 91),(R Z5155 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2376 u102 102),(R (R Z7183 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3192⟩,⟨⟨(R Z775 u71 71),(R Z4636 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1538,(R (R Z5668 u36 36) u56 56),Z1538,Z1538⟩,⟨(R u121 Z2532 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3456⟩,⟨⟨(R u27 Z945 27),(R (R Z4778 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R (R Z6759 u10 10) u74 74),Z1799,Z1799⟩,⟨Z2692,(R (R Z7495 u21 21) u85 85),Z2692,Z2692⟩,Z3729⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4080,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1181,(R (R Z4895 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R Z2221 u108 108) u123 123),Z6955,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2950 57),Z7785,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z673,Z4416,Z673,Z673⟩,⟨(R u91 Z1424 91),(R Z5336 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,(R (R Z7203 u10 10) u74 74),Z2411,Z2411⟩,Z3257⟩,⟨⟨Z806,Z4688,Z806,Z806⟩,⟨(R u27 Z1559 27),(R Z5758 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2582,(R (R Z7321 u21 21) u85 85),Z2582,Z2582⟩,Z3542⟩,⟨⟨Z1001,(R (R Z4805 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1869 u108 108),Z6800,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2748 u85 85),Z7533,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z4836 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6858,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R Z2802 u102 102),(R (R Z7582 u21 21) u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4174 u56 56),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1238,Z5021,Z1238,Z1238⟩,⟨(R u101 Z2307 101),Z6986,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3093⟩,⟨⟨Z711,Z4524,Z711,Z711⟩,⟨Z1501,Z5488,Z1501,Z1501⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z7230 u10 10) u74 74),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3319⟩,⟨⟨Z890,(R (R Z4742 u8 8) u72 72),Z890,Z890⟩,⟨(R u64 Z1621 64),Z5851,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2641 u123 123),(R (R Z7398 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z3994 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1110,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1110,Z1110⟩,⟨(R u57 Z2070 57),(R (R Z6908 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2853 u103 103),(R (R Z7620 u21 21) u85 85),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u44 Z574 44),Z4250,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1351,Z5116,Z1351,Z1351⟩,⟨(R Z2351 u38 38),Z7028,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z742 7),(R Z4568 u36 36),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1517,Z5599,Z1517,Z1517⟩,⟨Z2476,(R (R Z7261 u10 10) u74 74),Z2476,Z2476⟩,Z3380⟩,⟨⟨Z926,(R (R Z4760 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1657 u128 128),Z6725,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2678,Z7438,Z2678,Z2678⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4030 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1141,(R (R Z4880 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6935,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2908,Z7678,Z2908,Z2908⟩⟩,⟨⟨Z648,Z4344,Z648,Z648⟩,⟨(R u27 Z1397 27),Z5176,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u102 102),(R (R Z7188 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3204⟩,⟨⟨Z780,Z4652,Z780,Z780⟩,⟨Z1542,Z5723,Z1542,Z1542⟩,⟨(R u34 Z2551 34),(R (R Z7290 u10 10) u74 74),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3470⟩,⟨⟨(R u91 Z971 91),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1813 u103 103),Z6765,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2697,(R (R Z7499 u21 21) u85 85),Z2697,Z2697⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4112,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z4901 u8 8) u72 72),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2227 44),(R (R Z6960 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2954 57),Z7803,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z680,Z4444,Z680,Z680⟩,⟨(R u91 Z1428 91),(R Z5373 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z7209 u10 10) u74 74),Z2418,Z2418⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z815,(R Z4710 u56 56),Z815,Z815⟩,⟨(R u27 Z1572 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u98 98),(R (R Z7328 u21 21) u85 85),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3563⟩,⟨⟨Z1005,(R (R Z4810 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u37 Z1885 37),(R (R Z6807 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z7543,Z2771,Z2771⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1013,(R (R Z4817 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u101 Z1902 101),(R (R Z6815 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7558,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4142,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1203,Z4914,Z1203,Z1203⟩,⟨(R u44 Z2236 44),(R (R Z6967 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),Z7833,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z691,Z4468,Z691,Z691⟩,⟨(R Z1470 u25 25),(R Z5412 u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2429 u103 103),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z825 u72 72),Z4722,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1590 91),Z5799,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2615 u59 59),Z7340,(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3890,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R (R Z4846 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6872,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2821,(R (R Z7600 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z541 91),Z4184,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1249,Z5039,Z1249,Z1249⟩,⟨(R u101 Z2317 101),Z7006,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z719 u74 74),(R Z4538 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1506,(R Z5542 u36 36),Z1506,Z1506⟩,⟨(R u64 (R u44 Z2447 44) 64),(R (R Z7236 u10 10) u74 74),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3341⟩,⟨⟨Z906,(R (R Z4749 u8 8) u72 72),Z906,Z906⟩,⟨Z1634,Z5861,Z1634,Z1634⟩,⟨Z2647,(R (R Z7412 u21 21) u85 85),Z2647,Z2647⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4006 u8 8) u72 72),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1115,Z1115⟩,⟨(R u121 Z2102 121),(R (R Z6914 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2886,(R (R Z7628 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4276 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z5128 u36 36),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2358,(R (R Z7174 u10 10) u74 74),Z2358,Z2358⟩,Z3158⟩,⟨⟨Z754,(R Z4588 u36 36),Z754,Z754⟩,⟨Z1528,(R (R Z5613 u36 36) u56 56),Z1528,Z1528⟩,⟨(R (R Z2486 u108 108) u128 128),(R (R Z7268 u10 10) u74 74),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3388⟩,⟨⟨Z931,(R (R Z4767 u8 8) u72 72),Z931,Z931⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z6750 u10 10) u74 74),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2684,Z7474,Z2684,Z2684⟩,Z3689⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4040 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4886 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2175 44),(R (R Z6946 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z7700,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z660,Z4362,Z660,Z660⟩,⟨(R u27 Z1402 27),(R Z5204 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2398,(R (R Z7194 u10 10) u74 74),Z2398,Z2398⟩,(R Z3210 u128 128)⟩,⟨⟨Z789,Z4664,Z789,Z789⟩,⟨Z1549,Z5737,Z1549,Z1549⟩,⟨(R u34 Z2560 34),(R (R Z7307 u21 21) u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3495⟩,⟨⟨(R u91 Z982 91),(R (R Z4797 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1851,Z6777,Z1851,Z1851⟩,⟨(R u37 Z2708 37),Z7509,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,(R (R Z4823 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1960 37),Z6830,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2786,(R (R Z7570 u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4150 u36 36),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4980,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6974,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7843,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4506,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1489,Z5441,Z1489,Z1489⟩,⟨(R Z2434 u103 103),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u64 Z3280 64)⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4730,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u91 Z1597 91),(R Z5813 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2621,Z7367,Z2621,Z2621⟩,Z3577⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z3980 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1040,(R (R Z4851 u8 8) u72 72),Z1040,Z1040⟩,⟨Z2054,Z6881,Z2054,Z2054⟩,⟨(R Z2831 u56 56),(R (R Z7606 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4210,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1253 u72 72),(R Z5084 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2329,Z7012,Z2329,Z2329⟩,(R u57 Z3117 57)⟩,⟨⟨Z724,Z4546,Z724,Z724⟩,⟨Z1510,Z5569,Z1510,Z1510⟩,⟨(R u64 (R u44 Z2452 44) 64),(R (R Z7243 u10 10) u74 74),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3355⟩,⟨⟨Z914,(R (R Z4753 u8 8) u72 72),Z914,Z914⟩,⟨Z1644,(R Z5871 u56 56),Z1644,Z1644⟩,⟨Z2662,(R (R Z7419 u21 21) u85 85),Z2662,Z2662⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,(R (R Z4868 u8 8) u72 72),Z1134,Z1134⟩,⟨Z2117,Z6921,Z2117,Z2117⟩,⟨Z2892,Z7657,Z2892,Z2892⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4304,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z5146,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R (R Z7179 u10 10) u74 74),Z2367,Z2367⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z772 u71 71),Z4612,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1535,Z5655,Z1535,Z1535⟩,⟨(R u121 Z2516 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨Z935,(R (R Z4775 u8 8) u72 72),Z935,Z935⟩,⟨Z1765,(R (R Z6755 u10 10) u74 74),Z1765,Z1765⟩,⟨Z2689,(R (R Z7490 u21 21) u85 85),Z2689,Z2689⟩,Z3694⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4048 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u7 Z1158 7),(R (R Z4891 u8 8) u72 72),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6951,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z2942 121),Z7782,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z669,Z4386,Z669,Z669⟩,⟨(R u91 Z1421 91),(R Z5299 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R (R Z7199 u10 10) u74 74),Z2406,Z2406⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z802 u8 8),Z4672,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1553,Z5750,Z1553,Z1553⟩,⟨Z2574,Z7314,Z2574,Z2574⟩,Z3530⟩,⟨⟨Z992,(R (R Z4802 u8 8) u72 72),Z992,Z992⟩,⟨(R (R Z1866 u98 98) u108 108),Z6788,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),Z7518,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1970 37),Z6850,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2794,(R (R Z7575 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1229,Z5010,Z1229,Z1229⟩,⟨(R u37 Z2291 37),Z6979,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2998⟩,⟨⟨Z705,(R Z4516 u36 36),Z705,Z705⟩,⟨(R (R Z1498 u85 85) u89 89),Z5462,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u64 Z2438 64),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨Z883,(R (R Z4737 u8 8) u72 72),Z883,Z883⟩,⟨(R u64 Z1615 64),(R Z5848 u56 56),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2630,Z7384,Z2630,Z2630⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3988 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z4856 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2841,(R (R Z7610 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z558 91),Z4220,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5100,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2345,Z7024,Z2345,Z2345⟩,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z732 7),(R Z4556 u36 36),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1514,(R Z5588 u36 36),Z1514,Z1514⟩,⟨Z2463,(R (R Z7257 u10 10) u74 74),Z2463,Z2463⟩,Z3375⟩,⟨⟨Z922,(R (R Z4757 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1654 u128 128),Z6719,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2675,Z7430,Z2675,Z2675⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4024 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,(R (R Z4873 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6928,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z2901,Z7674,Z2901,Z2901⟩⟩,⟨⟨Z622,Z4322,Z622,Z622⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5158,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2377 u102 102),(R (R Z7184 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3193⟩,⟨⟨(R Z776 u71 71),Z4640,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1539,(R Z5670 u36 36),Z1539,Z1539⟩,⟨Z2537,(R (R Z7285 u10 10) u74 74),Z2537,Z2537⟩,Z3463⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,(R (R Z6760 u10 10) u74 74),Z1801,Z1801⟩,⟨Z2693,(R (R Z7496 u21 21) u85 85),Z2693,Z2693⟩,Z3735⟩⟩,⟨⟨⟨Z247,(R Z4084 u36 36),Z247,Z247⟩,⟨Z1183,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1183,Z1183⟩,⟨(R Z2222 u123 123),Z6956,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2951 57),Z7787,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z674,Z4428,Z674,Z674⟩,⟨(R u91 Z1425 91),(R Z5348 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,(R (R Z7204 u10 10) u74 74),Z2412,Z2412⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z809,(R Z4696 u56 56),Z809,Z809⟩,⟨(R u27 Z1565 27),(R (R Z5770 u36 36) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,(R (R Z7323 u21 21) u85 85),Z2585,Z2585⟩,Z3545⟩,⟨⟨Z1002,(R (R Z4806 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R Z1870 u98 98) u108 108),Z6801,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2753,Z7536,Z2753,Z2753⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R Z4838 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6861,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R Z2803 u102 102),(R (R Z7584 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z512,(R Z4176 u56 56),Z512,Z512⟩,⟨Z1240,Z5022,Z1240,Z1240⟩,⟨(R u101 Z2310 101),Z6988,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z712,Z4526,Z712,Z712⟩,⟨Z1502,(R Z5490 u56 56),Z1502,Z1502⟩,⟨(R u44 Z2442 44),(R (R Z7232 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3321⟩,⟨⟨Z894,(R (R Z4744 u8 8) u72 72),Z894,Z894⟩,⟨(R u64 Z1622 64),Z5852,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R Z2642 u123 123),Z7405,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3614⟩⟩,⟨⟨⟨Z88,(R (R Z3996 u8 8) u72 72),Z88,Z88⟩,⟨Z1111,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1111,Z1111⟩,⟨(R u57 Z2074 57),(R (R Z6909 u10 10) u74 74),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2855 u103 103),(R (R Z7621 u21 21) u85 85),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u44 Z583 44),Z4252,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5117 u36 36),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2353 u38 38),Z7029,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z744 7),(R Z4572 u36 36),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1518,Z5600,Z1518,Z1518⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7262 u10 10) u74 74),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3382⟩,⟨⟨Z927,(R (R Z4761 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1658 u128 128),Z6726,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2679,Z7439,Z2679,Z2679⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4032 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6938,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2910 u128 128),Z7679,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z651,Z4348,Z651,Z651⟩,⟨(R u27 Z1398 27),Z5177,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z2382,Z2382⟩,(R Z3205 u128 128)⟩,⟨⟨Z781,Z4656,Z781,Z781⟩,⟨Z1545,Z5730,Z1545,Z1545⟩,⟨(R u34 Z2553 34),Z7296,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3472⟩,⟨⟨(R u91 Z973 91),(R (R Z4793 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1814 u103 103),(R (R Z6766 u21 21) u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2698,Z7503,Z2698,Z2698⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4124,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1199 u71 71),(R (R Z4902 u8 8) u72 72),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2229 44),(R (R Z6962 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2955 57),Z7804,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z681,Z4448,Z681,Z681⟩,⟨(R u91 Z1429 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R (R Z7210 u10 10) u74 74),Z2420,Z2420⟩,(R u64 Z3265 64)⟩,⟨⟨Z816,(R Z4712 u56 56),Z816,Z816⟩,⟨(R u91 Z1580 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2593 u98 98),Z7334,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3564⟩,⟨⟨Z1006,(R (R Z4811 u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6810 u21 21) u85 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7544,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27813 ok27813)
